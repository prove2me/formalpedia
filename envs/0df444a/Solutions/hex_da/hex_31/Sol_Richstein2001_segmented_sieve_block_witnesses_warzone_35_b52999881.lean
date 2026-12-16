-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999881
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:34.548235+00:00
-- url     : https://prove2.me/submissions/eda266dc-cb22-4f7a-920f-bd47f76bcc39

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999881. Every even n in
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
  0x8001e790fc90802a03be2c0008080155f167aec800c04e9340030080078b001ff48022176a90003608013670010bc802c080181300159480c408001df280be4802408035dd0013bc801210003d70067088002081966f0000f4804e080062b008ee880be0cafec007e0d5960002c03903800c4080313903e880803601ba740030083528500012c806208062d7000530801805a1c0027c0806863008468800408000b308ff4086200800d1f00f28080287e0bd0000208298c30000a480462228a0001a081522d0002148066080010d03656080180bcdd0001208001a5080035500924500480803f91000bd48082084b3ad000408805408001b1080040f025c5100b657821c0022100f200012080c09b000174800c08022e50ad0c48036064248001a06af9c00300b51fc000a23b350003c08245d50005588006a1cc7c00562865a0001c080011919ef488042080357b0024e48048083207b00012c960e,
  0x8a32bb00002c80360824fe3000070803a080678100d41c800239d3d8001c4b744000f008000b3299be0805a0e4cb400300c98ac001a08001cf080044902220900120268e40016937188001a08005a7014c6c802208002cf00acb080142de2d800300803079000ef8806008479ed000038811a0f83a4000a1ef3c000da0a8784036c0800d2d073a84803a0802a9d01a34080500825513000a60801047a78000560800107011a8c82e008000df11a954805c025934005a080017500b28880340809409000cc080180808f4b001bf0801e085a97d0000e480a208072d7009c90800276676c001008013af0017dc800e2d78d00100080fd55000ed0800608007610b0f4c801a080025701da1080120800c770ad2cc808408215210000dc80044ab89c003024e8a400420802c0f03724881c40800e4b2ac7908064c150480014080e377000280803a08002f508003b30067a501e20c834802ac080195b000d1083d0,
  0x80d2b3002350805226c034002608016ed000e60811a03814c001c08035bd0393b4805a08040f70029408018080050b2677b08006091545300003c80622dbe40000401d32800f2087e89300013480b410eecc00108bb3fc002a04e4c8003016609800621be30c005e0836e6500004882064a395405f80801529004a94800e080089b00c380801c0800481020148807a054c9400280800a9f2ca2c480081462ac0022cbaa500012174ec4000c083527f0000fc80300800e6b082914808c01b16c000601d450001e04c5640010b2e90c006201af50001c080013310df888018746808007e080010f48966c8014adad04003408000c1031dac802a4fbdf8004a0800f5306289480b40604ac0090080103900304c8046080045d08004a300396108000830b170000a08064080227312d7e88014081cc5b00145080340804a6b000888801e09382930000248038,
  0x44f04c00c20802e070005e0805a044d6400b408003b33f2824855c0800a3d4b9dbc813aa984580178080033584ded8803002be480018226db8003c0801381016860803e0800aab6b8b64801208038ff000440800a0eb83c001abd3448007c080606b002400806e0804fbb0027148010046d94005404d85c000c0f26f4003211bba000a6080614b01638c800e0836e810006e88046081e557000774802c08000df0f655c80360514b800b24a02a400980800e7d08347480700801565122b748042080008908003f5029e510044462928000c0809631001310867601c0bc00da0802803013f70801e097ea8d00001c802a080026b09a9a080300802c4100c500802a08001bb02df34800406af74005408007cd002e8c80060802d61005d9080427d22cc00060800d79011b208054082885f000678801e455eec000608037f3002a30805c080091d020728831608028610625bc80623df1f8003c,
  0x801669001b48806c0e7c90001a08003fb0800409016695001e0800be1001ba0807272e30c01060802cdb009090801e0445bc003008016ed007dc4801a08211ed000520800c08001390800241024d890036080221b0016f4811801f74c00560287800048093550004e0d181c00580802b3f0a99ec810e0804ad5041f88803e080051b1bb62485d41b2e14000607edf8005005f428000c18c0e0000c08001670b8f188064082f95f00024080c00800cb90174c0801a1fcad4007c03ac5c003801e014007221f74000125ab27c001e080011b0c6c20800c0806c550012f880600800f075fc0088018111b18001c08008db016fe08038b7e050002e08000c50a098c810a08000a303a840800a0800fd95b809c804e08658f9000030802a086befd00003c800e0802beb043960800608000a70268f48034080ae59000ffc8008080397d007594800a1eba180008080357d0130788036afba240034,
  0x80013d2080c88002042d340034100c14003224a7d8009a295d1c00480804aef00f03c80720815d37001500814608fd7c01c07872840344a5bca4004608004430ebc20804a08007ed032584805208000d30129a8804454f5e0002221351c00da0800c5b002f08803408003d1004d408012709eb4000208aa18007801e6f8009c0800e3b1113b0804c97813800240804859001950817c080012521d798800c087eb1500008080e8daa87000240800c890016f88044a51a600064844878002a4edbe4000e08005772b5268806008006a33a2de8801e36237400d602910000421227e4002a08022ed06193881a40800cbb291ba0825e12c93c00b0027c1c0012080098531a6e080169dc47c00300827fa900008480500800821156a6480e208001a507c71082d00800dbd6f6150808c6d6f48005a21a504002806177c0006,
  0x175fa40036080041b1775b8803210114c0006082338f000238803c080005909701080240800943005198800408000a708001391039e1007e223e3c0044159374009c03fa7c00fc08cee7500001481f80802ba5006e74801e085f119000080806a08000bf031524801e8c5410007a081500d00082c8316080366d0019b08030a6ee1000720aa19c0006080036d1a0400803601bccc006e080189d0202b880640881031000030803808000a702288080b408001c10d7438800a3e5a1c001e2323c8004a2a3d6c000406528c002a0800eef0027d8803e08a5b650000d4801008049190014ac801a0802ae303e4e88022084159700015c80f608c149300004881d408029870172b0806e01fa9c00de0800a5700f148825672a35c003c2d080400480801655002d248126bce6c80098080061f0625e8801812ec6800180803a51000dd880060a786c0120080050900370c80f602713000ac,
  0x801979023ea08060080bf930006a08018051d30005208002c532517c800c08001fd2d6ef4806e08001f70092c88034083ef4b00009080080800449007520804808064c9012dd080547762880054084e86f000040803c46de28001e01d96c0066080045500e6c08024144bc8007602a32401760897ea3000020834e7cd1bc00b40803a2b00270481e60801ecb000e50802e0855a3300003c800c081ebed0006e48050080187100149c812a918a98001408000610800665025941009a4e687c00061b9900002a9fbcac001a0804c8d00053880060809c4d0023248096080b40000408000df01e1f880722358cc001e08001a50115688116080051113f13c843c080310301080c828413082c00247affd4004c080782b00099c801e0800359073230800ea413f400300de59c00760804bbf00124880c60813caf003b3480362b4af0007a08000a708a61c804012c60c001a09d19d10000088022,
  0x81a5ed0012008060080035b01b9c0873a083945b00013c8016080161b03a7a080203c58a000520802287075c6c804a0297b8002a0812173000334803608001250155a8803a08017b9001f44801a0598c000460800f7f0ac2cc801a08002b30ecb00800a0802c39007df4804208005f309be388014045c4000d0080139d231060802a176394006808caa4001c03732c009806006400281036a4004e08004cf0411488014cea70000520800185012c9c8068080090513c66481620800223043ec8839a05a69c013208005d507fcb0800e0787dc0036080062f08f2188022080030100c324801409578c000c08032e9010bac802e0800d8d0109c880e0082fd80006327c74000a080637f000258802a0abe56900000c817a080e63f0001e081b00800151040a40811a2547e4000e0982c9b00001080340abd380086063c44006a51d038000c05e1d000140800e2102cca88024,
  0x419f940006b7ce88001408048550223d0803c080a8c1000578808208002e708004e10058d50008071efc00720a8c400070080227f00cf60803808000c508000ef47b7b1007075fc9002361edcfc0034a6cb9c002a08021b5031b4880440be96000640800aab003408800e06212c006008002570334dc80222c4b280008080065b0029c8805802a55800300800f31001758803e080df01000424800c0800b1b05c944813808099d7000184850a080e3fb005540806a0806d730004ec80b60800095a6588080340801c990075488024a976d0000c080089b05c1188008039418001205e42c002a080037100d430806408006a11632a8801e080024112b04c804404db9c004044636400a2bb82a0003655bf6c002410823400120800f6b0254888138080059309c318804e0805e8b02c09480300dc3d400020a3a4bd000008813808002570644c880720254e4001e01acf80004,
  0x49660002a2035540006080023900f400809c0800af30051088042a4414c003c08004fd010b94800a54e77801ec080014b014ee08024124248001408000df0b803080060e23940024080042700620c801636e010004874f760000e080496301e7b48304243aec013e080071f7e42c080740800ad9004e288024080089b02bd9080160d7634003e08009230154d880300804f19007598800c08003cb74a3d08012080026901be44804c08001150194f4803e5abe78026a23697401ea049fb0007e0800be9206b5c8060080e28700549c806e31a2180028080275f000f78812e0802d7100216481184352340008080566b004c0480b40806b3900157c80520800359004e0081a435f5f800020335e4002e08000351e1c98802606c7cc002e847ad000fe02d9d400600805e4501194480fa08008239af50083ec117a4800042ce6e000bc08002a5038ba88022,
  0x801f850480a8806e0808e690014148126080124132153080a808b61af000080801208315110002bc800c0427640028080172700705c801407b094003c080d259005584800c0e80ac004608020510696f08078080092b48d74081280800eb900253084aa1a0bc40078036f64001206d2c8009c02d530000a2fc97c000e2532a0001c08003df2e2138806609cc29500000c80380813ecb00097c80ca0804847017b38802c54aac0003a0804261006804806c82062c000e08103cd0049a88076086cdc00c6dcfe60011ac830040014031ce4008e244bd800a408023d5061ea0800a1e4374017408001c180172c8216038aa8036c03fa20001480c0780012080dd5f001ce48018610bf40012080110b199600803c08007eb003638807608008510038dc80f00838ed50000cc801e080031300be80800e0704d4000c0800565008dc4807e080545f01f2708078,
  0x7ddfc00fc036d8c003208c908003a08003fb00a08c80440e8a9c000608000ad02f140801e3b650c003008139910001ac80101e5ebc008c6fe044005a0829fe10003f88042605e8400a00801ab11ddc6c82de080796700431880cc080443f005ce0805a1b28040468080128f037064817e08003b308004690047a100080806f0d001310802862ebc000260802c1706f56c80060a80f800105098f8000e0807685004f94806a0800251011d788018056238003008001b76a3788806641b0d4000e020960002408001071e0328803c080009d039a60804008004a9015120800c08007c3012e588068080004748a358810e4e059c000a02446802a223b0ac016c04bc9c0060052ac401b008000590b601c801215dcf8001a080e3ff0004648060051cac009a08024b5031e00803c0db88800380ba658001c08be5f100006080840800af10036d880f0,
  0x8003b90800565006799002c0a510000d6080007f08000831e8ff5000254d21000520801ebb017f1c80060800067080006d0316e100e00f886000526e2d4c000e080015104106080ba15a3dc00180806a8d000f348084080107b042acc8034a4bca4025401ce14007008001b70fb0f48008080643900209c800a85e7e0005008003012da9c08016080cd1f0048e4802c08005db0bc42c800a5c36e8008a080142f06722480bc0841d0b0003ac81020802ee70238d8801e080023901ef948064082d247000aec803608008690036788042080abb90036b4802008089ff0002bc8018080017b43c2ac80e4080179f005df4803a08035dd0012488012649f440032080125f0026f0800c08017f50033b8838e02592c001208dbcd300004880c208000f10192d482da82f26001f20826ffb0000b4801e08004810198c0800208007ed004b9480060b3db0000a080997d0052ec801805a33c001408029bf04a414807008005fb00cec480180802b5500078c8048,
  0x263a1c000608028d90122508012144ff4004c3cca2c00080800a811927dc80100b7894001a0800059180df0800602056c002a0801e71024bf0803a08000e506d77c80024608580042080811d004ad480ac188274005c1bfadc01d8664e54021803e2c4005a034490000a025bfc000e729d0000b4246538003c08098050099a080dc04f338008a08010e7004e9c8008022fc4001c01cd640006080047f004200801202dc9c008a131c58006e080f5170006a481c61789e0001803d71000180800035080004305580100325eebb4003a08001e7017a48800c06a050001e080fb1b002874803801b4dc004c0d05e400f00aa9ac00180800fd1000e94804208003a900a6388044080bd0d0001f0805a08001cf010c6485b6080025901f890802c1376680022080122900809480060817851001788800226c0140046,
  0x7cf110005a080fe9b003054801a080385300318880300387c8001e8ccdac000c0809991004c7c80709fc534003c08008dd002c348006a9ad900002639d54002a03785800c408003e575ecd080d45f6018001c80667000ec08011ef009fe88222080303700652c812c080004f46706c80540d203400040805d55012ef4803e08009ef0cc9708028913200004a081b84001c33e70c006c08011a10691a4805a0807c3700a938812c032eb0005408016bd000c18834202cbbc00420b1d20000e1605dc00900816c49000574804c089ad81000024802009d8dc006c0ba13c0036028bf8001c080108500429080ea47cb14003808023b10da8f4812003e7940034084bac01b60312d8009c08002e304c98080080a194430000108066585094001208017ff118880804202ec0400ba08028210191f88028062568006e,
  0x6630c0014092e1c00420807663007f48800a080033d401d3c801e01c2d8001808008cbd14d988024080e56d0001808054080ac930003a881dc08061cd001be0840e080ff9d00449c807608000bf256638806607d82c00260801387005000802808010250adf70804e080368f00060c80240802f29007254803608021e5000a2080660800503033c84802a080006d08001cd0d59c100740e27a8018a081949500183c808c2be89c00581156d4000eaee620003a0811e6f003114800c08090c10001bc807408004c11dd74c80041671e400320baf80002e20187c00360800059063378801a080022d00e45c800c0817f4b00011c8082080159b03c2b88014080e1250002c08168023c5003460801a2d156954803c08205af0000b4800c0803c29059a6c80441caee4002208009ad065f288018080033dcf45d880240800d7904d8b0808009b73070000108154080125300cb8882060809ba10015f4801805aff400400808edb0084cc807e,
  0x2184c024e0802173020de0807208275b100012480240859bd5000164803a1e78c0003c080063d0044288060081d6510000a8806e12accc0036080c6eb0004c080e4080002908002a154d46903108996e801e608001bb092a5480aa971a58002872ee08004a0800257033eec80360800b934711788046083267d00009c806808000fb01a1d48046dad60000028ec634007e08000b30f4100c012080307d00344c802e15498001e608013c300837c800808026c300b0748024080127301a4ec80104c0374006613395000140803161001328803c080090700b210801c08038dd015888802c034b4000361ba7bc004208003fd007330801803d1e00028080079d00efd0806008000b50311d081080800e1d0ca20082782a409000360aac840108080dca900031c809a0ae72000aa08003cb00b264807608139970005a08014082b6af0000c8832a0808ab300a5dc800a0800083090330803c04cba80012,
  0x81bc43001fb880180800dd3001ee8800a97bb64000608001fd00d63881700f09e802e60943e4300003c80180258840038ad5bc4001608040df048240807e0801f9100393c8006dc0428006e2ef60c0012086687100003881840800107053d9080020890ca30000a482c408465c000a08019a3003570804808099fb006780800c080f04f005e9880088689780010080b76d006198802a035c64004e3ffe28002408000650800595057f01003008005a70cf42080621b9cac004e238dc000280922cb900003081260800c5b00741c8062080017f2f20608022057d44005a123f480008081576d00012880881186c8007a08013f301d0ec82021e3d50021c4566a800b40809b270008d0808c01a3680012080050911ed8c802805723400384fcafc00361a12c8003004c0b80046080700f00102c800c08000d3080025906210d007e0800b2305257881d00819df30000988016,
  0x8677cb00017480080803e0500455c804201dea0005408006d90099c8806604292c00220800e272bb8888020080c15b005cf880700800481031ab8802601aedc001609cb1000600246f00050025bd00298080132700b700807e0c3e7c001e0802813001278802a0800d13006d74802608373b7000058802a28ae9c034c088963300006c831a0801fbb105f9880642c3dc00038083a4f50001f0804c081102d00043880b6261f1c00103a9b6c000261e51800340814f5d000240801e4fd6f40032138e6000340806f7d01d508807e360bdc004a04bd580006082adb700006480483b8f3400284c6d4c00080dc99c00361acec0000a0800dd53475d4805a04bc7800120804b40012080823100fff0800c08003018ba6b8808c01e200000c08099af00029880401f0848003e080854f00044c810c028af4001a3a2620018c,
  0x8003710385d4802c01a17c004605e1700014080232f000e98801c080004708009c703921100444c33480034080038f005be0800e0e771c0006172028007c1170c0009228141400ccd8e47c005a4dbb5000423b00ec00363a41a00024595e9800160800bb7827de4800801c4440058464544002a03199800ae08085f9000c5480ce241ee00028177ff0000e1e01240022047cd0000e0beb1400660804d8d01aac8803c0800655016e7080240801f51003458800c390130004e0801e2f00de1c80308b3534002a59b82000300800125080094300c8c1002e081f7bf0005f48068aca23c00640800445085efc8140080273500638c820408035bd0004348574080006d080008b0b6db500125c7f48006808002e7090c28808e08de04001a0811b0d000898801c4d5ce0001808003fb96c090803e0876aa500019c80280801d390078248078,
  0x70318800b46cae60000e087a1c002808026650876e4801a432f80005408016cf1739988030080097728e7b8804818368800060800b6f0127cc802a0800fad132a1880047e0a800038036470002210baa40024085c7c10001a481221219c0001c080121f00bd7880421c49c40050b1cf7c00f6080281f00efd8812aa99d1c00c0042b1c002c7034e401120807a23006fa883da03e324021a8fc4c0008c08082150017788030080017b01b7888004081d449000540802c276d28008e0800611b12754805008007b500a49c805405a2fc00720904f570000208046080021d05ef2c802a080001d4c89c0801204d964003608adb00030080568f016ad08020080d21f000850804290e61400d2060c68005e6fd314003208031a905760881a208043bd03f00c8020b5fd84006a088a7004da0812c5300102c804a2478c8018a,
  0x641458003008014e718fa888082080468d0032dc8012080138701c7d08060080891b0014d08054080151f029868800c080b0ed0006908014080067f0058e880160f1cec00440fa76c0048055a5c00060246680022081e92300068480d40df3340006084dcf9000280805a0815bab00035c8526021780037408a90b70000888028080d261000888807e27a494003608001cf617ee0800c0806fbb0091f8800e09467c0016214f80001808076c300387080503f7d5000b2048b0400f8080a6030002e48016081e6d9000270800216d5ac00100801bf700120c803e080263b0ccad0802e08007570e57ac803c087ea510000fc800cb172540044081719d0006148096080015d1079b08018a94a40003ca54a68002e09a97400200800a7f01421c80dc082fd2b0000b480f0107a8402a20819e890021b0808808002d7029f4084e208001010283ac8018036dac000415969c001e,
  0x24e588006a0902041000054806c0807dcb0004bc800808012b5000c44800a080065b048cd8800e0804bdd01276c800a07b858000e0a48dc00340cb46c00626b8ac000d602beb4001ebc839800200ba7a8004008019930e23f880c001fd8800a413faf0001008007cd0087f0802a08039e500141c803e099699d0000208076302a6c02b858a3c400d80801d7100d4ac826a080017508002ef068a010336080753b00051c8026048d18001e08002e7a48de480063d07000040080014b01ae80800c3313980012080594d00ea6c8062080aee3000280800a0802d89002db4803c032424001208003b3042e10801a0800115080035b0110cd000608002ab013ab080a202c7bc002408102df000b6c805a022c700132080486b034b7c83ca2b5ca80018033408004808000a3af57f880fe0264dc01a20c8ec802040208b0000e082328d0000d4800a02ffa00014,
  0x8010fd000d6480340801181005a6c800e066ad8000408002ab1ffd70802008001a308002f500a3f1005a5a650c006a89f50800080324c800100ad7a8006208038e10556ac80a208003fb1df59080240802bf3005758800c080065b00517080a83b3e4000343bac4800022e1dd400100816541001eb480c80aba04068808fdb4024673b0d8007e0941c4001417893c00360c0ae8002e08001670807b480e43ab6240014abc1dc003c0800a9900dbf4800444552400381f777c001e0800859058580800a097b29d000024802a69e538002aa9041c000209d4c0000a08000e308000e549e805003801b1ac001e0c9e0000a2080067f007d0c804e0800a3d010d60800c0c9ea8013e08184f900017c87560800419047960805208004c1a72704803cb8f3bc002a08000b30f297080242095c800060802429000e0480362865300014,
  0x10a810006c08064930257c880224b6b7c002a583b60000648c81c0030bc682c003c08000c513929c806e0800907006560800c02393801bc6eb5700198080046303862082a0bb286000a0121020009611976c00d20800bfb00411080183ec7600006160adc00ce08029030163788052266a5400fc570b94003018a6a4003808014210015d4801e08001370106708052a2d4c4000283636800120800b5124ec44803a52fef000380d25e0002402717800280800c25036858804e08049b50003cc839008001c9011f1c83540a5a5c01ce080046303d36880560814ce70002bc80540800e9b27e16480460800065079b18801a0803e11030d54802809ecdc003008016af005a9c800e01d6d8003c2de1b0001208462410001048066144a00003c081f5530007e8811e080289700249c805a08036cd0766088002124cc4000c,
  0x80035b007ff88002080da1500014c802a14284000189881f000540a45e7b00000880ac71a51000440831bfd000268801c035bb0001201f53c001803e5d4002002c0a40060417f44003604f8b0000a2144dc0014080b5d500146c802e0800a850a2af8803c080002b130b008026048c8c0052d5633000aab192840036080204d0216d08060891bb00192080358f00496c803c024d640024080035b0cea1c806a860d780018028518002c082d7870002f0801210ea64017a08000ad04494882ca42413c0282167aa0001c51ead8000605889c00540806cb3003114801269be500012083220f00006c801a01a678003a080085d003c6c804e080004311d07880480802573000dc880303fe058003c08002e30fc6c08048080031d11f790800c08b4c4d000018805a08247af0000cc804e08003f10d2e2880140800ffd4dc62080a8,
  0xc1eea4003c080004742ca0c80340ccdd40012adba10000c081ffc10009a88002080020901f2a480060800101080013d01538900460808dc50015cc803001f92c000208000e90d11c8801c4c3500004808018b9003750802c0800a1f14c25880640858c1f00003084140804445000f18801a08005ad26c83c80060804d51019b68801c08001fd10d6d08060a81e90009c080210d06f1088002039b24007813b2140030080bd9b000154807c0806b390007748008080bd7100045480300801e2505cf6c80700807ded000354803e08006f1036c2081a8c1d5b001a008001012c6cb08018022a20000608633f1000044804c0800089a4accc80080804855000c2c803c0c576010000048034458ea400021684b8002e0803ae10112bc807801c3bc0032080230b001418803c4a0b6000400650a00030080321d018240801808000ad0226b0837e24c414054008009eb070764807a376a60007e08000c7014adc8046,
  0x55f72c002e080001f088f68800e1b1f240036040e10004602eecc003803962c003a080006706ca80803c0802ee70012a8804e08147e30000b4800c09422b900000c814c10da2c00d6080019101deb080020bbc4c001c08071fb0016d48048080014b112254802a0888003000090801a1180cc007208007372db648c0ee08001df0800503009ccd0104080335b000c94807243ab9001c2080011b12ddb4815a3e2d580002080317f09295c8010080049d406434805a0a3b00005408000e908004c7019b49005c6a2ce0021608020ff0007dc825201f190001013c110001808005bf01ff8080320818df1001f348046081a0cf000810807801bea0000208001bb01cccc80a006faec008606ccd00028080b5df000600805a074ed4001e080131903cbd0800c08011a51e679880a416a1d0002208005a70194048024080103f004dc480120803ed7000900806e09495403f4082832d00015c8074,
  0x80049d2d3ee4805e038da800446f13c00006080b26d008b648016080004908002931a15590050186e3800047b2e20003008004e1374d0080240800175058f68812c0806811008760806e08002396d75e4807071bd1c00140800f4f00463c80180801a7b00a724801c0801f7b064bfc824c0807b9b0005dc849e763ec0001408050470003c880460800409007d1c8002233108000a14075400260800e754c716880662eb9bc0010080468100099c803e0800bcb002fc08046c31cbc0080026fd4001e1c26b8008208005d50246e48032577790000c080035f0e81a8800608037f100189480240800c0b07bba4807e61e56800345deac0006c0d6998009e03764c02040a45040018156cd40048080024101d63c81680aabf40004080149f00e6f480240606e400120fcd20003615f81c02a81a6b1c0340120f24008c080cca70003ec803c,
  0x803b2d03498c801a080007f08000a75ce37100d60d3974000c0801a890ad244803c0808621000a5c8026cabf5800340802ecd07adc080b008331730003208028024db0000853d200006a1c7afc00360802eeb02424080420ad25c00c20802bcd0005188006916d540060082583100035c81541b0e7c02d8088bf4002a085099b000140804008073e7019ec0801808034810005d080e6534a6401ce0800a210a7be880e808002830179b8803846aa38017e040b3c002a0801d99003a68801e08000b53399cc806008003fb02096480c00801e17002094800e408b00001c7f2fa800204b52280064080305b09f540805608001eb089224807208007c90023908022080266f0009b48138080425501f5cc81bc080015d28146c813ad9709002e60804fcf024e64800e08005fb0489f880060b8f9c002a185d98005a45d18c01321eead0008209e7e0700000c80861ba660004e,
  0x71f40001a08018d700440c80183d0244002e043f80006608043cf04d604803e03c2680006879074001652b600006e336e6c00be080d397005bf8838444f2200048b69cd0019e1a0814022802ec5c00b4080005313914c803c10ae14001409fac40016081249100027080260993f4004e093748001008192e5000378801205bfd4000c0613a4001a119c98000c47b640001002ef2000f20801105058afc804e08001371874608042097acd900002c802e69ce400008080299b001df08034080112d028668801208099af001794805c0e9ad4000caf03c4005a979ea0004e080099b0067fc802a08016d31bf550802a080380500d97c806c080c1c300220c84ec080042d0036d4821a405ee8003e083eda700012480c46d48bc0006058d28001e0800cfb00fffc804e103110007401d1680022,
  0x2f470009c080010d090178816c01fb0000180800de7003450808408000c1039828801e104604005c0801ef708a95c801c0e8a94006e0813f6d001040803c098dc80036080a7d7006484840e0814dc7000bc080102b6860000e08b152300002c802a091790b0000108018080006508001cd0fa40100960827c9d0001b480220e4bd0002a4fac4c002407e93c003c02c9ac0018080045d06f3cc826cc8bcdc0060082571b000adc80824186b0000c08027170187c8800c0fb88000540804613002d18802a080404300981c8170081c53b0001ac80d608000b308000bf4df02900d801ad7801800813199002bc8802a080970d005f4c80a80803a670199a48014070d5400940802a9d005d0c817a08003df0319e0800678354c0008083ffef00046c801e08051170004b8804e01fd2400901bf8cc008a87e6180300946bc8000a080e00300065480142725cc003c080340100193c8022,
  0x71ee400e8da95d4016a01be2000780801a3f00edb0802408003c7712528801e2cda94005a0804357001798801c0800c950066c0805c0800059a63d08802a102554001665f3b8001e08005d1003fe48024080e61d002d3c805a0800115b61cf080a408007bb0062c880300800e0900fbf8801654831c00f0080036d00a65c817608b69000460803acd002a2480b608026dd00aa78806608003fd006d7c80ca08004450187f882100802831078a388080080003b08002391c3109005a0802be70117c480704c74b40006082e445000138806615938400d20801369005b688036080cb630011dc81320cbfe800984e6e68000a86e9ec001408000df0588ec818c3ff10c00a2aa6db000660800125012e9c800c0802a1d00617c801808000e3017d14800408001cf0396b48026060068000c755ed0003c080049d0374688060080185502bc18800628f7ec00360808fe100b120807c06dcc8032c,
  0x801c55021978803608139bd0019bc801e26faf00098080025700c4408064080055d00c198802c08000b30205a08058031d1000320ab65c003a03a188002c080c11900664080be0227640284c8bafc02a0080183715019481b08e361c020e08003e5080061f00a381005a098a6a900000c802022c23400488f5b64001042267c000ebbce40001603e8d400142b246c001c0802db300321c803043cd940008483bbc003408000950b38bc80720bf688011c08688c3000040807808001f395fc50803c08003cb0178a8800c081cdc50017c0803c0d0318000a4c05540018080016f08001750189cd00ae0800d8d001698801418208000c025210004d80800d0f683490809e08025930531dc800a080562f002a008018026d30002408327eb0002b8800e080051b010c6c801c05fc1c001e07cf38006c0806b1100072080a208021b5048abc800e08e9c0007e,
  0x167cc0004214ec4c00220806b0f0034388018080062f024ca880baa804a400a20802773004fb0820008099c70001d08538080059900ff60800c08036f7000ac8800e02011c00ae0801997003730800c15b5580022080724300051c80120804705000ed08042331bcc005c080139134d29480700503f400747eae1c00160804273006360808602002400f608011e7001b5880220d2cb400420800c89474d20805408002cf0051a8802408000710cd4108030080051500c8708024081b1cd002088802608004eb013dcc80129e90080252080031dd081b4818c02ee6403fc0df354000a0837e59000690800c1c42c80014cb45500052457fbc000e080fa1300025080880642c00008afcc70001608000650800119031675007e0a3098002014940800280802ce100094880421b881400a208000530f9510801211fb8c0048056ff40012080247900bb388060,
  0x8006df00ed6082040813c75000c48801e318294000e08021e9028100804608003fd0039cc80140805999002b3c801008013f906a5fc802a42475800c00809bc50020e88014081c3b50000b080f00803cc70673d0801041f4f000780804d9b000fc08038084f5c7000310801801b32001540800679022e78803e22757c0054080a10f00098c8046098d1801dc0804e0b0034d08012080010779f76c84b4080fc59000b94803c0800e5d00df74804408758bd0000dc809a66c750001408000c101572880940848a25000180800207f714004605f6700030080085d0051f0801208011d70010a4805a0807cdb000528802c080022302f5a0803603173c003c02b36c00e808002cf00d3a48002dd53a8000c089cb0b0000708006928f4c002808002b30775ec803e3880e800423a411c00fc08008e90718f4801808007ed027634802801b024003007841400122eadd800180804a8f00673880a4,
  0x8a899d00003c801e080071f18c9008036a8fb7c01522b76b00046080151f271b9c80ec080398b00dacc807008001eb091adc81e82f2d84000c09f664007c4a38ec00ce0c233001087139e0002408005110487888058288b58010e0254c40032330c5800ac1fb7b00018056760001801b33000c0080038f09c2708062080594d00031c80ae0800fbb1816f081b608025f700346c80be0809a9d0048a880860803c530055fc81367aa750004e2aae3c005a85aee00014267f0802e608414e50003548006080058f0b7de08014d7750800180817a8f0008c88018080afb70005988052080553900b2d48248080e3c5003344809c46355c009a2011f8019e0800493096684803209161430000388006b46d0c006a080000d08003fb1b7e490066080e71f0013bc8008080011908003d103cdad019c0800cb51baadc80a24224600030080094d010d408044080924700714880ac,
  0x80046902bc2c807ad9e26801d20613140390151104008a87ae60020608026f50016ac80180b6dac001c22374c0026b61620000a080f56b000fcc8038087704001c080004708000710d80fd0012081714d0021c0800208002ef07aaa480840801ad70026548018043f4c0042080016710f70080220274ec0024263ed4011c1489c4002808028070427bc803c08024b501c0448278081833d0002e4808a1c6a9001ce08007e14f5f4c839a077460000c086e0ef000048807e08154c002c25c514001c080050926a5f48002080c3950019d8803622515400520800269a18218804e30270c003208000291d6f48802823b7b8000603bff4001408003470147f4805a298a90003c0aab4af000008801c06f300006c0806209018a38800802f3f800d60800ae5737484803e0c443000780802db3005b00800a0814f3b00017480aa22f7a8002e,
  0xa4484900000880483d4de80138045b1800240bf650002a0801079022a74812c0801a3f05457480fa08002f900cb708248021e2000f0080020906584080c4080518900124881980800c0b00ece8801ab3852c006a08000bf068100808a0e92bc00320803215000bc8802412ca4000220e1b34002c08a86e300001c8042357620004008004c76469208014060488010615edb40182080032b0195c880280800829007e18811601c00400e20809e6f005688813408008f500734082ce080ce0b000294800edc8c3800ee08086ef000354803288dab800300804c0d0258288012081a11f0000ac80fc0f501400280596dc0048614334007e0802669026490806806e620017808008dd1699b0800e080631700d89480302b366c00120800c2f0222d08006080201104fe8c8082080130d000c0080180801ac905abd0813208c1a6300006c80a4081b95300073480660801db700dc288016,
  0x1fee4003c08053fb009a5c803e4bcee000720800dd57e135480220801c190b8188804208ffe3f000054808a085ead700006080148f8bb8008e07824c004e163b00001e080010101c11c81340801369023654822003971400501c060c003c73ac140090080b53f004bec819208002bd49cb408382080076d107c1c802401d00400a40457c4003408005cf002cc48044080064717fd1480100800f5900152480240800665bff70c802619fd0800820805eb70197c4801e441eb8004a1a924c001e08004090bb8e8802a0400cc006c0800b2d006adc80de18bdd0003a03b004016808007790122ac804e0801a2f01c2f0806205b3ac016c080dd39000d14829a08017b3034ce0802c0807eb90008f880300867d150000c880040492600042084248d0000b4813408031f7005d7480281b5dfc005420b38c00060827e8d000570802a0804291005c94804e4b66c00014,
  0x6e55000b40800f7f34ab98802c08000b503d0f08006080059508ef1c802a08001e71b3f70800a053844003808b33c00ac08031910007bc804a08014b101556080d8b33e9000040801763085ba883441441a00058080392f0082b080680800af19fa5e0801e08073c1001cc48012080275f000c808028080309100159080320832d0100026c80e40acc04004c08e5a0900006c801498f444002208000135b2000801808004bd02c61080420801efd00089480ba08259d90008888006080093515750c8020080155f05be2c80341f77e400080808923000284803a0801d410b23e080360815fcb001a9483b0c981ec00160818929001068807208894e300006c817c03782c017a08000e509c9e8827407a2b0005c6f1408001e0bf02590000048016080101f0552f080060802a8b0648fc8062080179500250080060801ac900550c8024080489b000e9c807608324c50000c08006102fcc00300a806c000808012fd0025948058,
  0x19ecc0012100009d0540308026d1dcec0070035c34021204252005324274c4004208066970004c8800cb7eb200080081357f000260801808005c900a1b0805208008e1137154801401b94c002831211400080892d2300007c8076acf698004e0800fad2381f48048080223101bc9c80180a0af400b00800347021f3480d209b528001c09a980001a080c4d30080cc8054109f8401e408a95401acdb973c0030255d0c002a892510001e2713ac001e0546c8000a08002a50083f480f0349a04006262c0e000400800cc75e872082dca205b8005008156590001d8800608006bb020e7c8064099e94003608110f5000eb8804408008e99a40008006293d8c00100801091003bf4800e2bde58001e2aec440124086981500003c805a02c880001e08574af00021c84e022407c000c08002dd00945c801e,
  0x8c595100001481560802b3d002d40820ac14c0c0040080357103d4c48056025f000018080013900c8b0801008000c19e6af0800e1fd33c00220800df305601080140803d210032688006023b3c000a08836930000a8805401f020002018316000100804b0d01590080120fa8240072081c3cf0003a8800618f1bc00323fbb8800d2066eb400c408023ad022dc481460801d5d049390800a11a8dc00122f14c800480802dc50092b880fe080c31700494c8484c3f564026008434a700013c80040800dff05211c8008081b0a1000f8c801c080103f004b9c807e0868557000198800608013d90c0b34800e053f30008202bbe4003808006d30240f480de063da000120800a67003f5c800a08008dd020148801408010a501e8c0806401de98000e080cbd10013348036120fd0000c080373f00a7f880a2080169f0017cc809c084cf4001011886c009e088b2050001008016,
  0x1a71c80054414a80007e97688400c65db4d8007a0944b6f00001c80300810327004e94804e064028002aa0358c000c01bf5c00060800db70c2a1080a8206a40000a080026b05589c801408001a502441c80cc080127d05c90c80c424170400180782c400027b9b50002214199c003208009eb0021c8815408137c9003420836201ee4401801aa9f40090080716300043480242f73dc0006080045d01af088094027900000c0801cc9019b488032dca8b4002e084af8006608046cf00489c823c58772c0010924ec4007808000c19d29fc8002083ae1f000070807026de10000e1bf8740070080002b080003b2bc71d00ea5a5d6000180801d99000810806823a62000060800ad9009d0c8024080b01500064480123d2248000a17001c000208001eb096bf0809c84a0a8000a17613c02fa07da900332,
  0x80076d006f908014080033d00d4f8801815ce38002824a7b8001408daa8b0000408060080927d004d80802a4cc20400481099cc00d2080025908006d900af89003c2937800054080cad90001588042080dc5100022c800a080036d0f0e40807803483000800ef41001d40ef2b800a80800241083708816e14dba4002e0800337011ee08018349170003208059bd00200c80040802ce10057cc803e08005c9142828800a0abd7400300802aeb063d5c802a1287c0000e0801a21001384801c6d6e8400bc08006cd007f9480361b0938002e5a34440012243468006601f464005408005ad014bbc810a04c9000070256fe003b6081e04d00029c8046080b4c70002288008080e903000de8801624ca2c00420385f800241ec660031e0800fb300456c80240820dd1000114800208008db02ab988058080887b000588801e0800c4117e94480200800e2100878c8022,
  0x68f6800123fad24013611a52801340800e57022a60801601a31c0008080327500152c80360800125016a38806a0803fbf0005dc804e080360500079880d85829780644080574d0007908070080931f002670801e39ec34000808016c30a687c80220435600014421228007e0804ac5001c048006080626500049080780807a9b008800804608010f101d76c8062125a10000c0ab37f3000008804008006df0049f8801a08375ef0001e4800a0804c01027690803008008db001c50803e08011c50de6c4804c4a946c0138050874001408017b900a2c4802a08138eb001b10804e02839c00604a90a400f009148400ca08003fb234ba0840a080571f0002d4802e03aa7000480443a0001e0808f590013d48024080e8010002ac8024032cac008cbaf314003c6996f400540597ac00160800167080075500a051014062a110005808000c102a24082de08385cd0004e4803a,
  0x801cb702c83880b0080127308edf8804c080406d0076808054080161904c4e8800c080041b09a74080020c7814006a080f4c3002478807e08031f700167481e8080070913e63480300b2bc40012080004708001fd035bb900a2080560f01c78c8292080009d6f9e7081941147a800780802c77059d98802415d6d0000a08b7640032083bea90000e88040060e88001206956401083a76c400368a9b2800203a7ed802503ec3e800080346e8000a08066cd00326481580f0524004016494c002a51c1b00084080c7f90002b880da080715d012c6484f0080102112a2fc801a0800061037820801808067910003b0800a538c4400b0080048101976c80222aaf680018080042502449880789cc2b8002a024a2c002c0801f0d06f124807e08006f10048d0807204361c00dc081564f0009e4802c0fe30c00220800e9b00c318800c0802b310008a080560800a7fc6343c80ae,
  0x135474000e212b7000580a24e0000e08065ff000c14800a0845c010003f080261acb7c000a033210008a82a7e4006c34f08c00140802851029f848040080120d0f11c4807e080010d032340802c2c172800100d645801d00800dff0167c881320559dc0022080047f04458080380510d00066080011b00f8d48018a0fd1403240ad4f4020a07ffa800960801a35000c1c8058080149f0016ec809008025cd00072c801e08620db00018080300800083045060804e1bb9f40002080094d00c080800a20efa4003008021c1007ac4800c08016ed0df3a4805a08007090d1c40804eb3d63c0036080013d37f4e8801a38341c002494729c01f808005d1004b7480be0241b000e0080c7a500047082040800cf10014d88022080035b08e20c800c08007eb0034d4800ebb97f000fc0800a63ccbd988034080233505b2f08192080191b005274806003aee4002a,
  0x804d050008248022084348008a12f8f4002a0808edb004410801e080094f2397fc805008004b100c41c802a02bdc0009006db20002a023ce4000a0a0fc80036080036d2404d4803c080008908001150d1605000e09c358003608013ed00c64c804208064f70008688006673ccc001c01c0740008080009742244480c0030f1c0066776ff806d6153b040008327b44009c04a914002809b762100000c80480800d0f01c3a480500a058e9000014801208083000d60800469003f9c809c08017d529cba480c804b9ac000c01d164001e080cb63000848803a08cb713000024800e0855685000058802808008e900484880600809283004638804808006c50043f8803c0385e0002a0801c3301d1e480080800ce32f72a4802210000833bfe688012536a3c00080800b110c7a9c8036080107b026ed8801c0802753002160815c07a05802120800409004f2480d2703be0003a,
  0x3a29c005a08000c533b02882706d3e48058e0800281007b84804a081e955000d788036060f440046080051703cf30800c032e3800120800251080026b04080d002441da8c00260514c0002e046ca4001415d7440016080035b1185f080080800a57008900807c0803e57007488802608000ad01534c805808126f700204c807e0849f0003208097d900eeb4801e34f010008a545fbc0012345328000c0802e0305b060802a080772d0062ec801e02f39000280faa4001261ea20c001408f0da500004c811a087870100002881c0081a759000468819a08005a70b3714856e08001bb0588d880020800bcf00600480044530540012080092f006c788056107384001e0800607053f9080040800d8b008178806e080a83b0001fc808e02efb000082374a0008e08000b316e74480127e79e000b43f5838003c10000530800089060e410012080ca3700021c802c0631c40054,
  0xe9d34001c08006ad03332480da08165010009e080cc0801ae30c1658801c080006d08000a31d2b31402a080de4f000114800808005ad5298ec80460682e0000c0806c97000858802492ca00003c08da50d000018800e086442300013c801e3acc10001202d794001c080138b002e5c80c208020ff012590800a35af24002402e854002458332c00242a9a2c002a08005fb004b90803c08040a90017b880780800c95008b98840409aba001aeb4e57400866ae0980046080035f158ebc809c03285c0168bb0d64003608023d500f648825e2e1f94002096e144000a08026c302fb38801e335a9c0056dcc64000062f50fc00064246180036045644000408022bd0094748002080213502d7d080160800ec3014db4801a9f053000d20f6424008e08000a7054e70804a08008ad01513c804e08019cf171460802a0205f4007e080f6970009b08022,
  0x3270003d20850bc009c0ec4cc0024080059928c2b4800e067cc00006083439f00007c80066f61480028080017f6d3008801418853000725b71bc02fe07c47000d20800e571958ac80200801223001454811ab3e208004228c7ec0046080003d080016142880900787d2878000210fb34003c08d4aeb000034804836ea04003a9ff9a80026080011908004e1029eb5000c0800eb1034154806608025130077488076099deeb000024825e08000e3ac272080f0165c0000981e3070003c0df138001608c5ec00560801069015380802e0810c4b002b44800801f684004c1192bc001e336b40000e08aecbb00005c8024c7331c001808532d50002ec806c08042e3000d848018080018d03b9bc801e4144d802440801ca5103aa08006408b3400260392c8005a67b514060008000ef05b444805a080016701dc6080220803079002bec8068,
  0x800a7f002484803e25bfe8000c0801d99004a80801c157548007808002816b8fc88078080d82b002c88800e969db4011208002a107162880420725dc00361755d8006e0bff7401c208004cd02dd78843808052c7008d58801631ab14001e087f000044d4cbd80004083543b0001508014157718028230694c003a6a78500030027e70001e0804897002f94808a4e4fe000380801a4d010ab0803a062e8c002a0809c5f0015a880300800e95003d38802a0f345c0018080060d003024803601fb48001208023c5004524800c08013f301686c8026021e30001e653204002208023530138f0805408000df08003b9030a6900420205a400540801e130c1d64801803714c00204dd46400420b385800040800017080010f32b141003c79ae6800ae080235101d36480240800f7f0010448014032254002808380110004a48074080059f00c56c8022,
  0x80494501bfcc803e01d240002208001611253ac81ee080136900d060805208030d10115bc80b408003d7012534808a0e1c00019a080070900b3d4801808ce1c02c8080156506378c8074080006b0e0e34802a3d7ff0001c08005fb008a48802008009a3003ff8801206476c0046066738036003acf8001808972c7000108801808000d30f6c78803e3bc4bc009c08003fd08715480120801b73019fd0808808000b5080027701566100080807121000a10802e28bcb4007a0422c000340cae4800480803095032c28825404d260003008bb0af0000408040080078b0294c0800c08018fd05c0b8800e08023d504b97c8006080022d127e80802e037adc00020806c59002a20800c2dd7480096080015b0c69f4805429b27c02b84cbd34033a06bfd0000c815ce8004208ee0c004a083ae6b00026080520800df341937c821801ffcc00160808df70002a08002d8f7040004,
  0x801357000d508398084768d00010080ee0742ec004e08000ad05b428800208003f119f88c800c188a2c002808030fd001b84801e080021d017220803617de4c0068080011512c02c80342f2224004408252cb0000ac80668b811800780778780394191130004a081c1390009d48006048e90001626586c000608002f900ed78800c080f30b003a20804e0726240048087e4df00003c80120800bcb575af0814a344de4007255af580014080013d046f10803c0800e7d064c288024080501d0096b08096047f7403100613ec00da0738700048080477d022fa0800a09eba5b00000c804eb58e700078080004f02df0080200801337199b4080600809ce3000800816008000c52c13c0806808003d7010b7080f4bc1ca8001a34a2e4015c084abf900003481360802b6f00459080301e4fb000260cf71c000c082465f00008c803a9b8848001a08054710010848004,
  0x2e240400780a3e640042080dbb9003580810e1b2ecc00060b70980028081181b0009d8807208007db077004819a080033d060fb0807e4a4494000a0804787002b20806c0801885006ca8803208038d500b444802a57b5700012083fd0d000254818a08021c1091db881ec0801ecb0cbc408398050f300040080045d003a5080720815f7f0001d48008080cd570002bc800a19f758002641740c002a09b34800780297e8005e08216c100009c8030081b4b7000144801a0800e6b019ef880060801025088a2480240842b6500008c801e0800209706958803a0e2944000208000bf08002930258a100760803745000a74803e08004a901001880a80802d65010358807e90199402b005862c017a01d2680054080799100051080061940c40002420f20001008802b70000c080242e3338000e0886ba300002c807e030fe000d608592c90000fc800e238298002a08002a5112634800a,
  0xbcc61d000004800c15bf14001201fc00003008015d700212080be0805bc9002db4801edd97a8004e08000c14bd6d4802c034064001c08000b30b589c802003dc540030080592100f2bc80a008013af08ff34846e0800101080018514ee01005a080f2db00093c8012084673b0000a880620800b7b001784806c080391d000e44802e08037ab00165080549ce4780272080a2a90005d4801c0801ef70012e480660800edb13b7e0800e0801c450013cc80065f3d88004011b8a8001804798801980ab978004a028edc002402af94002a080146b001fe8800a080079f0028d48008c5803c000c088a2a100002c800605b4e00072403c84001208049e1003188803c08002e700f0a0803a08cbbc7000024846a080011901cda88016080058f0092f4808c318364001c0801a351313dc803608030a900057080da0232e4003608000710fc9108006053264004001b114001e0800265080029501a7d9004a,
  0x8f0fd900003480308d259404ba0bf088000278e7140094082d593000534808a2c5f38012c080366d0030c080260fc62c007022d10c001e8fb8a8000e0810bbb000754803c23bf3c0024026944001201ade800542d71f00012080bb97000f6480ac02520c0168100ecc024205f1e0003a430a4c013208136490004c8802c08170e10002b0801e02848c003c08004c704b69480e208004fd002dd882c0081a7d1001e08804808000d30d68088030080db11000548806a0800eed04812c8012026670009e1ef85c007604d0b8000e08046b10007b480060802f4b00b7808036258f94004e0802b55065b58800a08017cb00c42c800e08002c50180e8802809c408001a0800bb90054748004080ac9300480c808c0800d5501264480a6080232701c458802a03c68400c02abc04003608008e90550988068bfb80800d8080adf900047880ae,
  0x9a0c7700001880060800a3902d024805c58168c001618de78002a0809e81000714801a0800a3104ee8080640800133080015d19b799002a0802f1100ad6480380c593c0022da58300008080026503c320804e08018f500151480160a57f800d43a15f000a208001993f50a4805a1ed208022ccca56001940806f85005108837607a88c00c60822e85000cc08018080b5690007b0806e08041e700392c801c08050fb000e4c80180b3544008c5ebd4c000a6868e0000808002a12bb7d08006036a84006a0800d851bef7080c808009eb88ca6080220814dc7000864808608009590132b0801208006170037b4803615bd4000544165d8009641ea8c007c22e2f40008080177b007cc4814e0800115041b0880749f93e0000a8c3fac00089b59fc000408008c303f1a4802008015b50012c48006080008b0fe9988064080c56b008520809e7baa7400520801a0500b7c0804a,
  0x809efb00090081d007c5e000460800943013b0c8054074c9400f00803899000e1c83c2080280303fa2880a01661e8001a080082701421c80485bc4a40010120594001e08049d3000b88804a01e134006a08000c101cb00801e08011ab05595c8018080100f017484803201e0100012095434001c36c71400a402c944003c56e3b40006493ef801740800ae7326ea0815c16c198000c080095501adb08048243340001e0f5ccc001e10a788002e080b17f00015c805c08004d5005b54807619c24800180800c258f980880020801db7001ccc804c080015b06d614802a4969380030081599700016880121368b400b40800a2108b4c480e604f130008220f70c0042080cb3b00121881500800e7d0cab48883c034ed000880800fb50b81408050ab6aa000182bdc500006080151101bb4480060801079007aa8806c08000e5049f008004,
  0x1b84c403820810523000fc0800c0e74c8002c08193e7000a108030080092b01f430809408007eb8d010880020def74003409690c000608004b14cfef0800e60f3f400060800de74943c8805a080026b00b20c801628afe8005a0800c6d0053dc801a08a4d650000e0800a08025310f9924803c043dc4004806b9f4002c094f04001008002bdb6d834804e131130000c0802f570014288036082d9af00009c80cc080620900fffc823c080132d001234800a080a04f0047b880f008029750024188018080628d0052c8804a0809cd7006c64800a0b2dd000560d03c4035852d1cc00b6080023b0075e88010d5d5480018080250107daa880f272db740040080b49500138c80060801c3d000b58801a16a8b400120800f170013f08006029c24001e08031c300ab98801008c7a8001808008c30195d88114a5c3f00116081d5db00110c80de0696b8013e08003a102a43c80a6,
  0x80006503dd4c80a4082e1ef0007cc802412c6f4002a080010718c4a8800a080d945000ccc801a08005b3232dc0801008000ad0298208062081523b0004b4802a0800ce50013e880062c02040012080432701829880be0342e400500800c31002eb48046080087109ee5080022beea4005419da1400368f8738000c87fa000346098713300000c8534080ad6500099c80cc0800fef0034ec804e486bb8001262aa5c000e0800c11003bf8804e08077f30192ac80606ef1640006057890001c221b380020080ed950046d88004080018d014850803808009250038c080065409ac0036080f5d1001e688012080883d0029bc800c0802bcd00068c8028080085d017664801a081399f000ed88022080017508002410196d500144153e4000656c3900028080006d1c32c080204000002c3778ac02402f6c8003c080222100df40800c0800e21061af8808a081d1c50000a480720db0d004260806d7f013bec8150,
  0xab1ec009228dbf00088cd03200078080017f10f950801202e4ac002c5202bc00064df5b8007c08071ef0036f081220800611003844804c08018c100261c800631fcc8009204301c005e33e6e800620830b87000904804c080864d005f04842608000830a6e00813808000c508002dd0dcfb100bc08114df004f88803614e77400040dc854001a0bf5f00058084fc0001a0802303002824800608134510006808024080cd9f0001188022163254004e08187750000a8810a08968c0048288854004802afd40016080709101450880080800cb9195538804e0433b400b8082d2a70008f48114080605301ba44857c080a8a90002ac809e08029d504f180800c1c5568003668be04004208017d5009c08804008032f9000468805c080031d0143c0802a0800455094634802e080098500d590809c179fe80054050430000e0800b1b07999c801c8d05040078,
  0x7a6f2c000c020c8c00244212ec0016041dd80020080177b0039c8809c08000e90162b080729b9adc01ae08050e30021f080ba080e20300281480781b13a4011c08002e3012f04843e0806f3d00084880e40800a21208f90800408040b7000768806e080191b173c3c807805f324001e080085f00b0c0802a08018fd153b2c801204db780016080291108dce48060080eac700021c8072080040f3471d8800616aa6c003608003e502e800801ac355b400522c8068001e080f7b10027b4801e080310900a290801e080a561000aec801a08027ef0014c08004080164f0a1d48806c08006471fd2e0801235a0540042086f3250000d88024080006d19857080206371b0021a08002e3782f1c81d636493001bc08535d500015881d4348c7000460817065000234802408020b116a21480140cd64b90000048046122ce800720800649005214801a080214f011230808808010f3311e8080300898200006,
  0x857aff0000348046297d200024085a443000168808695983400580803c5b00048c809e19f5a000344bcc48000608014e300183c802c3a0f3c00ca08de400080080b7c10002c0801008039a70017a0800208008bd45fca4801e0801c2b000aa0800c0a74909000008803c1a6d70066008022a302c45080060a70e40016261348002a080927500ec94809c27f9fc0044d73dec000a4ef5100072080e58b0008f4809202390801604ebad80036ce1f9c000608000e5097770803e0800ad9002a04808e6d6f08002c0804e9b005900803c0801e490147988054096e24100002080460800a212866ec81ec08380ab000354806e13c6a00388080121f00f390828a067c7c000624ad500018089f50f000040803c47ad28000c522010000ca67c0800100802fc30096488036080006b1a3bec802401c43400361278d8000c08000133198c08026,
  0x80253d00130c8028080092307f824802009b6a40018060f8c001c0800d3f2b155c801eb97ea0001a4346fc007e0800e1d03947080101c0c5000bc0849ba9000068802a0800c4100c0448052082b3e7000060818c08030d1000fd880ae22212c018808080d70085b4837004fa64004a0861ab30002688066310844007205c098000408000610ae6908068080125f004720803408020890c8508800808058d500720880e8436c08002caceac000040824965000138800608002c581a3ec802a08002330721c8803608222cd000204806c16d10c008c0c3d42b000004810e0801ba70093a080960802719003b1480a8179d14001608005fb002568805606842c005e080022d08004cf006931018e27d81401f6085120f000048806c0800511048f30800e6c1e7c03101be574005a083464b00018080560ba4225000004803ca5412c00064c2250001603cd4400142f996c0048,
  0x80bdcd0001c0827c3b4ae80018027c880028050c280030083b77900022880d229d5dc02ae080ade7000c2880fa053f1c002a050460002c5257e800122b0b140070080059f0060e48006c4e52800c64eab84000e076090018422bf7800d40b8ee000120800515076afc80120801df9099538808808009852d7c98809608058f90007d482d802df7400340ac2d6300000c80440800bcf002014808e0802077000ae0803808038e3000cd08028080003508000a31000e1004a62338400062cd4400018623ed00010054c90015e08083ed002e54801c210b340072145788006c080011b12354083740802881000e08803002ff180076c6ca14002008507fb0000d48088080332b001b9c806608042b5001ef0802a02226c00c00800649b8e36c8008032c7400460800107012f008014080af6d0010788028766e1800141026e00006,
  0x8006a30024b8805e08000b50ca46480380824fdd00006480fa045498012c08005c9002a30806256140c00480801c4f030fd4822e0800ed5015e6080520803ec3000ec480200805107003014801c04340400320cc560001e08001bb080020901769d002a08000f1089830807e1f6c6c0090080092f4a76d4800a0832e870002a08006082af19000a44808638ece800a608097390011ac809c0ce154013e080043f0113e8809e08001a300db4c817e064170000c08040bd006408806008000e901baf880260800049080008307aa7d00040eff640012059880046a0801093002d6480b408008dd003aac8022119d00003208001d300c9c480a608000971d5dd0807208024cb00075c80780801709000bac800e08098cf006320800a028494003608008f5009ae08030080021d02058080260842ec900004480602b4564006cdadfbc0024080cac300023c802a08007eb0b540080c00800551002d8081000760800038080007f049fd08168,
  0x803d0300cbbc8354347ccc02fa08003970390e8801608030d7000b648008083af2d00010c800c11e084000a0801d41015510803008008bf1da1b080240802e190256f8801a0826063000f2c800408148df00303c80185ef26c0002080072729c7b8800404f050002a0803925003084805c0801087114a6c806a08b31d30000908018100001180b260801e080110b015354802408002e309498c807e08001a50424e0803c081ebe10000a880680ef3180610080261500223880ccc65ee0005640dddc0022080098951ea30801464bc28005a60f93400368597c8003c080a6f700283080880808d5b00f4e0806e2fad7c002209c9c0002a41a4740044058e4c00160800ae7032f28801e0805b0f015054802608021e9009070808807d1600024a2ebf80030093917b000018800cb43a200008144fd000a0bfc6d000fe176744011808856c020a0c56100164,
  0x19e4c001e0d4a0800280809e530008e8819e329514008608013f30b7fe0813608005db03bb2c800c18b8d400840800f530d8a5c800208024b50057708088080001f085980800208000df080015d020cbd002a08026dd002078802208001670813fc800e0805a5b0003388094080103f5366a0806e080023308004fd007bd5052c08000a70b6d24807208013690039d880140800e2f046e20802a0800b231c370c801e080455300965080127eedf40006071aa0013257bffc00ee223ce00048080051700519080a8080033d004680804a1c376c004c108f84000c0813cdf0016448012106de8003e081331f00256c800c06292c008453abcc001214fa88002a7f2b24008208020e7000c00803008017e9001e60807a552194001c0811d5300420c800c0800d010b5614804407903c00700805957003f6c801e7419d8001437f0700090134cb00034080094f47b1e88122080050b57a79c8378,
  0x80044314b6ec801208012710013e080741c2158005208001d3232c748036080175d04b6a8806e080036d00caac80ae08000a308000b501ea3100340994f8003c080116f003ed080540adbc80014b3bc00002e08094b5004ca48078062304002008001cd04ba0480880d877402a20c1b20009408000e508000ef06e3e902e4080601100037080c002f0f002b057369000260ee6cc00460801e2b00544880140803079009f50802a12cc44000a0800e3b0016f8802a0833ac0002458150000a0804357001d7c80327f001800181e5b28003c5c713000460800053080064106eb75002a418110000c03b38800980804601002858806a08001b703a14c804a0800f594a9720800408229eb0001388122020e340180241ff4044a080022d22f600800408017f301e2b880320fdc24004691a74800a8089ce80006080f1150035c4802c0255a4001c0409d40014,
  0x80178d002520803c080f82d0028f8802a080083f005964800808017f31b6454806a080a24d0001b08002081125d0002bc801c05367c004805993400f2080166903b840804e080003b424a14801c2ee27c000216e74800a20dde0c0078094ce550000348010163fa40084486444005c051314035e081809b0011b881940f6050004c111df80018080280d062508804203c084001808a1ec900006c80ba0803161005b8080fe0802acd042a64802a458f30001cabdff8023608015970033ec804208003e500d9a88022080236300264c80180801ef701cb548002080085f1e271080b2033a8c004a3711b8001037bf48005c024a40006608021f50064c480520809f8f00b5b0801a08031ff0341fc803a08001a34e71288020095dde3000028805231fb0c001e08000a708002d701744900620800191081a9c823a08001390651d080c0070d3000c473f6980164080047f1dba8080be,
  0x8071fb000f10802e0800b0300384c803808004456ac69c800a080003bbe3110800808003a12160808022c2b7f4007808004c1076434805002bc7c00be0474900026080014b080049d00dffd001c42ba2400ba08011f5037d28801217520c0002150e90000a7cc05c00180efb2c001a080a6f10001a880300780b802e6080047f00638485d0029664002008168fd001c4c80401992e40006080010f034500802c0800e1d46a4c8801602801400440800469008cec8024080351700178c802e7ad690004e1c4064003e07bf98000cce5fa000fc08001850800347019da900060802a1d019f6480a01b5274000e0805b1900e140802e0c0c9c006609a1fb9000018808c080013d031b8082146f96d800e67a4ebc037e08079ab0013f0829a080009505f074804c1201ec0014080092f006c3480280800e3500227480720802f290256088090080e329000eb88020022df80034,
  0x8000d3016dc08010082de2f0001e080320807bef0018ec81680805d55004204803c023f3c0076080051b04c218811406762000e008169e70024a0803683335c003a08004a90281408152141b1403e809ff6c001a080959f003c58807208227c021c080006108002d705122d000609591f700001080280521a000ce0671ec002208000e52e80c080120800e1d06c9b480a208001154b22f88036080041902b884803801e314006408002a1082ac480620801cb5059cb0802a61e97c013208039e5031bc8802820faa8005a03c8ac00360811e3d00181880183764e8003c030c60000615e73c002c117bfc00b8038fdc006019a3c4001a080035f00b2d88022080135d01952480420f129000143c3e3801683e7898037e027fa4038e080005908000bf10740100020800265080063d0062fd00220801d35041328800e10592c000c897bb4000a034e900080,
  0x2053a4008008037a901a89c808208009a301597880e47df5e0002a0826dd700012c8026058dc0005208004eb00b4b483020805a17001f188174080177b0012b080b4080aa390001d8839423f760000e082999900027480481a171c0006080179f1101e88034bf2b000006083a1b10005f48036080187100da28805a0801b7f00186c801aa8c6a0006608001c17111dc801c1c2cb40038db00d40024080098501afa4801610f848006c13e660011c08001bb01b4a8808208018f50c744c80cc080139f01346481f408081b3008f9c80a61dc7d8009025bc18019e08001670274bc82c4083e1af00003c80440800ddb6174dc804808001610c6dcc802a0807051001bb88010080049308005a70030d9000c08000670f8070800e0802a550d5c4c802208073c90002708032080061130d7e4802208191b9000918807408000b508001b702b421000c09224800303bda88000a08ca9c002018633400dc6c8b44000e,
  0x8ac97f000018808a10000433cd50c80140803325030e448066081d93300011080662037640004080080f008acc801e06864002a0080161500438080480cda100080050a50003008ecd000060399640006080b08d0001b880120816c0f0007c48006082f4fd0000b8807e08007d304ed7c812a27be080014285250045a081bd7b0004bc8038082c04100013c80160d0980007a9b56e4002e057ff00038090d0cb00004080e2081dc6b00012c80320800751129b48802a08089c300040c80485b8a84009c0805cc900139c816c0786e40050aa5894003c0800af3001fc4800a080970f002178804a2831b400e8080618b0023dc809008030fb000774815808021dd00c58c808408039a1004ccc80c00c90ac00a2080085f20c278802411bb1000040fc618001a08043af0075bc800a080020b420ea08030080002508000350c8881007a0800679007d3c800a2313d8005a0800083044d54800c,
  0xa0a00000407add800540cae30000e080018502a374804e191b580040080035b2b3ea8806208013f9022f3480100ac14c007201e0300098170c200028080a3490001b0803008045af0027308030080026bb220f08054080077909f22880120815bfb000ccc804808044530003cc80ea629be0018c0800373074508802408000c10dcc808008090190004808012bf1ab8a08018080642b0112d081ae0800be1024e048086082ed05000088802a02083c00340826bc70005ac81be08010bb02fc5081f86890e0022c049128003e080108703500c8004088dda50000cc801a08056e7007030801e3390dc0066081c8830001e8804e03e6fc00a00800277d3af0480300800ceb003f9c800e08006536f5cb08010b747d0001ad9eab4003a2b7d780042080e21900024c80360d8fd801d656891c0262080081503df988150039b58001a08018c7001604808203dad0006c,
  0x81561f0000ac801608042e3002fd08020083714d000310803a01da9c008610ef1000300a76900048080e93b003a60801e0818eb7000374813c63f18c003c080031d1921d480442c062400b408000ad08000c1319515041a01edf0004c08004e1006bb8801808198d3000be880200520a8001208f954006469926400243a36ec00140800b1b0048648030080007f04cebc806c3419bc002a08040bd001b208030081133300334080520800a9f03d9ec8002080078d002188804214da34039c0800b998484048004082e1bd0008f480420243f0003616ca64000e08005bf09c41880280800ed105c95880ba080f21b00456c805c0352b4003477a0b400e40801a1102879480200800f4300923c8028081405d003504804e08000592b7730806c0800449080061f005aa9000c08000170ec400803c5856d8002c47cd10000408007ed014b98804a08218570001dc822643aec801f4080002b05e8e08030,
  0x80010707bb88803208003a108004eb00f605003c08099490002bc808a202f78007e081cec70001b4802205e578006851bb7803a20800c83122644801e1470980042080d7fb001394802a0af46000180d8230002201c79400200800419025d8c800a0e48b8001808043f9001f388012047b5c002608309890003e880120802c770bb21c803408003fb1033bc80444a989400221f66e000321cdbb4001e1b6100009408198cb00025880a288266c027c0800eed059d24800608004b1781ad0803c0800c07025668803630848400369369c000e418bf28058210e3fc008402106c001e08017e10015308014080490d002578802a0bb43c0006080128f1f2098804015cfd8001408000b5080026901c3010018c10c7000541b3c38007e080cb530007fc801e080050300ba50802a1b119c010c080081501074c816e080445100904881620801da70011ac8014,
  0x80af8005e080051b09af44801808118510003cc809c02badc0398080026900c994802a667ab001c608171df000edc801872a65c01083527ac006608012bf02f95880141c1930000602031400340b535c001a040e280016775d1c005a0800283044778802c2100d000120802b3300a534800c07bf1400d818112c00ea6b0a50033008007c30034d081ce18995c0012080422f003a7080580803fe900ad40804808008db159690802c764cf801200801981005b4881ec0803b9f004b40804c08041bf00070880140804505002080805205b0140014191944001c080006b0882848036080017b214f5080060d77e4004e080064901de68804201e1bc0030020394003c6c4df4015c080002905a6548396043d58000c04ba500050a7f8f0000c0800c9d025d08801e080283d04bf74800a084aee7000048805c099aa95000010804c,
  0x1a8a04003e0811e93001450804e0801f9d0b97dc800a88bae00042080316d00c30c801e08008a5013860801a07a9cc005829616c002c08049690063948030080073703541c802208017bf1135808056080e72f0002e4801c096346300000c805608007f70200b0802208003974ca4fc804a08000fb09e308801e080114700d904801e08013c300bce080a0080cb63004e6080e611bb34005208002bd60aa70811409850800c60fc4ec01fe0b7e4000200800133019a00805a0c76b400ac6fc39c009e53c93803960822f030009d480e808001b1080030500b0f5000e0801087004760807808056f3007ff0802e080002b080040905337d00120810999000150802c0801a6b05f4c8801c5483a0002a08006fbb222c48020080c6c001c0800827007fd4808a080143b0515408054086137f00022880aa08044f900f1b48060d1a95c002a0776b0035e05016c000608153d1001f688014080169f001cc0801c080056510ad488038,
  0x23d780014094a80003638b0cc001ed73cf8009403db3000320800209065414809417466c005010a3a400d6082d3d70000a880ba02fde4006e0805ba301007880b408166af0000e0807c203e98000617b6ec002401d814000e0e24080048082fda300011881301db6c8007e08031db005ba4815e08009c72b4d5083d805446001c2ce614c006c1a3b940028080038f004a64807a084a4cb0000408022080582b01cf2c800c2c62bc0020050e04002e0a486800240800a97004f8080c608013d500b8bc806e58b6b8002808020a10020e8800808108c70025a88036864a04004608004bd37cec0803c08b278001a10000c711c7f480540815adf000c8c810804767400ac0820c8f0015cc800ccc0a14007e171570009212ce2c00460801bf703294084a608062270007648262080d7110039908062080edf50015bc8010,
  0x1167400060080010f080040f01870100f417f118015006a5d800740767b0072678613400120808fc900e0e0804c739ab8003e08002ab527b3c8058097d49f00000c80180819f6d002304801e0886b0001408006f7003fc8801208016b5004a7480180801e4f000c348030080016101fa3c80121f2a70001c08079f3011b08804a085a3e500025480160e42b8003c099d800024703578003604443c002602f480002a094f94001808036f70011fc802a20e8880046b5226400020a814f1000008811a0a18fc00f60814b79000118809a080a27d0082ec803601a3e80006080135d1ad4bc804e3e4570006008007570d44f080420fdd94002408005ad0491c481380d127400de049ba80134080038b793430822c0a2528012e09b649d00001480fa08005fb032e38804408199630005608024115838003a0b81f4001e08012b30b4eb88060,
  0x8001b102b0088020da8ec8002224d1ac0036d2f04802e4b629d0010e080d5f50001948052080f2b1000a508002080d95100144480ac080031d1bb52c80900804855004f14801e08002591cbe58800e8d0f14001c7dc01c000c0809f370055a4800c01c374000803a394002808020470009cc804408038050011bc8018036974002e0800061080022d0378c1003c0800223056b08804402cd4000c008005570701c080040add48003201a9d4022e089d5801601ca1780062080007f03532481ba260400025e0805bf100102c80841f6164002603b65000461412ac000c0800e7d1c0ac48038229904003c0a721c0066588ec8002a08023330087448024080813b00419c80103edc3c00540854f8b0000fc800c080038f05f9c4804a080013908004250306e9001c080134f0a3bf0801e0ba6cc00441852cc00340800223080022d00d3750014084660100007c801e,
  0x801f6700fca480788c3fb4009009897ab00001c80d648bf40007a08153e3003074808a06a448017e13d0ac003c0822cc00240800b99927bc4804a08006bb039728804008026830303d881dc0802735041e3083580802fe701068080020a487c0012080465d0075588004080006b02caf0802620c8dc00e808002a55ebc0c80620801aa70790d080520ad9c4000608000b5a3e6c0800e0baef59000004800aa4f07000aa0802f4100d39c809a080164f002ad880180cb38800060817513000aec808c0ae404009a01e48000480801e3d046e30806274317c01e6057fa0004808987070000508228079e80000a08044d7011874804208e5595000048800c080018514f190802a080015108006a3012e350006080006715c2d080ae080069d01608c8006080bc1d0001c8803e080016f010cfc8040080161900384c80720800d1305e5488090044508003c057db0000c080385702c328801a2fb91c00ee,
  0x800907041a9c800c08005e704430481c208007f711ffd0837a08040870015048136080004708001a513af1102780800d55006c8080481e515000188d7e40000612391c003a4cd940002008007270a1200805e02255400360800ceb02a318801e024f0c003008164e70021fc80dac16d48003c118ed000240802a730686a8801c022ef0005648ae640004692a9c00300820ed9000e4c80e4281544000cb1194400300519840014080a6c10021f4800a080015b6c5a0088cc032bb800340a6800003202014c0006081466b0000b08028c1ac40001a082c0110001e4801e0800883002d70801e0804c7300d5dc80220292b00024829638001808ea2800b00801a170052d8803a080025f00615c804eb10288003208000df080046903974d0036115ac8002877ea880024080005306ea00802c5332a8000a0837ad10000cc8074398f140018,
  0x6c50800ccbabef0047edced5c019207adf000020b97740006089fdcf000020807e0800e1702d814806c04c2a4002a0803bf5026348800a02a72c007813f6bc0050080754d00082c81b61ad23800160b99dc00360800761b4e85080b605d91c000c0800f251cb2bc801c057fe4005a02ac60000c0801d530ef148800208adc4002808024f700135c80a8080062f025c148042080010f0f7f2080024c250c0040ad388c00c8092b773000034845c19c774013e0681080034080373f00c3f0808a43b9b401e216bf98004008119e1001e48805a0a575c003c35e2540032050d080054081456f0009a0801808fa6cd000010803008006c500221080b202c4b400484eadf40036080229d00b0d08014083bb310005d88010903fa80014119540001e01db3c0046080010f01f608806e080ab9d008e948058,
  0x80562f01112080640801039078bb8800c0800883006300804472d6e800040823575000cf0801e0807be90162e4800608001cf08001df022309001208019db032c648048801204000808005270800755002d7d00160800371cd1b088018229218004202367c00fc0800b470017dc809e08127a3001a90802808000b305550080a40ec0a8005e081a80d0005c480cc08a6fe7000054853408001c9008b8c802414a744005008b9959000064800c080686901a744800a080005908000652a3a69003c0d5f30008c26e0b800a003493800264054fc000408006a300351c8026080783d000278800a083844300069c8050067834000602c7f800d8082a5e7000218806a080045500380480aa08012af055be0803608039e50007dc800a034020008c0805fd5006fc8801808042550051c8808808000df044c58806c4d493000440800107051f68803405484000026ba4fc00122d915800120802c8100aa3c80700800c07004ecc80b6,
  0x4d16c003008013df1c2b7c803c0800f470e9a8480180814afb000cb48024080023310737c802a01ac8800421a4b1c00a4537724002a30fc9800403552a800060458f4006c7e6f9c000c1ce83400a408003f10057f480e2081c5a30001b080120835b2700084c805608003fd1ec5e0800c082a8b30000c8802a4e9e9c02a009e2e401cc08009f50269dc80ec467ecc004e08025970036688036083248500014c80284a367c007808032a7004e54808c3e09bc0058100002b41490cc102b0f730003c0800f4f0050e881140802d9d000570800608027b900c42c800c0809aeb000bc4804e082957f0002d0803e080756b0001fc801208000673fdf90801e0802803004664801e0800923001bf880640800101248f108068080ebb70003e08144081eb51001378803c03c02006f008001fd0f4180807e2f4dc4000a080433700a9b0800e0801877000ac4803001b3ec0076444cd80014,
  0x78f300060080490d00f7508006080204d02a1bc806c0806f830004a480061168800018080092b00d5f080d843482000140a8398038e0809c5f0002dc80d403ae4401b626afc80034080008b08001150596a1000c21409800020800b47558544801020001c001e080083f004f38804e08002693b8cbc805a080007f0800287046d29007e27564c0072080277f00e9588006086ea4001408033a10098548324aef904000a0e02c80050244fe800040832a490006008006143ba4002a08000d3094f20803e080293f0014d4801e080dcb70047d8801c08005ad07431080208b919000060800ef9002c2c801620bae8002a0805567000cfc8012080058f4464c0802a6d83fc0192a945f805968e2fbc001008053ff006aa480a80800fd1017cf480660484e00002080f1370003f4801608006fd002b508056219b0c003c0802047000d0c80a28cc668003003d9280016,
  0x803cb5058d80803c0804e91000ab880120c6efc000aa2cbd0001236beec003008001d306681c801408017b90eb78480480803d3f00148c80a00800e2f00aadc800254f1300076080003b0ccb6480980800ceb03b69c810e08003770109b8828c08000e576740082e80981900048080114708e26080500800097073f00806c04e5d80018082a5ab000088800c0800e750030a080967258cc00a608000bf08001d30d2169000e33c0040072089417b000038801808c0980010080ca5b0019088006080cce9000b348042080003d080004f051d39006c1ee3100048a27ce000da6b1044003408000c1364ee481520800b2d00e860805e08cd3c007a29075003061f144400880815bb10000cc81040810e47000c34815a06097800e00800a970297088054082dbed000070804851b8a000521f38cc0092080f01d0010a880180800511011b78807e080089b07927c8018080042d04c354803c0800107010e5c800a,
  0x800a630114a0803c08024790281988010080625100faf88038080137b00e4e8802a0557740142080c383001440803208003470045f48046b28a50028433aeb8048c0800905052e7080e40248d80016080302306168c80c00804f75000eac80126865980024085410002a0800f4d0268a48030085bcc900008480b6080247d0010908012080011908002a102631500a608005817011c080062fbb240014bd5efc00340800eb7042a4480060801bd7025458804a04440400b2080298f0050a08002082bcb7000134800a37d3880038021c08007e0803d0d00151480060a9150007c08007274f75c884b008004c70117a8809208090170025e4802808117ef0001a4801203bca0004202895c0108080013d0561b4800c1e4344003c0800035080011b1497550020080279500640480842224fc009008e205d00001c82b208000f103e8d0808849eba0000e08ae59b00001c8004080d235003b34802408000a70800101100795401a,
  0x8011a11f35f4810c0814d710024e4812e0800595008d98806a080f3670059c4807a0881000096286a440262080230303b31082b808002ab05a12080e0be706000484b4db000360a8914003408020e700bf04803c01cd04000e0801ddb05576880a0080c8dd003dc88006334cbc006206f5f800400b73d80026579b44022e041d100010080006b08000718ffeb100a4790fa8000c081a02d0016d0803409250ff000018802a06f09c0090080136705262c80180802afb0b76b4802008045f500098c801201bac0003a086feed0000b4807a0c854800ac32ca00011c080742d00303882e6080013d2d02948410081b66d00053c80480805e07003a3c80280a3cec00080800277019a3c8018080232902d11c800414a45c00249a89240036080022d716400807e08007d300432c801e0324a8008a276714001e081342d0001c880ba0d71fc001a0810d2d001ff08018,
  0x800ceb213838802a0800593010714801608078e50029888018080015d06c73880f0ba3e58005c0800de70019f080280800d87006360802a0b8adc00200800f0b341dac801e55f9f000120c9491b000004807025d43c0012222288002a0e9fc4001e4027c8004a082415700010c804012f36c00144f7254001c080011b60219c81d6080395b0059d8803a0800ab500a2fc801e08000e5080020902eb79001e0812bad00167480860800c31012500801e0806fcb0006c4802e0888c69000048802a01f2fc024c56e86c01e6080017b071970814408006bb0150a8818608006f701adb48014c3ca340016045df8001408000e316b520808e08029e3001df4801a09579b10000108046088b829000084800208002d7023b4080127e9acc00a210268800521cff74001a056d800054025258003c064420006c13c298007c553590001208a1d4005608000c7080025116ce410042,
  0x802a5f005320805e4070c400680800c61002504800acc6a8000c20802881000ddc81560a2e500054027bf80028072e280006080048b11007c80060801e6d122dc0800c352458001e078c24002a080035f03403880300803f650007c8807a08000d308002091890150022043500002a0801fb50d8a2c805a2c26f800fe09ab80700001c822630ebb0004e0800af301a6ac801e08001f7080074b00bc59005608003a101b94c802e03b8b000bc08214d3000218813608059f5004a7c81a40868a0d00005481a63c6238009c080127103f7a0800c080609d023f48800a080008b187c14807e01c12800247a9550004a08008f90060bc8016021570006c090018003e08c17e900006480a003fffc000e08184e7000340808a08011d1002efc801c0309e40020db424400e2080332f077370813208018d7247cbc81940801f9703cd3c846c080862100056480140814b5b0028648018024674007e,
  0x80401b003348801e0b4e34005c0814d79001d5c80d0080b1bf0003e4810e32f598002a08000b3019a7c80ce080035f5e017880820818589000834807208005f302aae08024080002b10e438808608011a50021dc801c080085901b3cc80020859d55000290804e048c1401aa07dde0055c08025010138a8806e06c21400280dc1040050080220f06f4b48040080062f00438c80b4080037702d75c80ae1f375800860800f95020b9c802808052810322d4805608299830000d0803608014b1001c7c800ac09e10000c08001b1010308800e080946d003784805e08029bf0139e080660801e130028d4801808006c528d43c80146a5014002a0801ad7054178801657a02c002008002d702285c806a4d8a2802e40841aad0000a0830008107a10025a0803cde047800841337600054036158000a0805fb300089480120816e71001b00803c08002b308320880bc08341d50000508018146e60003a199be40026,
  0x80121f00299c80460804e5f0002e8803002eff8005608012290035cc802a0800a3900291880223770c4002408048470048e4802a08019b101be88814a03167402be08032f300109884382fb308000e0d0ccc00488f456c0012befee800660806c9b01eeec80640800b510227f480960d72f8006e1bbe94000a02e5180014080557901c0c080160800cb5070d4c809608530870001388002080020b00c734801e06a1680054080bb3d000980802e0800dcd3a4c04802c08002ef0800509007475001606efa0000c08002dd00634880b608207590002cc801cb0f46c0050021c3400420e30c000400801acf00f8408080027740005259cab40080080028d00c5e48102082b18900068880f60abc8c00d00800bf5084c84810420539402040c1035f00000482641f723c002270b150001408033730073e8804c09add0004a114a4c002e0806fb50003c0800c,
  0xf147c00325428f0006a08003054050fc8006075810008c1b38a80018035b58000c081c6f7000230800c03df4800462939c400140802a89043dbc80060bdb18002e08006651011b48036068bb000140952e8004044494800320802beb011614800a0800e5900f6f08020653bd000a008007370029d0800e045a04000c06115c0082056568000208003cb00e5dc821008001b70c236c826a08313c3000380828e1238b4024c1a03ec000418c5ac004265ff400002188c8c00060800293153070806a0a7f4c001208006b9005178801a646384000412c78c002608007790b1530801e8ae33c008e0804bb503c82880384fe50800220c7b5400300801f0f004614803c080050b8bafc4803e0babf0001c5ea53800360831c430002c480720800d01007548809c080bef9000150801e0a6bd4100000c8050,
  0x809cc1007d84801001a454000208021970089a8803a1931ac0018080017f411f0c8026082baab00098880480800355004f28800c0b2940001e1c9aec0022b50bc00002080b609002864805e219900007e0801583018024801868703c004a08140590005c081ea0805a3b00060c80de7dd75001380228c001b00804955000720800e81037c00248bc034026a6de0b8001e08042c5000d04801e283d50003a080e45500012c8008171884003c08028130065e48090affa5400060807f5b0020688022080004f02f43c803257a2e000840801f1b01ee68806008045f700c7d88036080555b0006ac8072028928000405ff40000c080011b0800551025cf9001a1834f4001e0804bcb042338802208006bb436254804208746470000f080ccc930780092612434002808700cd00003c829408a7c770000b486ce091ac67000020802808a98f1000090800605f1e40018,
  0xcb124001208008cb018078803201c69400420802717013280810204d164012cb9a5e403b408000df532834808a0d7c78006a082b36f00081c800808003353cb95c8010080022303b79c80600803ca700140480180803dbb00132c8014083ddc500064c801e1439f0002a0806557000e9c801c081d2970001ec801e2093e8006624bcc40012081a68003c06f2a00096080075501be94831a0e714000066dfd140016080058164f848800e0801b73004dd480220800ae700415880320808981001fb480048ac3cc006690eaf0001e7c8d2c005a9cd5000006144aec00680801bc004c0813bdf00209480501654f400720800071043d388054aa8f6000f408006650031f880260800d8700b6bc8012c97b6802aa05247c0054080a85f0032c4803c025ee400da080037705c42080c40ff3d8000608004fd00ae6c84fa08018e50c6c0880ae,
  0x8018670ac4cc80c607721001620202b4012a0246a8019a19a884000a0e8e9000540801091014bf880783e8a5800da0810b830012948030080db5500292c803a0801b3b1ee850801a0bc72eb0000048168066dc4000408089ff000534800208001a308002b300cbc10012326dac0034080788b0125348026080038f39f0888130080ca07003eb8805c054d10007808021e9002ae0808208007c900462c805408009a300d80c80de0801b2f0039a881380800a2129c11884d408000a3080033d0505e10138087c30008a09018b7000024801402f6ec000c08024cd00062c800a421d28001408003df0a6ae0804808000d310a050802418c788001e08016c300ab5c80600b74ac0168080768b00e4bc800402802c0074080a65d000b6c801c85242c00260802ce902c3a88018080f1a50008d8803a082951b00048c802a0801319012ff080ba0ff30c000e086a0870000408042062d2c00520847c800c6,
  0x80047f00457480ea99db10000a08006b918b994802620cb70002e0802ba301805483720800071025cb080cc218ef800380801855069578800c08022e10db490801005bcb000fe0817239000c64803a080006d3eb200800e089c2c001ea19038001c06acb000e60817639001f24808e0800c8370a44881b62ca3fc00fc08003d7019b6c806e0806dcd01e7b880360805111000efc80de083a11b0000a08082080018d02835c812e0802ea500ee4084922a343c007e080041901f16080401f9b600012068574000c080004f93270c800208007ed004d2080100800377150cc080a4027ef8000408007f702cd9080f6055e54015864762400900800d2b10a9fc802e082c2ab0000a880ec08000e916ac8080d81973f000220811b3700417c80060800a850070808050082d3cb0000a08070291f0000980800b2db85430800a08003ad0a2b94804e035a600006025b9c003c2de2ec0020,
  0x6057c001e05cb9801080805491021d3880680800d79007898816e159ee4015c063cac001cb79684002a503538005c0b534001360805a0d02ce1480600806371003264803010470c000208001e70340d08280080002f64aaf080f208030c701d92c806a08175910025c8803e01c00c002287ece8001426533000e408008f517a4e881000803aeb05446880f2080095f3147dc81928b42400010080033bd624e0801a080856300025480a81fe2ec006408315910001ec801208563170000f080e008000a30454d080580668400096083dda500036c800c08016072bfc448096080075104d430803008005150db69080620587b401360800025080008968ed41007a08000bf019a0c802e0800665008e50801409f96800a008022850008288246956d0c009e080008308002770f4041006408015d7007608802abc997c006604f908007a044f240004080783500702c804a08002e7080045d00cde90012,
  0x807c31002214821822d404001294be78027a08150f10001748038a3ae2402ee062df801c60818e290001bc80149b76ec0088080433702d264805437e84c003007e7d4000208002bd098278803c0800b1100148080d24559b400762816d0003c080002b0e29c8802008002f93b16f8804e29d31c00720800f070424488010080c457004128807a226b74002e0809c67009dc880240804253048000810a03f7b401560343c000a83a36d0002808000970d4760803048b6400084055cf8000c0affe000800808c6f0019a084300800065dcc8c0806e024fc4006a82bc9000560802af103584c80a60805980008081e03b00008880040800be93ecd00808c08001a500bed8804c0810e1f003270803c08010a500f3a8803c080021d073f20800ec2e84c00fc0fb044012a35959801220804483017bfc81544cd76c00620800b57024068800a,
  0x34ce8400e4080009502543484ec080092b002ba481400803c01009cc4807012a32c01c2068cb8011a0801b3700498c801e0801a210036a8801408142db0000d0806c4269b800540802fb3003ef0800604cacc000c3121f400063aa1400024404218001c29ebc000300800239008ca0802a08096d10003b480020881680030082bde700068880304ad4b8005e3000003d2aea48180701bd402820801d3f04d41881521ba91c006a085d265000030836c0cedd8005a03b7cc000e08001df07c14880303567f8001c5a04b0003e0ca8ec003401dea4001416ad3400541fa0740006080046329bf908006080e39f0060f48046311d48004856e608001ade048400ac0800b65058e6c805001b0bc00184d1ca4000a080365300064880620808d23002a64801ed4ba3800480363e800363ac4fc0010,
  0x8f020500003080320d560400300803143002bc4806a08085d5002bc8809c0801271190bc08038081c85b001e50808203ec4c00620b32b75000008810ed86cbc001608006558811c080540800dd3017bf8800e08020ff004ce4801801eb0c006a08012730b6178800603a104000608031ed02d960803608009c700804c803001fefc0098080137b001f6c804c08008e903591c8002172da800a60daea402a80e74e404bc09527c001ec122f800487923e8006a0806ebf00084c802ad51ec0006816ef70007cd6b198007223ba34007808000c50addb4800808004d54dafbc800a0800061080016740998140020267bc000ccca304002e08022250d74d8801808005290ebf688014041e7000541c16d8000a01cd64000e5494e8005808001bb41863880082b335800662ae7d4001cb1ff3c000208018b907a53080700900cf10000308012,
  0x800bb709a48480664a14e80012080024b03abec80124c1ba0009c080023b00b52880542b2f4000fc0af3e8002a08130cf00056c80ba08026c90f958085f4080fc6d000a8880780636b801860800e2f061ab4800608004d5065d70800c08047a501b698801c023c400066098cc4004e0800b470019f8800c065f40001808002b30731d0802608004ff013214801612e3b800306b7348001e0805989001bfc800801bb0c00640802e39007134809001ddb40036090fa57000048800208ee2a300001480345a366c0062028f2802320990b4100000c805c20b99c043e9c53b0000a7a457c0012080038f0906188024080c07d001470801e08007370040a48006080413b01213880183130680018a86f18001e0800be903a434800c16c614000e05dcf800be080c0650077ac80120800f0d0e72288002062cbc0072502ff0000a3c2c340006,
  0x800557007dbc80101a3afc0020080b3c500116c803a0915ab1000048802c048830004e0800c5b9d4af4825c089447500009c806c08000df08000ef0167650002081e6fd000620806403ddb8003c0868db900006080240800e2f5dc258803eb3de1400702e45d4005408005d102f604801409282ff000044816008010c9011544823c1d6734001e08001330188388042081736f0002ec80044b6d2c007e082ec03000150800628386c000e093598004202dd7c007c0800bcf02fc3484b008309f100018c80fc94cd34004e08003290ff4c8805a1cbb4c00180800e1d3a5fb4803e08077cf0006888012080045d003d84800a0ebe00000c026f58000e0298cc00060802b69018f40800a080253d005904800e021fb00028080098581ce40804809f6f00048031b60004827fe1000b054c310003acdcfd4006e0801a000400a85a000ec081a81b000178802a,
  0x845a2b000060800673947c0080085844008a9c6d00004e0808be100e7dc80ca0815100066080037303ef4c800632b4b8002a079fa4004a080013d58cd5084ce08001e7008f9c8022080008b114390803808110e3001c4080a00800119080022d06b281014486f1a800a408842a5000130800a080181d0011c48060080648500273c800c0844c3f00003c801208000c50313e08036080e3c500465c806c080013704d6ac80a841f10c00680d06cc000a0801b91000c488002a67864001e0560480024100002b4132a080d2080079f017f5c80840837d7b00005c82ee080dd890079d8809608016553038b481540865ad90000fc81882c8ed4000602f788005203cf0c00480820d7100015c8014dd02dc001c08119e7003924803003834c001821b55c0014080351d00250480884c16ac004402053c00d608c337d00001881dc08052970031a0804c0800e95003f1881b80801145011d98804e,
  0x63a288021c1ba3c000060813fff0038cc80f00801a2300cc4c837c376fbc00ba1a01d8010a872b3c004cc98cf40062603c580054083a27f0000b0801c0cac38005a0802bcd008bec80180801e490048cc80120b5d70007e08038b700606c82180d4e94007605a9780254080074b080085d0020b1004c08003e54a33e8800e1a8a3c0016080588d002a308018080045d09e4c0809c080619101d9e8806e9e6d4400f0084ad9b0000dc80be080028d96e01080020348c400580801bef00cc9c80303de87c00ba080008b3d744880380800c735a4178801e0800e1d0044fc801608000b50800167025ef100e6b1544c01320800eb90047c081ae32eadc01640ea3ac00580827e9f0007d480b0023a2c004808151510003ac80280800c891124ac808c080008b04d47c802a0812c00330088ca65000020801e080539501328c801649e468004832a46800088b2dd8001c,
  0x4ffd8004e02a244005405dc440064081466b0000cc80080800653003c1481ba089868000c08012af05e4a08014485f98005a3a6e14006a0800c6d0845d0805008030010a31b0807008005ad77ea1080bcd5fcc8012a08039bf004cd4801e080cff700562880020390bc002a080510b000310802a548014003c06fafc0040080021d007fd4807202c7600006148e840108083e97100048c80982c38cc01360802f7d000c1880361cd97c001a1fb44800580350b80060536f28005001aca800780a4ae80088d404a800d2080376101d46c8266081231f0002d88070080009d0aad4880c6080038f00f6b4803208039a70235a880ac7d74e0016a686444001003840c002c0809c2f0016548060080f0f700028480064199c80082080244100330c80300804d65013794800c0802dd300c924806005d96c003c33de84000e,
  0x81bae70011c480260802429002ff8800c01f0a0000608066cd0002cc8024ab1294004e06a550006a13008c007412deac020e021f4800aa080232f03604c82287265d400a8075904010c0806d7b0006b4803c028704002408044ad002d6c8018080023903c11480e604a5d0001808001b108009350095e1001008023dd004e00800608b0c9b00008480f823a7b4004c080300d0027fc8090ad595c0044080580d012d54803469b304002a09f25800540803367001f208048080141b00d4d0820001f6900006080dd350001c48022080817f0004808060080881f000cc0803646fb3c004418147401a80802c41006bc480cc080405d04841480f601fb780054d4631000ea1ae50c0056036c70001808f26000060a91fc00220801c8100aad080aa0800fd30388cc80060e021000480800eb100c76080ac080298f04b498818206632c00de,
  0x8023d502c2d0801c81fee8000e025bec00b4082893f0002ec80400800ef900f15c8018080214f1277c48044083f66b0001f481e408091990002c480ec08001bb039544800ac08a78009008136e50000d88054d6020000923ac6c400405d39cc0020355fac005808033d30005c4801a049bc8004608006df025494806208082d500d558806006a37800f009d689100000883603129b800f608b6f770000a4802e0800dff0015c0800e01ce7c00700c6ffc001e08009a94ea368803208013f301c28c82640927440016262a70004a080599f006fac8046080035f0c76b080188bfda0004e08000a30724d480480441fc0038080134f003104807c02b644004e56fc70000c08bd9eb0000488092080130d00149c800a0fc060000e08783c0070080e375000bdc801a080a9fd0019f084f6080052f003ad48026080100304c52880040e6f1000841b85680012,
  0x8001d30bd6d48052273288006e0800a21002b84800c0d676c0028080044f252e64802a0fdf5000120fcb0400020801d4b01a288806c1ee2f0001e0800119016654805208114350003f0818602f16c010a08bd00500005082944e518800c6084ec1700004c81920800e870938c88288126208002808000ad0800191070429000e080048b10f994802e082ce63000360800c0b9d48000211f534003408000fb016fd4803608090af007b9080c801b860001008006411488c0800877cdd000460806d2b00aecc80a808003013792cc800816e2b400de0c8438001c08014b112f9f080180542a0001ed9a484004831f23c001a081b7bd001220807c08009eb09a2d880140800449149300800a6282e400720856f800360800fe91da3248012085406d000168805a56c034004845963c001e10000532c065880c6069fb4005c080050908008f5002c3d0142085cecd0000308260,
  0x8067e500022c804c08003d1008fac802c082e3cd00019c8018b7cf1c000c067bc40022087b0a10000488024080000d16260080180800a21016230803c08002cfbf032880120800b290026dc8008c99014009a08a7c1b00003080144e1c48003a0803001007f8c805a080010708002bd012c610030081f3a90012c08140d07b40031008003356598e082d80906057000010804808031d50057e0805e9cf6840036080079d008e388048083c03d0000a880060801ec106f7d4807a080028708006cd009d29002e0800a61953cf4806608000b308001af04d581002c66a80800721b9604007008001d30249b4801e4d4798001e080099b0321cc800e080220900ee10801e3b7ca4004c73b3240072080049d0c2f2880060808a41001284808c083825b00067c8028080015b4bf03c8002135b60005208104450000e480aa02162800220a67cb900000c8066080283d02d7f88390080085328c4e88002082e093000acc800a08003ad013fe0800e080f75100028c803c,
  0x5df7b0004e08001c1234654808a436020000c0800e9b011a1880a208000fb01473c8006d61f2800320801087000d84800ca8650c0024080041900676480060801e4d0b38788036191354002a13c9280054080285d0040c0803a0549e400aa0823e8b0000888762083de1d00014c80760800dbd0034f8804e080a0df003e64809808496bd000104800a080147500f16881040801bbf007b208046080625100594c806c0800071af7a3c805c27aa240022080021d0cc300801204b42c000c0800f5b001134801408a7b1f000034801008062fb000294802c08001f708002dd0074b5001e087d9c3000098800a0800a3d005ff480360801de100ba48803c093150001e052644007a084bc000161d65740074083806f000044828008303bf0007ec82b479ccdc001e080833f00bd38810c0c97500176080201b000a4c813c082ec85000174804a083329b000058803c080065b032f80801e0835b250001c48052124860006e,
  0x80a02100046c80780804ac500037480ae5152900046080084100228c801802a90c0156082b9a90000d8804410000f10890e080940803ed700502881382c87b801a49de3c004ac1e08c8000c080247f0018b0807208046e5000f1c8046847fe0000604662c005a76c6e0001808025f9000930800e0801db3005a7480062f1418002870d9b80018080107b015b2881c408003d7010cc0804805723000520800709049d1c801e08000ad017d3080bc45f3e80060080568f002a68802a057634000478309c00802a9d6c000a0808ad70042d8800c2ca03000240fc1980008050128001e02267c00420801a230063b88012102874015a18972001a0512e6000be085126f0000fc8038080013900ba7c80b208019c700cb1082480800151080030104b981029e0800107023034800608000c72196a88018b881c800260f8714000a45490800cc,
  0x8011474866108058080004308002a51fec61004208041b70023f4801203f7f800200ac448002e0c428405220835bf70001088060035e080008084a7800cc0800dbd0240d0801001e6f0000225ef040012805478000408000959a62608020080244d0014208036b1f9dc002408040a9001bdc81020c98a8007605544c00080805b3d01294c808403947c000c3bf15c006c019fdc001e2a6e08001c080075706ee80802008007bb0986c0800c0814a97001ee8806c383510000430dc08006c1f7af000b03dfcd0039ccccf980148080035f048eb8810408010fd0571c0816c70d4a8003208000e3031ad480040801a4d059f94800e0800ddb00ec2080462aba9c000c2ee024008a08007c9313de8800c29307000fe08000a308001b72e090d000a080044f48600080181fc7d0003c080ca9d0003a8802008c4b7d0000388018080acaf0039b88006,
  0x805d4f000b6880180efa080006080253d001004803008083d50018ac80700800581081aec803e080085901f6c0810c080085d5e3b4880ae0d43ac012017801400de403410020c87c81800885e4028004408003ada37f2080462ac954030e0808b570090f8836408004eb137eb0801aa0327c0004081f5b50002ac80260802717035408800c0bc090001c0b1be8005cd34620002e0805ba302a75c80f64381c8006008005ab0106f8803608001a325fe9c8026960a6000420896dbd000094807e080048113562080040800907003378805c0811cf9001720803403ee08002008007cd001d78807e08022ed021b74803a0831847000678805c1c7f500090080149f0667708006080030101ec94801208016f906f580803cd775c800600249e8002401b80000580d5db000de0805a13014604801227f4b0017c1ae9b802fe080c941000ad480300aa73c0026,
  0x26344800067419b400420808e1500034880120e1cb400022fcd80003408b488d00001880427680e4000c197184001808019ab13767c801808001670d055480544e4614001e0803ee7028ff88030080772100b0b8805003e198004608000bf08000d302ec5d010808013eb004404802c080430f00052c804008000471a80a4803c086c4ab0000e480da01d858001c08054fd001da0803e080131905ce048052081de6d0000c080ce0802c9f08347c80d808005a701371480240812af9000104807c022c44001e08089630004f8806809e15b5000008820e10f7f400d80809995003da4828a08083b90022d8806401ef0000fc0a0a580030081d08f000d9880620a577c000601f2280018080064902f8d8811202301c02b40802b4b000574803c09cfd4004011ee9c001a0800359032b1080240800b51012818801e080c77300751c80161815c0002408090c1000498800e19ffcc0012,
  0x803ebd000d2c8002080065b003f5080360801b3101b8fc801e4e32d800de0800bfb2584248048080151f01993c80ac021f9c00443dc864017e08001af0d68c084ce0474fc0012080008911a9008300080009708001156ecd01000c179ce80056080dbf7001424800a314718000608003fb0202bc800e080078b00e200809a0973b9300002480380800aed050ef48024243a3c005a06a4e000120817eff00039480060840a270003d0802a080025705e0c480180800e1700b174803002912c001e065230000608038dd00257c801008030790119348036bdfe5800020e2c8400ca0800805042ba0806208c294001608000ad3a839080020804ccd00268c801c0801079100ac480ec080b0ed00223c804837742c0016080051b28f920803c6a94e8009814a958032a02e3dc0102081825100022083fcbf8f2801320801d5d000ae480040839365000204801e856080001a20b15c000a,
  0xae895c00165b62a8001a1331fc0004080014b03957c80c20ede7800b808185ff0014b8810408002691255d080100a2090003608024f700af5c8024082cf1700077481d695b7f006180800449086de08006080abaf002ec480121772f0000a0fd9a4004e080023b09c1808062080abd7001514800c080cbc3000154800c08124bd000134801c08000f110110c8030080018505f1fc80320808ef7010b50800a1289940090378024006608441df000090802401fe78007213325400368e0998003c025c80006650a83400140c12dc000c0810e8f0001fc801c080132d15f0cc80860803bc300f950820412617804d80800b5704846880180802737002dd880cc080061f737190801e0a7b8c00245a609c003023469c005c1a1cd400060806493001c48805404daa000d01c134000300800a67576de0803e0cc85c00160271080012,
  0x1077c0006608001df0800329012ef5002c080069d004c6c80180801337017d14801c08001d3043d6480b4080013908005270108250066080299b07ef0080e6b0f404051a08011ab257d0081b808005510f2cf081e40f9a98008009a718004001c0f8001408057010005608010100000b080000d4c2c010008080350902f3b0800c08002a5746c388022080065502b5cc80080800f290046cc803008000a308003970339dd007c080007108c7fc8038038d74002208008f500259880680853027000238804c060b100006080007f043a1c811a08000a708002570a3d71006e08039b302181481360588a800241473c0000608033470008c480540800b5d00500481aa0801ba702b878827237eed401da03932000ba0801d4100319c801c01b03c00420803b21000450801408007c9039b18804270ba0c00fa1553100014080061f138418802a0801bbf00d12c80160800cf70068288024080006d312ea0803032dd80002a6c3b9400480800cb310a6ac8014,
  0xc8dee50000048006080015d1df98080041275180056792c44016e08b8ff9000050813e0801e070600c480721cf130003a08000651e39e4812c0806c5f00452480120856e4900006080b00802c090902c080967fef440012d1eaf000f607291400408f00c4001208400310005a080126df74c000608657a3000030803208e439b00002c803c08003fb00c6ec805a0800151015a608040080004908000b511c8e1009c080b11100022880e408005770040e080420800a8500177c8020081ad31000bcc805208186290000a8854e08000350dd5048072296ee8020e11e11c00aa0336f800e4087da0100010080600817a4f0001c080121e42740010083e7a300042c800c08f976100003c8002056de0000a08012cd1503e4805c03bfd400044d931c000e0801e890090d08028a14ea000300801543000b408002083e49d00056c8016080aef5001650805a063aa400081a21b4000a08005bf006be8803c,
  0x9a54000044f3158002a09b2d4003262720000240819f2100237880040803f65043ef080620801a87000ecc808e080595d000390801a047d4c0034cafb9c04b044b7940116080056504634882140801a3f000a8081280836adb0007f080540805b49008158802a0801f010eb43c801008009c726c1cc800e8faff8004e52bbcc00280822409000234809e791710007610000e30f7854802a0801549035f70801415d268007008005ad007cf8801208004070c27cc800208002590239e0801e025e94006c0801ff300161c8040034d7c01621c597801e205a884014e08001eb08004d501465900f008001a3080022d012dc903a820f6e8002a0800f0d10017c8006080098f0018a8802c08035dd024c4080060800e870d964c80a0ae41ac013808010fd00d6ec800e0d3d180006081f8b900184c8034166a1c001a080116904034080180801c7311f2f08012080b5ab0002bc800c8f90b40024,
  0x45f3000f2025e2c01808b92440558089e72500004481201da68c01381273c400640a6f5c000c0949d7d000024800ea90a3000221fb924004e0800dd30591f08014b141f8005e5b155c0062302228001c08000439a0dd080840803143030c188024080671f001ec0805a08001d3009a14800602dd8000141fe1a8002890c4680054080637d0017a0800c0802593005d4880720801d3f0237fc80680800067046b64803401ca34013e1d3d900014080560b007448800c16acb0000a23bd4c008a0804d81007608827c0b8b9001d007e3d00018080510d000380809c5734e802f8d5a3c8019208007cdb9e4348032080bfa1000730804e1bf3440006045988003c081c739000310800a08136330002dc805402b29c0038d2e374001e0800df3001258806a08004c10097a480180800305080042d00582d0042080003d06edc08080,
  0xb618001622b015c032808006a101ad9c82f0668bb400060306800022080228500fe64805a45865800260805071001c84803401de8c000208013f301385080b20c822c004408165950001f48036020798002201ed8c000c0800c911937dc8030026664000e35d520007608005a7003da480c2080427d00095080300800305080037301ff1100a2622ffc0004081095b0000fc807401a314000a168a6800260802e330008ec802a0469e8005e026a6c01ee0faab0043812ef20004c0260b80042034f8c004208217030003c0801e28b324000c0800e8703a74c807a055dd8005e080f86f0004a480020863ca7000028814e08130690000e4800e0819fb10008808040080045d763200808c04ded8011408039cd0004c0804c080006714d348800e0bea84002822ac94002408027b9002f048018963bdc003608017e90021a88024,
  0xc544b3000004801e08000a3080010d01be39002203a34400200f4f4c001c03f3fc0036080064d0180908038c21ec00022027abc01e80852e530000648148026bbc025e0803f670070e080740800223022d0880300802b69001e88809c08070790052a0806aade47c00140816da70026848118080a9d9000d5c817a2051400086080298f004d248088080058f00f8c48032080be9f000a40802e0f261c008c03664c0018097a2400700e8314002608015bb0048b0803407de380192039ce40062a466e0047e1dce8c000ec5dc38001c08001f708002e700bbb1003c08020890008b880320800175019fc48082080022d00ea9080b6136d6c002408061f1002bfc80580806085000ccc813a165398001c0800e7501a5e08032080e9630002bc803c2f3744000c9429ac000a3ac518002a08017a5002c1c803027a80c000608005cb045ca8800608000650385d48086,
  0x8030bf001c048004085442d0001748062094868032e082dfbf00069c808a08e82eb0000188014084b58d000290800c08008a500fc3880060959fc005208040bd0006488002080004f05d88c8006a4be88001e0ab464000c081209b00041c806a377cd0000c08000ad080058f02c26901881331f801360800a7b0032ac803c06ec0400620d08e00018080a8a9002e30806a32afb4020a285a6801ec89d990004a1ecefc001e030ee00004076248001aa621b4000c080dc3900512c802a08001cd08006df00af89003c2000c0001008001b706b8e080060801003229dc4807408000df080011504660500dc08ad11d00003c8050080d661000e2484d80807a5900189c800e08cbe450000388018dba5f8001016dda8001208d6cc001a029660001808001d30148f080480801345023ce08022084d64b00008481dc0808609000c6481680800f430080bc8196080838f0037c8800c0b5a10003e,
  0x8009e305dddc801e0a30e2b00000880043ee83000380803e1d0018e080420801db700494c80120254d800342a26700008adb0c0002a2f48bc00060811a4d00082080ae08c76db00009480240be1a4004e080127901ba608004080138b001a588048081b557000138809e51e764006a0803599065b9881e60800bcf024264803208070a5000658827c080015b01c2508030395a50041e0801a4d001794800208003d100bab0806a08016f7135894804a05e4780012080287508ef848012080010d016580809a080064d04a8a4801e0808c39001230800e031e04007c08163f7000354809c091bb4003608043ed001f3880420800905023afc80383dff9c00881bdb5401620803c6b0415b080360805701015c9c800e33f03800480801183065d58803605867c00880802f510027b48072320148027215ccbc01c6080afab0009a880360800d87020acc802608003ad02e630803662d9d40018,
  0x3f4dac0032059f0000300566600034080085100d15882ba78b9e4008e124e4800060806f9b014604802a080055d1ffe48802668bb0403a0083b6c90000e482ae08a1edf00002080361e41bc00100249e40042080044353787080360bebe4000eb669380010080058100a908800e0802ba5027cc4803408003050a29cc801e45f8580044080052708005ad0089e100480815f8500253080040840e4f0003d8801450b66000100801c4b019c80808003ec80001e0802fab0027bc80460801f91000af880d20809d010004d4801a08001c90100608004080008b189eb8800c05c1c0004e282a8c014a0919a1100003080502c1ef000ac01a56800320aa4ec00a2091fa1300001080420807dd500124c819608000650cb040852e086fc4002a080e219000270801408001070cbd28802a081d51b0014bc80060800e2f778508801c0802fe7002250807a0805b2b00346c80d615c7b0000e,
  0x87ee0c013e098784f00002080e8080023b0df89080a429bbc804d808002c50239b88038020648001807662800360801a21000bd480360f3460001e0801aad0035e480a6080049d041148802a3c78b40026083b47700030880280808a5b0101b8805a14108400184c83b400a2081ee11000540800e0803b53018b9c805a0a6816f000010802e0829f5d00018c802402cb14001e878d900078080363b00aaa080143aa9a8028c08024df0ec6a0806e190e34003008001cf3c422c8028080092584f1d4802a08002231f5c00806e2e823c000a0800a6f030870815e080121f01237482a00804409003ab4822cae504c002a6843d8000807d07800587164180042080095573f32c80260b4d0bd000008801259f45c001c0800b9b001b3c80420804fa90003a88086080097104eeb480520800185126df8801e1b40a4000808353d500007c80160800f950069f080082d4640002e,
  0x9c1ed8002408009230055e0806208c124d00004c8088282b64010e035eb0014c86eb3800f00800095080015b0c4d39019232452c00de056bb8002e088ba4500003c800203c6e8000a08014bd015ec4807a020150002e08088670008348018081533b000b1c8038080b9a70005b4800a4cfc2001040d185800ac032040001e1372ec02721ddbe0017e0807a5700aa64806e08065f3006bf8801c023430001e2ae13c00420272d0010808000c7106d4083980a25500046080254b00069c80fc080337f0662c4804a1b1cb8002272c06c00322bd8f0000c08002e70d2a7880120803865000f448004080327b0009cc804208001b108002090184c9002c08020c5000bb0806a3d0134000608000a7030e708092099434b000014802249e408006e036d8400125589b800de08ef54006a01b648003008090df0012d880a4020270008a,
  0x801efd02c2cc84ce0800685008098803a080025706d20c802a0801459237120801e080006733228c8018086a61b000024801e0804aed000588802ca0ace000d208c3ffb00001c802e080774b0004e080360806b050002c4800ea69e08002a080015b08001f702c1d5000a080015103fe10800e45148c0022192cf00078a7c5e0004e0806b23000a148012ce796000b637b43c002a7b6860003a08000bfaadf0c8048082daa90000548092a9cc5800c0080006b03504880fa0800061083f7c821e080024b240368802408028df000a4082f4027298012c08005cb01e700802210d6f40036080138700fd50807e0800b155e90148066080076d0b7318812208024050b2624807ca02a14000e028bb0002a0800a3908aa0c80480921e7d00001c803a02a648001253df6c00363148c800480802a6b02a0d88012b1f26400140d7c2401b41a3e14001a57ffb0026a0a0354006a,
  0x27f0800181455e8000408003b3423270801202673c000e080277300f8f0804608002c505372480c664369800089a0d08003a79284c002c48ce44004c8e91f4003e0980f8002831e4080020db9008006c080050b00c3a08058120810006801c5a0003c125378003a080032903339c8048052374010a080015b09b570838a203be4038aba3808005408132af0002c080280a62f00006cd880400ae080025723db28805008028510bea98802e08003e51c70dc8036080065301d0a080ea08009eb0077ac802c08008bf0fe66c80f6045758002402b6c0001c08020ef0e9d4880480800161080022d023cb9001a080dbad006874800a0800eb12089b080660804e9101620c80140845d430001b4821063c11c00521387f800b4095aa6b000030803008004c7186c30802a08132a1000174807e08ab73d000060800c080d50d000168803c0e277000e6,
  0x3fdf8002413b3c00012032724001e10000138697608024349188007805d798003c0800313004f5082220803605009eac803008001155b608c80060800515004500803608001330cdc1480360800f4701bf4887080802d710085c88012084f33300003c8014134df4005e08023d505be30806208041f300b36c8012080009502762880360801795001e4c804c08004811605e4804a08216170013708012066f14006c0804d95000c1c802a0835b4b0004c08006030c5c005e10a6b800080800d2d12ac788036325034003608021c7000f10801008000ada7f7f080240800e950a9d58800821f6c800541d7550000c080279b001718806408002770e2830808c08153c50009c88042054074003c42be7c001608000c5357ab0802a1999a4000e08053ff0089608088080e78900279080bc12948801f60818abb0000fc804a01e688063a1077e4007e080137b05da688036080281b001164807a,
  0xbc1164003a0225f0007e2395bc003608028d90328f8800e0ed76c007608009d906dce080680d961008f808073930005a0804a0977a4005e730a7000020804be9000e248012b655980052080d9390004ec806208003350161808018080961f001610804808dc40001202f8fc002808030bf066504800c01e48c0024080376101926c803c0800a1f0199ec80180a4d71100000c804e0800407011ec880060800dd5113a6c80b6080006b080020b0334f1001c081919b0004f8803e08deb400f0082569f00094c80ac08012fd006abc80a8081631b0003fc802c080551b025ffc856408052b100032c82343b07c40010081011100015c80260800a319e4500808208a5d030000248006080144d007d108036024e1c001208001994bb9a0807a03892c00341061dc005008068ef00e7ac803a080023b0284d0802608003c701421c80a872f56c000a0333c0007a04414c000c1890640016,
  0x9f174005c08028210203b480b201d64002ee70241403b00800eb700265480480804dcf002614801e08001af09e248803a0800905694a04801a0802e1f09721080101bbcd00026a37cfc0070080006d08002d714c3950074080118110ddbc8040080004f080005307140d0030d916f4009808152a50000c480641bc3fc003808004cf00cea4807c080240b0cb40c80060d1d30001403f9f80070085dcf700004880020806997000364800a080011507b7b080f62a876c008662b8b800d845ddc802981a9da80086080115f02383c837e0839811000350808ad8f1e400760800065080044f028ad1004a02e13c003424a6ec001a080a0d9001720801608002bd227ea4800c08001f300ca2c806c04f3a4000c0801b6b00f8c480ae09cab00014080155f00285880660c1a5c001c182064004a029870001008251090001b08024080095f1123388012cae9e4000608004c1015198807a,
  0x800f4f00a11080143ec1f8001c200fd0004a04291c014a0222380036080009d08001bb0df34d032a0a956800543d17e000e80d52100018080006b05a6608074081b6470009f8800a072b34003c080a6f1005cf480368f5e00000c080edd700034880120800a612b728c80964c10e8002a5f29a40014080028708002a102e52d0018228df4000a0918cbb00001880ba4392840048082dc1f0001ec80a20fa2f000860f78ac017e08009850c7b7881c4080f38b000700803a080d7090003fc802c0f8b9400a6106c38002a081c9190002dc8066972fd8004a057a0400ea08003370061a080ee080199306336c80986e509400b208000470800581074e51019a0a4e3400782f641c001e0fbb300012080022300c34c802201ed08005a0e0724001ac7c0c0003c03f3f800a601c65c00180803b5903945c80560802da10010a08022,
  0x8013270028408006080079d054d9c80220800d010029708032d1281c000605810000a208000b5ca28e4803608016cf0031f0805a08040f9000bd4804c64d304008a08001fd93ce108252082b77700009c83e00805957008dd4820e081181f0002d08140083f84b000050801c0801cf30022f8804a08004eb004f8480105b34040002084d000048034130004c1b54d8002408011470fb73080320800713007fdc8036081d003000a40801602bc140020668fd40012065090001e08004ff01525c805e080260b064c38804a08060d900502480b46506ec00700714e401c2080640900025881e0080188f01114881222245340082080d4150004b081b8020c6000160855eaf000354805c080a141001f9c805ab2fda8000608000710465648070096ab0d0000248006080b15b0002108056120a9c001c08017d51142c480500810b5b00160c807008003fb01fddc801209ce2770000188008080045d00a9888034,
  0x29aef801180800185010a2880380800c8300d418828e0c8eb4037010991400020802c2305a848801c5e1f1000380800cb3002b4080d0081165100012080bc08208210002f880340800a8508bbc08014080119b02201880160a5ed7f00000c8012029b98006c08005150037508002cbf4ac00340800c31042b0480300802dc500156c801e56a678005a080430f0575ac8062084d04b00005080ea45794c004c080042d0b1a44801208772eb000060803ca0d118002002f0a8005807e0a8005a0d4c0402120820239000220858c08092e7001bd8800e48cdc40016080044900c840806e21a2ec001808029050036f4805208004a94cc89080ae0f9b340024040efc008c0869fc0040081ed03000774802604cd98002e0890e630000e4802408053f502cdcc801a01d1500034080006d02b1588024080003d08001f72a348100480804c8d040dd08048187da00026080006d020d8c802a,
  0x8000a708001c1071a45004c113994007208000f10237f0805002b31000ee08005e701809c801208256b500009080b40e69b8001808003fb08007370059e90074ddeb10002405ebe800400803e090017b8802ad4306400320804f25016030800a100000d879ccc8078c66984005059ecb40034080b98d000144801e03afc800e408001a300dd4080122c4e7c009212f3e80054037250006a9456cc004e08003ad00bfa080fc0802a5f098208809c627e1000121741a402dc41c6ac044408008dd003054804e08026290a41f0802a0807dbd0005c480500803cf101054c800c080108500122c80580809eb300431480020801b37007f10805e01e204008c080d81100036480285e81ec0002080c64f009c688018081d8910001e880beab3b1c0060d333bc000e08005ad00494080180800f31105bf0806008001752606f0807e080008908001c11fb7c5011a174ca0008a7485c40102,
  0x80f5210052a480cc080063d031dc480f0082eb400440803775005bcc800a268518001408009eb00703080360800ffd002f54800408019990369248006371cd0013a082657b0001e4811e0808c8900108084ce08087cb00045c8018080143b133dc4802c08007d300f43c80420800593040168800a080002f0eab1c812265c780001003daa00014db4fd8006a0800b1b4ee544805089704c0004081880b0002048018080020b4fd0ac800e0801c190a8310807e5fe2ec0054a9632400480800f17004154805e0806e3b01f980801a0803e0f005f24800608013af0c1840809408002230a5858801e4a0c4c006608007cf00c2108044080f4af000268801008008a53bda988038080eb6100633880180802acd003b18801c08026c30445b0805c080204704aac880d06b2b48007a7f735400120a80a000420881fc06ae0802231037540803c0838fcb000068803c96f650006401bf78000c0803ec30004b08002,
  0x91335f0000148040678bac001e08000178f54e8805408000bf64eb4080660a5b7c000c08009eb52b30c801208017a5003d6880300d7148006808019ed002618801c080009d08001990fe971000e43e77c000608058f9001a688082080003d080006b3abc55009e01fd1800180807d330002d880100800cbb008088800c08000efa5b400808c025418000a7ccd4c009008014cb033dd4803003a20c006005a14400560801a8700af58823a01d384063008630c005e0870dfb0000a8802a4f4acc009c08008e10a161c801e0801d95006450800808008ef00298080060805f330003dc80060801a2f009f38801c06a6b00090080259301ad30802a02b6a40038080009507ced4802a0800a5700a28880420c9dfc007808023a70006ec80100800ad90c7d648012080149900fe408012080c70d0004ec803608013eb0011708006080024b010af4802a08001eb0800295047011001e0ea954003c0801a9308786480661086300072,
  0x83260b0000b080060b9b54003427b5a401dc08003f166b5dc81560809f800be08001f329d114804819d3c400b00800d2b12a2ac804c0800cb500b19c802c04321c00221b0a9800a2080179b00321c805ab57040003008131ed00036080080f40100018080da77000fe080a00802ccb040620800e808d5c01c20818fd70001c082a0080003d080049303f7010064059da8006c04e1200032088ebad0000a480400800bb91d5674802625931000400812c770016b0801e0800a970048fc807408026530108748192a2c068000c01cf300078091e59d000020802801fa700006c82d6400a2aad240006c02cf8800bc18000170a14b08330083672b0000d0802e88b60c004a08d85e7000020800a080035901dab480360802ec308c5e080a21e1464000e080336700074080400808747000240800c085908002c08008e1648530821c08874fd00003880820801fff006da48038,
  0x456008048a080045d13a63480e0082827d00007c81060802513002148807206630c00440485cc00700800751003594800e06bb60004cb1757800c603b6c4001a080059909d5e8800c090290000aa86eac00aa082cc8f00011880a808018d1000ab8808208043ed00d6148036051378007808047fb0009a88024080085f0029d0805c03c208002a087ee4001e418198006402e8c00008080392303ddb0801c11b338001e080065b73a2a4808c080b38700ba1c8222cbe360021a0810f7b00105c825408008ad0fa16c80100800599007bb4809e0a4f817000008807043a1a8000831ed88002808032f30005b8802a03fdbc00060800fa1009948811a9c3e040030059a24005401b894003c75693c001e08007ed03eb38808616c5040024080f26500023c800608d7e800ac08006b93c5d60802a080016701b4bc804a071e780024,
  0x8001c11365d0807c2872f800620988b40034a98564003008f7a2f00003c80444924e400665afc080018080348b008068809a08754c0060080059f003c9c800605c508000c04c650000290fb4400180800e4b01db04801803061c005a0801e3d007958802808000493349988062080014b05eb64803a0802f0b0668708048080a7c90023a0807a22cdcc00c6024c2001b0080178d11f540842008007ed02068080d81c4090008212d0bc0054aecc6c003608153a70001f8805aa5b124001208001c1019aa0802c33fc3800584d7af80026080112d00d96c808e0bb9b0001e0818a870018e48044820f6400dc08002ef109d34808c0801343003d7c801e1351a0001e080002b6e4754805a31457000400801a2d000e70800e05e7e400e201a9d0001a0801f4909a63c80224d8b48002408002650096f080a40810e1f000d788030,
  0x80045d04caf4802c021634002408040670041b48082052d28002c0800a7b2208b0802e08013690d2924808a901920005408001eb080059500f2290030084828001808000e900f4f8804e0800a7f007f5c802a080b4e5000228801402a91000361a065c005a08002391a8430816c080cd3d000558808a01b24c002c081f2af0000a480cc709904000a08015f713b6c081100800bcf01bda08016082563f000b348012080025f095b5081ca1b7ab402440800b8d120b6481ec0800527034bfc807807209c00023a7fd8017208000590800095051c25000608075d10010088002123a7c001e12e788000a0801169002724802008f1db3000034803a10491000c60a439e900000c8114080546b0003e480a40361c4001e01f52800060804087001fdc8012b73f08004e0ccfc400300802840054080c6cd003bb4806a08041e7002e50801a08035bd01bf7c8040bd341402a008000fb00fb7c84d6,
  0x806781005ae480426b8440005a08005b300273c80120806b570200b8804e8589b4000c03db9c005a080e83d00048080bc08002390432388168080acf900624886106ace78000615669c002c0857c7d0000a4804c080819d00e1e4806e0f1ac0001608330850000b48002081af0000607f0c40028cc22bc004204b030002c0801a7b05dc68800a0ee5b4005a0802a25009b10800c080002f471918804808018fd00163880b008012c1003e98800a0800233080035f013c750018080012505edf480480800d87058fa4803608d22bd0000188056080010f00e06c80940c1fa4001e0690a8001e08ff14900002480c608001a502ab70804e66dc8c006e135488001e080327b0335b480ae16e0a0005a01db6c00700818809002154801480a04c0342038060018c08464710000388234081b9d7000260801008009f701ad00803c02f178006c080cec90005108006020c94000c,
  0x80cd000da32545c001e080010101474080100801a3500bee08018080b98900279080020800e1d02e30c80300a3d6c0006199e8000542fcc98004661ba4401020804bad006d3880a2327aa400140266b4000a08bdfe50000a8801e1348ec00a8080064902e824800c08001a50537cc80c608002d702acd880540bead0002608021c1001f3c80780c6017d00000480846bb51401d4080254f00428c82b808009c7008be4816801affc0022028980009c08000c7056f5880182f6418002608035d501d68c80340801ee30068dc808c0800971a98b24800a0807151007cf8801230447c003e0804f8500036880a0ddaaf80024048ab000060807a4b0002c4809608000e3080013d02086900540800dc91807b08006654f6c00e006dc4c007002b14c000e0804ce70100488022073c2c001e08020ab140b388006027aa400b0081649b00178480180801079000e2c8004,
  0x801591055898804808000c5013fa8803a08051cb004e0c807808082fd004344807a0254800076abf1bc000208032f9001930801c8da8d800bc08003cb068c2080be3eb2fc0122a6ee20002a080022308003df00698d0034af5d8c00140802c810012bc8256098850046408004810483f8806a0800b5100db9c802a080009d1f5f6080b004804000481b0530002280c484001a034be80004081c8a700015080121c323c001a08011a500146880641085d00060067fb0015ca41b28002008069b5019dd88018459508001e08016af0a4644800c223634012c08000fb405e8481540800bb900c594807242b1f0003819528000220816fc90001bc8030080035f0d5d8c803e3c8560018c65123802ce08028df00d71c828a073c18005e080037702550c8014081eb7500007c800c080c301001f2480280b92a4003608012730053a080200803f79038ae080b8,
  0x801db30184d8806a0801e9500168c80140cb62e700000480222494680018080007f080011b024ca9001a080009708008db01fc05002208007bb1f30e0803e01d1ac005a08001cf013210806008008e91b1cf0802a0806e7701b64481fc1d25cc0548080a43b00961c801c3d101c001407b19c0016053c8800380800595049dd880101870080006080100327324c80209783d4006608001337b6ee08030286e800012080141b0d78ac80400d76c4001408002bd080033500c8cd004e0801319000bd880a2063544001008020a101539c801208035c304971080020800511005f14800a01cdb80036085355b00024c800e4ec4d00096028624013c08014a118b28c80fe0800b4701f8d08004080031dc10968811a080026b01b8f4841a085448d000060819808010bb0011108044080043f141ba8805a05c77400546a44dc0030080f0e9001a3c807009eed4000629ec80000e03e7d400247c180c005a,
  0x29bf6c002a08053ef001e20803c04f528005801ef780048080235900c348834a0215bc01140816e41000dac8028080025908208c8012080810d00f2b8807a0800283334d0c8012bbbd60002aa9568c00160801f1b00b82080140805cbd00d8e8803c0812c49000100811e08015110a596c801413ace40060262e5c00c40808b9300567c806c021fcc0006087eddb000030801a03ceec00400201e40056338ab0002264fdc400780800fb500630c8012182b98020627cc5c035ad3ecb8002408190630012d0805a08003132a10b48046080064d60d1708024216a3800182aa638000608014b70033cc803c080373f001fa480444be15c004802dcbc002208047a5000d68802408092470011d0803c080385f000438802c081f33f00110080cc59fb8800422527dc012a04eb7000f80802ec1000aa080360801e4d0029e48004080041b04dcf48032,
  0x8003f104fb6c803003a35c0024857e8c0050020d44000a08001750a7538800c0c99000002080d3210005bc80a808178cd0003ac80960db38000581342b00018437760001a0eed3c005a0e9948018607075c00100805a1701c3ec80140377b401aa0800fef00df7082a606738400c4b2167c02c00803605000b44801814f11c0046080132d08a30080305038e0001218c18c001a20a2980040080015b1db8188060023448000608008db00b00480480801cb5069fe480f60802db304ae8081fa08000b50293a48072114a5800160817a4f0000b480a208005b300b44880fc080345500da4080a4080e4b5000188800608006d3390a7c800a08003a109d728806208012c1007334803a0800c071d3b2080d20800851249b7c80360665100032b4d27c001808967db0000348046080e90b00021080a408005290280a880589b101802ba03ea5c0048,
  0x6a79400022cd2d8002a0800f6700359c802e0933f9300001880480800be90061f8812e08031030158b4800a080189d00d03880240b3220003208006d902933c800608059b10035b0800a89714400440800f5900128c8064108c24002a02a078004a0807ef1002a0480cc080546d00ed5c812c36891400fc7ededc00b80802fb3002d0c80540802443000b1c804e08008e16fa7e882ac08002ef006690834e0801acf059664802c08008150a9234804008014cb05d33c801402cf540010,
]

theorem S0 : RSFrame.seg 52999881000000 52999881997426 0x514500000154544155001155551140515555015514555545144515555545514505145150555445550505554144500555514154405154501114555554555515515555154515555555514555555555555555555555545155555555555555555554555554555115555555555555555555155555555555555545555555555514544555555555555515555555555555554555555555555555555555515555555555555555554555555555555554555555555555555555555555115555555515555515555555555555555555545555555155555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555115555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999880991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52999881000000 52999882000000 52999881997426 0x514500000154544155001155551140515555015514555545144515555545514505145150555445550505554144500555514154405154501114555554555515515555154515555555514555555555555555555555545155555555555555555554555554555115555555555555555555155555555555555545555555555514544555555555555515555555555555554555555555555555555555515555555555555555554555555555555554555555555555555555555555115555555515555515555555555555555555545555555155555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555115555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999881 * 1000000 ≤ n → n < 52999882 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999881000000 52999880991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999881 <= b) (hhi : b < 52999882) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999881 52999882 RSData.cov b hb hlo hhi
