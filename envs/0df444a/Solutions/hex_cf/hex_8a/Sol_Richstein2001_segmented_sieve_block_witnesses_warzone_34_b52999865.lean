-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999865
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:54.22309+00:00
-- url     : https://prove2.me/submissions/7682a827-807f-4bee-bfc2-b7f04ac5e022

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999865. Every even n in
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
  0x2f4f5800a808003010076b88024938bd0000c08003050084f8801e08082250008848016326df000140fe2a8002408034f1005c60803c0802303008bb880660484cc003008003a104d0cc803c2e517c00521b1f20008a0802d1f03a8e4800208131150021e8801201b584002a08011e702bed080b42619e800de03be0405d00638440036080116f00cfe08010102480000243edcc003c81ba0400c00801cc900118c80760802c81006d08800c080326b00048080500800059080045d0a6fa100280801f9d002bb0801808003f505a12080065b7db40050059084001c08028c10046ec801e0801445063b4080500816cf30000e0800c08010bb0081f8802808018b9001db8807808028030070c88006948cfc001432a0140066aabfd800340800d6900d6e080240802531001ab8807a0dc6c400121b5a80001608ec2c001e08168e300097880a808005fb02d9d89528,
  0x801127055448800a0801297031314803e0309f8000a080017b01188c8002080c731000ce0803a0803ffd002ea4802a08004c100b62880080800abd05034880407bcb58000e080da2300018480be08000490346b080aa5050e400349138cc0008085aa7900004c805a0cb65000400860cfd000030804408005cf002e1880280802221071ef8800e0b359400242e2214006c08011632d5c5c8016080032900cb70800e0807195002fcc801c0800eef08badc803c79b35401520800c2f00154080ac06fb88005a0803095001ee480d402881c004001b93c00a22224c8015c100001d080010117e89103662a76ec004208001510141c080367eba0c0020080b92f006734808e7d8ed800840811bc900051080800807895000a108012080598900b8c4805a32bec80030082406500087880160800a5700210c800edd6b30003c0803ba5012248807208012b5004ba4803408035e700639c8068083dfcd00004c805a,
  0x80038b9ff2f4803c3457740026082a1c9000da88034bc9760003608022a3000b6480061bd0c800360800b650757d4802608002416a3570804208011452bac5c801626a840002c06e55800720a659400540803c97001fb4800a09feb80062d5488c00b438f84c006414733c001e5329380002080043f02ee1c800a08b2000062082ed5d00008c804608003350813308036080980b00072c805a0800a7f5ea91081aa0803b7b06acd4817008001618624cc83cc0813c9100035c805208b0e00014094208002a2b0024004608000c108000fb02788900f61425e400080341bc00040800ae58c5134806ed5e2a80030080072709260880460816e730007bc807804f434002609c65000d80818283000f20800a080102b0126848092bcac28001c0bd2d0003808002392fb8808166200bec0032080e2c1004030804c083c851000048800c081b4330001e0874c,
  0x853418002a240784000a0801951102a208008025150001e65214400601be92c00240800c8957c394801c08028df01332c8060d901f4002c08299cf00055480280c7eb400fe0804031000670846c0801bef003168803608004cf31d9c4801e034110010a5fceb4025e08001af03cbe08094081e18500073880060852540008b109d4003c0800481142334801c8743bc005a0800083055938801e0802a010487748044023584002a618460003408000f1072fa8802a4ed9a400080813f250000c480068cfe18004c080b9ad002af0803c080049d02a018809007bc1800321ef02c006605b01800ea08134ef0001dc813008008e94498d481fa055d80025208005937143ec807208e6d31000068803405097000367978bc002c01b9dc001608026c300cba08006d2729c001e0f35e8008c082869700014080e808df5c70000308012,
  0x22915c003c0801e0100c80c806008f13cf00002c80400800e2176a52c801a080026b00e7888006926f2c00060804831000a00807c0808b210001f8806c08025810657f0807408097d3000ab88168373b9801aa08088d30008ec825e0821b5f0005c880ea080095f00d90481c81b74840030bf3ee40010080109300669c801e0249a800180810e8f0002b8807227b4cc001e080103909e7d880200a2c6e50000088024080876b000410806402b27800c0080062b0063a8802abb626c0018080ab07001e54802a5fa0f0001402c498001c1413f000060809f89000cb480063c5d48005c08df1f300002080e8034d7003d40804e53009988833a0800a134d9bbc803e0803c1f007f28803410719000540800fad000fa8802408000430b7ea0800e087f3c900001c807c085e24003c080151f08256c80d41d34ac0024080a22f0001f4802212efa0001e04a67c0006080de4d0001688008,
  0x80c3e90013188586080006104a97c804408099490031c4802a2efa00000c0829183000c888004045ae0001a08008f5001a5c80420802a550015b880044504e00018080210d0503d08014080355103071880600802fcf01fad8809a080080f005c34804208020b9001230800ea42cb400340800329005eec800c16ebc4006c08022030b285480128c28a8003637773c002a08004d5004338805008031610004b880307084280034080075700f0308036080042d024024803c080079d08295c80ba19f4280054080060d055290806ea6c30c00e8048c2400c60800abd03a8788084756570006c0803b450025c88038430258007808170770009b8809c01c66005b6083b0ef00009c801e098598001a11a44c001608b038003622ba44002c34143400042ef0bc000c9b12dc00180f0594007e080156b0144a880500c7b0800041acfa0000e,
  0x802681005a38803c080a65d0013f0803c03fd28000625bdf400280800373a61d3c80c607fd70003e080bc3b005a648016c1daa8007e08039a701c0a4802a080028140b6188144080002918a5308036030abc04b608082450033d880122097cc005a5a5ee0004e080092304601480982b9844001c083664f0000b480c208033ad00d8c8804208005a7a20544801e040a38005a08411c10000648028141c84001e0812bed00016880020808a2300259c804e080005908002410cec99003606878c001e0800281d2d19080ba0807f8d0097cc80a2710ed8003008abd8001c04adc000380244d0000609090bb000014800a080035f629850802a080222b00921c80501429dc001e095080000a53b194001a46a97800e8080100f363eb8800e09298db000044802e0800313785910804e08016d90067748024080016f03bf64800e080074f1132108150a600d000c43000003842ad88170,
  0x449d4005a9c20500006d37314005a061d30003c086874900003883b4080397d0015508082a347840020080151f000db48036093eeb1000020808e080ed5b0008ac800e08263150000f880f401d640003e3a5304005e080929900b6b88024080150b006cc0803223396c018a0802e5b001d28802c0800c83002ff0806a0243b40062730648002a03ac9c005a0808ff90020b08054080042d2f47188052080032b0800511007b85001808666d1000024800e01e658001e8593c4002e08010730029a080620803143003244804c08040a30004bc8006dabae80026080735b0002d4804e080570b000b908094080016f8a31c886b0081df4d00039880521ec03c00120801ff304c680800808005f3023bd08006080cd3d001bd480120800e1d52eac0801c245748002c0804c1b008bf08046091a0af000024805425df34002c080315d004cac802e08001df08001f7030c19008430a5c0002008005ada0ee80800c,
  0x800067080016f28408900320801727002d8c800a0e1f00006c080e17f000d0882162a34d40092080560f002e4880a20802af100cbfc800a06f180005409f52800060800043076c8c803c080070994c2e4803e2c1d780006b8c8a40006020740000a08038c900c30c806208014e3016448801c49dc70006808015970294e0801008017f3001a40809e2b13ec00420801d7b0d58008082d64dfc003209f3037000008802e081234700279c8012080450501c3c88020080392f05cdc880ca03f6fc03de1d059803ea0801d4100314480241c44cc002a03e0e800141bcef0001c0803c9700223880080abd78002adc6f7c002a0801ad7079300801e89b57c00a237b58000040f5a48000c08009fd0032a080c80802a2500109080128574bc00180806c5f013904801c0804c99007404801e086ff2300007880bc033050002e08002b308003f101ee7d00500ba19590000048018,
  0x212f5c000604ef7000720269ec002e085574d0002d08062baec2c0034080018d01665c8008083c58f00004c803616c92800420414340004028a34008008d52530000648018080017b0e6d2c805e08225850008d0807e0c80f4001e08010790ced7880260495bc0042088a980042369c7c05e6031ab80162080454100230480020802ed3004e708028080ecb9000960800ed04a4c001e2f41b8006a080062b428de4807a0801b9d12e540806a0859671000114800e03785000a80bf90000160800aab0015e4c02a1d32800012080014b08005b3013c4500081b53b4001208017e10213c8807e08002e301cde480b802852400020800509018808804e080224b00098c801608015b510ea50800808099cb003aa0805208044d70010a480121530a800200aa39800f40800287054630810e08008716fa92c84f407f7b400060800d2b23a7a0802408ea9230000588010,
  0x6993c000c080006508000df42108d0012080bdb30004c880600800b475fa768800e089ad2f000074802e086719300006080c00800a8b001860800c08002d70b7768803004e3180026080d3970069348040080106903f99c810436867404ea080122300c6c080501163e000fa02f97c00188d51b400063e62500086023894004e08048f704776880120800de70d2424801c08063c500ab2480b001a36c003a01f218001adbe774005432cbe40016080302900d0508012080954b000864809c083583300045c80380802c0f001e5c80600804937000514803a2774700006080025105cc04807810cfa40014085702f0001b4805e0803bcb0003f080560925c4002808018e5006d44801a08000e9c06200805801bb1002c03bd73001f60800f472b6fbc812c0a581c00ae080153700e6d080324fb22c00d21a0d980022087c68100018c8002b0066000545df8c8007e,
  0x1ff3300078080003d337fa0807e07db4c003c080594b00382480300803cf102e9ac801e0800ab505ce7080946bee78000c790a7000141e6a78013e080387d0050148156897c8000a0042fc001a00802da901030080060938cc00cc08021c10118fc834008006d3373e6c80a4080a32100100c803a0806c73005220804414e3a8001e080fd7b00010480220a7b08007808002b3011c588006080027708002a500cbad0018067c44001a080089f005488800a0800a93011f1c809008003c700d71c80440803d190043dc806408002237cf5848032080107b0168d08024118d080028032388001e33ffe40042080010f0225a8808c84eba002200800871002ca0814608150c10007f4846e0b7ce8000a080059f03966c800608013ff0cf078800608277cd00012c802c0824a730009f4806c301144005a56168800c005db7800460800df31e4d7c8092080016700a34880300c21b80022,
  0x80011b01242c80260813e8f00089080be08005f38cd48c805001d3fc002a2c6a40000608042d303d0048030b586c40016081732d00250880140800067050780801e08033a3000c4480341306440024080040f03312c802c083af69000394802e0800a4917aea0867e08b1dc000e0803d9d031c8880640801f910d5f0080ce08002dd011d1480040230c4001a035818008a092d6400100272dc001e0801bbf0015a8806e0800c6d021a2480060802b4f0064f0805a1bb9bc00542401b400469e3d4800861a456c002209367800240919447000030801e89b0a40020080085f1652ec800a080157d04efc0805c080452b001a08806c4107d0000a08001150565a4800e0e4500004e0bd32c00600812f9b0002ec802808277eb000c548002082ebdd000050800c02157800124928d4000c08004c100e3cc8084080800f0002a4802208003e5004cb080182bb4800038,
  0x383b0c003a04e61800440800049080022d11f9910084080acd9001498810208019b5100324818a046d10004e0291cc007e0800959031fc880380800e215256588190080229d00256880ba0800f43003174800c08010a500e5148050080cf9d00480480e408010bb003a34800c080010159830c821a080758b000bb8804e08051710006e4802c080092f076c4c802808082fd012edc801e0808c27006648806c0805e85003390802a0477e4005cb0c4dc0090080028707ac6c803c08c6e9500001c805e084b9d100003080260bf6bc005a0aab9000580808ac10130208078085a57100009080060893c4015c08001390173c480140819c37000124802a065dd000220801ae3006c6c807e08003f101be10804e081f501000e0480ba08007bb4981208074085c9c5000038849605bf74001a230a98009a06b34c00146ae6ec001608000830800407070e91002c23b02800300805a290009f8806c278bc0000a08007cf0035348018,
  0x80351d000c00802cae1268000608040f70115c4805408001cd00bf5c804c03c96c000cafe204004459a91c000c1674ac02b6080059500db1880ae084d6530001bc800e07a8c00066084814500037c80120803aa5000c70806a14f1e400500800bcb00478c807e08078a10003a080880800c4100ab90805c08007570028e880a83236d802dc080844100863080520806b2300af44801e084c74100021080a80bb0e00024096048001426eaf0002a0813adb002c74808a080240b005768801608078e5001b6c807806eba4006ea1c5700138080028100ede08016080086946740c8042080001f0e9f708072021984014008b223d00007c80720800f6b13eda88040084cfd50000d88006210f9c0054026a54005c08119a500192481840877a31000114809c1aabdc00fc157aac01ca19d690007e058964000a086a2b9000060805a080413f002f7c80260802dc70016a0802a,
  0x4ab728024e02d7f4002865952c001a03c1b8004808003770f8008802808032ad000948801e04bcfc0002080076d04916880a00806e290006a8806805e4f801129ab6840014080e56700073c8034080059303ddf48026039d5800f07eb7b8001e0805d31000bec80100253ec003206fa48007211925400160d9488002408004430cb070819a39443c008a080279b0029f8800a0849d5d0002ac8054953d0c002403ed6c0020301bdc00340c7d4c009608016c3002070803c02dee8002079a0480094080c88d002130805008000350a051080105866b000e01dc05000780805a1f027f2080a207105402e0059fc40012080233300f048801a080125f00277c800a0800d3d123a5080262aa25c005808b307500003c81c2080061f296a30832a0e0484002008034630009f48006b7cf10000a08006c50032c4801e,
  0x278350002201f16400088e1fe4004c01d184002404f5cc0024080266500d2b4800e0338a800400804c07008bc8800c13b3c0011a0c987c011a0835d1f000288809c406e600044063f0800c01a60f8009408044090046b08024080019108ec6880c80836b39000298810830c238000a080640101b47481620580b0001a062f6c0042054ae800120800907032e84815a08d8f9100006081220a984c002e460f800050939520005a0821ed70007f481440800cc715c8b4812408001c914ed1c80320307280004082a72b000750801807adc0009059ec20002008054f700062080f00800935138e80802e3d6ecc005a080006708000fb04ab510134040b88002237f434004808063d90003cc803208016cf030b30800a08021490142d4817c089c2e1000034804c0ef2a4005429235c00e006617c000608047710218a88190,
  0x11731800740817c6b000110802a0800dc907c45c80fa02c44800c008004090de8888128080044f00a6e881ec3697a0008208000479cfd748032766948006408007090842108050080058104961080b808000b503456080360800dd51acde480062def28000608000e9031ca4803e7a3620006a03d1dc0020565d9c007c080701f001f5c80f008104cb00101481760985b80034080008b080022d221461003e0800ce5001844801e0801003090a28807e0825d03000a9c800a20fc58002c080036d020e00816022b84000c867cdb0033a2003dc0002a1a118001208002594bbaf480180801723000c8c801c16cc44000808004ff05026c80640826b6300012c80020787f0001e080305500a5bc8012080009503bab0801c080085f001fc880240800397680310806cafbbe8015c0800989066120801403450800940803d3304a4f0800e082f4170004ac81aa08004a301ace080c01210600258,
  0x80844f0002208018151f90000680aa24005e0847080002080bb09002f9c802e080fd97000708806604071c000215cde8004622ed7400ae080014b00d710801a0806c6701440480580806e930042b4807a081bee7000fe881c20f448c01ea123d20000e0800a93208624807e36605800a60ad4e400020a35ffd000008800a0800347188a9c805a0801391001470800619fdc4010408003ad0052ac8052060b5800140800be9064e108084080cb03000958803c08005290ae850807081c870001409bf065000008809c08001b1023f50800a01ee4c00ae084e2b3000060806c233d4801fe079e5400ce084566d00031081d80803ff10003c0805c0809f890068988118080653f0002b881e89b5a78001803cff8001e11dcdc00281baac40060030624002a1ccf08003e0cbc6eb000004805808001c90c1a0480b4080236b016e3c804e0312180048,
  0x8005110800527005ea9003a080156500449480020a44400042a3d48c00400826a3d00018c8014087ccbb00004c801001b60c007202313000600801ae30eca90802008016d90e56108088303c0004980803cf700d3508012080051b01509c8008080b53f0045c480482924b4002a0794f800100807dbd000ca8800e0800265021604800a31b1f800680800305216a788006071e7c006408095ad00018c805a10000890324f08026020b94008e0e491800960800e21002d8481d40800b470072cc81e60812d25000498801a054c1400600504c4003053746c0178088670100005482d6b2c668003e040f7c00068ac67000060801ca3006d64801808001b7ac3cf4800608016c300c448801c0800b9b003630808c08096350087e8800a0808dad0030e48044080017f0969c48012080036d03ec1880660812947001e64800a0805eb7007008804402ad9000280e5f8003fe027a4c0012,
  0x244fc400be1ef5b80308080015b08001eb0e1b1901f608021e5009d2c8030080003d0800049049f5d0014985094001e0802fb3014708801208009052c1ea480240820e1500007c80cc080152b012b3c806a0632d0000608015f703d98c8018080024bcef8bc800e080469d00d82880180806b890099b8809c080037301d2d0801e080325d055e44805eace588007408003c70559f08004812028008a08000b308001c90330cd00980805623000644806a751cb0017c082d2e10004e881e408002a1063cf080080800be1010f4080220da49c000e0290600052080023b049d7c80260801a51001ab080520800acf008fac806e086670700005080161738d4001e0801fe7006ca8800808079690088b880484658c802a45d432000920831ec10003c48058080bb1f00015c8062080102b1b0b9880400828aa7000a9881040801a2f0cda80806a70b2dc00540962e9b00000c8014086b8e700003480ea24fad8015618a5ec02500803f5900beec8002,
  0x83bea300017c801c0252cc0018052eb4003201eb50001e0e901400487bbfbc001e06fa58006c267f100016221e140032080263f02dec0806004c180003608005b30064f480360790a8002e179424003234b89800183a7e7801080801cf306fae8808e08005f300ba6c805005bce400942c556c0066080a76f00088881f40224500058080008308001610a2421007e10443c01e604366800140813e9b0004708012080059f0034dc802e083b017000630801408061f1007a98800c0800e1d1a30b0800c08005ad00bf78801201fff4004ea1982800fcca9d6001fc0219780048080098f06af6880c0037458008ad09d64000e0806fbb00054880121a0b64008a081241300041080b813ef0000e4a7887800b008179b9000448801e24253c001008435730002ac80320800c9502412880420800f7f004c7c8018,
  0x80677900207c801408032c900742480120800f5b0147588072080a12f0011ec801c080164f1d148c8002080118d009fe8803c0807e410002c080942944c8008a08012bf1f6e5480680f57a400100d89b4007a01c460001c12ee68003609adb7500000c80241589ac0482086a35d0000d0816e082d59900008c81d40818e4b0000ec80160276000002aa8564008a0800b990d6fd8807c08016e11fbed0801402a5c8005e08041f30010bc809045762c000c08017b302cb2c80a4086a69100005c80060801c2d09788080100801ea10664e0802a08a43bf0000e4806c087447700003c8026949b2800060802b3f001ccc8010391c8c0084080b05100018c807e080049d23a2e881380ee908024c08009d90017108024080c037001368800e08001851dceac80789525ec008e1000017286a4083a208014990e63ac80f0080024b080068500c68500021c3ef8000c08004b1006200801e0c1d24000a08507bf000030801a,
  0x1f36e4003c10e85400280801ad70023c4801a0802a8300ea70807c0230e805340d95300186080d94300012c80e40e87f4001806d014007a0801d1b1975188030083da030003588030080d8ad000208806408001af08001d3069ff1004e0802add0069fc80060b566800240e8f80002a03147c001a080f931005df880060667e4006008006832d148c801c08034f102613c80381659ec009008009e303c0ec802a4cb490001211389c0072038e48000cc164900024121588000a230fdc003601ca880080080363b0217b88142707e8c0272100004fa247c0806caf90b80016080e63f006dec803c08033f104347c822a0825fe500013081c6080576d00e51481d6197a38004008012b9001398802015698800062ab1740082038b08000e0255740028080094d0019bc80140800463135d0c8004080044305fc048048851f4c000c,
  0x4ea98001216a19c00240801cc9178d94802608000e5080061101af6100b2080540d0009248122080027708002ef013bc9007c611100013a089683b00003481960a13a0001ea5276c01b80809d9700e92c801008014e700146480120803d790015f080b0080128f001390803a0567e4003c136c2c001e021cd80008215ea800a0080014b099138800e028664002227af980032033bcc004842403c0018057a7c043c3b7e7c0032080059364b02880242922700076429774003c08180ef0000fc81704c659401740c9e44017808c43c000608021f1015a98801801f668000c2d8e8000f80802e9d0113b0804605559c000c3cf6cc005aae571800503c0668008408687a30001708024080166d0014988034d78f200008080020b082510808e081b149000744806608008710096d8801a0800dfd0aa69c80280ae9cc008c,
  0x43e944006608001c94d1e80800cc5a4d8004e1776a400340805fb301ceb4807e03d0f8001a3d838c004608004b10e3d1880387430380028080138b0b4168807808010af01d358802c534860006408380830000a8808023b138002a841cac02801c953c001a03b6f0000a371f7c00445d41ec0016085fb75000078804401b700002a3750dc004e08007576e0890801e08982a500004c8046080026b00de1880ce08002a101f48480ea085215d000148843808017d5004478803408015650ab9008026080058f60fd948040065dcc000c082cbdb0000cc803841d8a4003a03ac68001e11b7f4009808906c0004087ec5900002480060803af30027d8801e080983b00d50c802c15b84c0010023514003c1bd3d4009e095c50003c0871dc1000038811a023e9c01c20a8f2000360800607025324800a080085d007ce08024,
  0x4e0cd8004808002dd080043f01a629003608024a10778a4801418e924006a080079d02fbe08036080014b080015b219bdd00ec0810189001c94804c08167b3000b0483180200f4029c08130c10002e4802208031d5002b68809c0a9ce0002008030290004a0805a0800e8701ad9480120800c830a674880469515dc002a05e9f800200a9dd0f0000088094082016d000d808132825444005c6f061c000a01aa90008011cf50005467b098001618150c002c0711bc003c08ea6fb000034800a08000fb08001cd18d3f9402402769000080802ea30112c0803a6d958400329f7388004808002c501130880c608000670800089034abd002208019330f95e8805a080085322122c815c080d15900036c837a082473d0007b8801604233c004408026c30421b48042080147103de7080340caff80080084483300008880f40800b8d0013e0829a02927400020800373014b18800c033d7000280800049039480801a,
  0x8041f30070d880b408020b905ecd0803a1816a400180821e45000ffc804a0809a4b000b3880540494b0001608010f1004b0c800608000e908001070236b9002cd35b00003a46d8ec003008003b900c774803e080975100257082be0816c39001264820e08003c7051d38805a080003b0a6c5c80300800107493a6480663a8c480294080011b366a50802cc58768002408092d7006b3080220800e2f00e25c8008129694003408023090663fc800808083e7000ed480300a123b700001480c6080079f465268811a0e4494000c02567c00120890cd70000c880040800ec300954080960801343001884802408170e9000b0480a80628d400480b63dc00546619a4009c68dd8c009e2ccb90026408005ad01aba8820208001b101d28c80506d021c004c7f0bfc000c097cbc001e0339a8001a0800ceb0c299c804201f0c000060800b47312cac805a0b2700000a030b4c002a,
  0x8257f500008480500912dc900001c802e5fcbb0000808150430004c08012b50c0c0046080003d08000c1040dd1000c0801b6b00184880601b3a3800ec080da9f000b2081d4029198022e01b094001c0801633009744807e08015c100631880f809e1e4700000880f6044edc00160800bb70023a0800c087a9410000d8804e08016090071ac805c0800eb700c5ec804816b13c002208004c77753e08014080021d0312e8800615d03c001e7323d000460801ddb0121a48024c9e154003006245400600802f290087e48060aed7c40036099f90013a0808f7100aae4815621269004720a6f14003204bdb8000408000e321a4a080840fbfe8004208004452946cc80a208005990391b080c60801e4d0088a48080080e07b0007fc809c21004c000a06b688001e099c9c000608005b3869610803c08031a9000708802c042ee0007801e0100042080011b08003050348dd002a,
  0x80052f00389080360801d5d002a1480125a14e0029e08001f335351480b60957f8004602589c00080800eb91a4c04803a080079f0172c8801e0837e11000474807808005bf32e7048404083ac6300019c802e4470a8004a5064ac001e080025f0093b88016025c74004e08026dd001f8080180808335001fb08008091dc0005e08003b90da78480560804d33001568801c080650b000de0803808031390017508240080060701a0908022cb7504009e080063d017d1080c008009771c067080a80831f870004a081680800b03001df0813c087b6550000a8806e0d98d4007213b968000a05d99c001e01b7f801162294bc001cd84e3c00061c5e880024080e219000a508084080076102efc8803c080067f038cd0812063141001a404d5080186080028102de4c8066085196700009080080807027000be0801e1f813c0012080f3770004008048136cd00054068758023e,
  0x4c11c0003602bf440018093278500000c801e08013ff0a96f8802a08006f10056f4806210e59000f056e1f000a208027d100dbc4802a66c0b8014a080a07500370c816e088b9e100005882d00cdd18014e0800b5100150c81880814c590000ac804011cc640060043a4c001804d57400063800003b3e6208014080623b01e868804608050710077f4801201d2980012080153d02bd0480509775fc0046080bd35000348800c080556700156080622bb4fc00ee0204c000e05f74000030080193318d120804807195000b2283df400b6081e6710019c080d00d7be000a4336098004e08718b500009480280c1a64009c08874c002408016eb00483c8060080986f00524481580474ec00f656fb3000701d38b000800801c5501f090807615716400cc0802f5700246c803c9002c4000208008cb006df0801808002a11a5e808048,
  0xf11a0001e0cfedc008c038834002208013f91596a8803e68c1d400060802531082dc080186e6a700028248f40001a3911ec001ed2eab000041b09d800380801079025378801e0489a4007608001f72394f0802ac8c904001e10bc60000c5c197800240563400024140268003808002e30c357880ac6444f0002621ed8c001c0822625000204801e080014b14cf70806e0c37f400ac27e55c002a080178d13bd3880a8080012511a468801840246800600800f53065b088084080229f06bd60801e48366c00448bf6dc008e08c4c002940801af315edd882001135d8003a08004d506036c8062080064901bda0801c080144500112880900800bf501abc882e2080010d07263c8008dc84c40070081a53f000f3c8002080032b007b10800603b98c002a083db13000190805202e77c008c193a2c003a,
  0x806899000ec08010080019900b9a0800288932400060ab71000542b8698002a083602b00011c853a08579710000e0801c08002dd022a888020080041b039d48803a098814001208021af000ed08014080063d1b83c88016287ea4001e08000c1014280800c1ecbb8004e080c40100012c80a80801edd07140c802a0800049c9a33880c608343bd00018c802a070a5801ac38785000280bd8a0003e01d984000a08002ab04a3d0800c306ca8001e054a2c0060b9106c000c08005cb0083f4805c2c4d3c00060e332000220802501000bac80020544780006bbeeb40048080a7d10030148010773004003c08054d101b03c800e94aaf800b2432b64002c084a6e300004c808816220401940c8e19b00000484c208000710800481028c71023a08510410002b4802e080003d080033b178ec100963f3c5400201b1d5400041de38c00300800fad17193c8006,
  0x8069bb001bb080062b84fc0082d02a2000181532d000260b467c003408001851a2404804e08000b30943e0804808000e9080013d098cd10102c1c08c001852df9402b2c317b8001409b08c5000010807e1ed46c00640bc19c00320805705003188841208002dd00a14c800208001eb00d040805a03d22c00549c7f94004207dc2000041de938003808476830000588042080069d026674800a0800283211a108036063d1400120800151080043f02a5410030080006b06f3608014022538002a08006a107f2a4810c080f2810004ec80ae05adb000bc05da1800060802b27001c9c800c867e8c000cb3d604003c17bbd4003a0801a3f0474f0805a033234001208004e10e4df88018081d9c30006a880140801c730109608060080143b0079608052080006531923c803c080038f00ce048030080006708000950380ad00aa0800ac10fb5d0806620919401240800fef3eb62c821e,
  0x42bf40012080050309f8d080360803c290689f4801a0800241015950800a080078b005fdc80b4029a54007a08004c705606080d00801297173b8080e4080071f470d78809822c1a800fa0801693029acc8032080041b00b090803408000e5051d98809808002e3007a48801c044be0052a080031d01040c806c0a61cc00600800829023ad4800c080d67b0007e48004080189b001104801809e25c0014080034701d03c80520800167080038b013c6900900801b4f06b59880a4020810000423e3c8001a08126d700295c800c080183b09d33c80d08f741400060802fdd0007b080eac1ead4023c0800277008a5c8118820014000c07cb6c00a2080316d00277880080800ffd00a1388042080085d0b7e54802e080058f75df0880440800c6d358a2080243340a80006080440b0006c480c60806c5b00364080d86cc5b001c81271800004080013305eab8801808000250667f880420800755004014811c26bf1c010e,
  0xa2d1340008083fa010000bc803aa0bdb00030d61c10007802694000140803b9f03660880160800fe905ee84805a08002e71423c8805c082970500010080347e0a38001e0824715000084805a080016706aa8880382e1378003a0522e4001e08009f7249018802008025e1001e28803a0ac4c4046e08002cf0469f8843e020034000608005091254f0801808000f104ddc080740803a630008d8801808007eb031e68801844eda8000c3d7360001c24ade80002670dd40060080021d08002c500995d008426d1c400885bad54000c08000c7080028101a70d00800800515080056500686d001e029318002e080007f0c64ec80269d7b30003a038c34000c080026974c0948038d900fc007e0abb480006080062b98ae5480c002206c01e608002cf293a8082700800b6f36e42080d801acf000240b50743000008800acefae4006e0800a3d010d488076080c3470026f4803c,
  0x2156f4000206395000300d61b00024080ae71000308807c073ef00006080160702e6ec80021a79800046080005308d1bc800c470c7c001e0801475003ea080440393c80012080275501c5bc80dc14ff94021c08041590081b480200802f5102829480fa08003f50ab6308008080048b14ccc0800c08011270f809880180801367027e18804208083ed0067ac80480800f7f03d8f4826840c17c003c1317cc001a4e645800180801c2d002d38801e080187f07f414801608001b7377c10805a06ed0c004a2eab28003a08482ef00017480b6045608008a0801d7d001d54801c0800ce3043b84804a083a3250006888040081070f000f18800269fd0c00460800a6f1c531880a409e9979000010818c08167d70000c88208046b180266cfc11c01da0810e65000188805a0800ec300b26c804208001af00d4508018080164f086de0801008002811b21c08038821450001208001f710726c804c,
  0x80715d000b10802608013450159bc80dc0801813001dac809208005c9041c18810831c828003008030790024b8804001de68006208038650009bc808ab8d08002e807dcf0027608bad1b00001c801c30198c000c0c3bc400060800a810a2dc880b4080006b054600808c0800e870012e8801c0800779973950808647bcdc0012021e800004043a88004e4daa5c007e4369e0003604e18c000829458c0046081e13700007880180ee9680014020680000a08015c503c18c801a080020b01542880d2080004708001670a904d000408e05c00181ae85400720b6a180024131490003c080003578ded880500240980018081270d003d5880a088fb4800c605ed9400e6117470012c08004c105cf0880b8179b68001a080144d116c3c802a050900002ea3395c003808004930054d480a6322e1802dc0800f47049b3081fe,
  0x8043cf00115480300800aed4c804c8048081aff5000224806a08002a108007c9008be1003808002dd00a010830c082474b00006881da09263bb00001c801e062fa8008e0365c40048027fb40024038c940018080c4370032f48006bbcab8007408009eb062030806a30294c0116b46d30021c0803b2d0096e8802802b2180018a6c068003c4034a0001e08000c501f08c80200802c0900893c800a1b86100006080127100137480020819ad50016c080a81fe5f000d6081a50f00080480ce0800599387188801e0800fef130e3484bc34348c0094080472f017a848030c57ffc00662a4c200020410f20001e087be450001848028080e507000234800c10fe6c001232b038006208001752ab76481180802e9709e7b4803c0ad28c00268616a0004202de840004080224b0efdfc8066067548005c08004a98e02708042234ab4000a080546b0004688024,
  0x768f88009605fd74002a0802069000ef88004134580001402e028000c08003fb78f8c0800a40fb3c001402c6140232080119b470ca0820a020c34001e0800e5900ba308074080153d000c58801c719f70002c08006cd002158801e0800259113eb4802a2e19c800100805b4b000528804a0800a97002714803c083d9e7000374829a080276b00d7c8806c0509500028080a10b001440800c0b34480018084618003208014330118548010152a84006c02e164003601bed00042080138132fd6c80e021a39c00f64c318003ae1494340046080010fc842b88036437874001e08000c7018450801e6b39dc00120800265057a50802a17e80c0018436d34000ca3a3f400b6022568001e6a1d7c001c08045550016bc8012021ab00014a9b178001608005ad01f824803c4417a4000e02c1080012,
  0x32156c00c40823201000744801e080006d02e950800e0801b31005c5480040e8c2c00b096c7b400b808005110077f4848e080007122d06080f00801871006c40812c030508002e0800905c39ccc80360e3ca0001a08000df08002770123f500220800be900eaa8801a08099310055dc80460800481006c48801e080d7270004748050080001f0800053128c0d003001f9cc00700800239078b7c81e841fd640048080602f002e54802a1dc368000a116844001e080092f001a8880080804c990009388034086129d000090801204428c002a08007bb001f0880260801de10118b4803608009590045e08088080015b080040f012751002a0800971002d9c803003267c000c082260d00062480260219080154080139f0011d0817a080321d00ae0c82701fb71400a2441d6800140800ad900abd080060dcab4001604798800620800683019a14801608017f500667880c80800137080033d0744f9002a080bf5f0012f4805808007e1003c0c80e6,
  0x41438018008039fb0045b883c699b95c017408001eb0f45bc801e080de41006c3880762ca54c000cd87a1c003c0800337ca2b3480b408061c9017364800808002930080d4802208001e718843080144366e800880801159001518805a0801bf700297c813441ce9400e20840b830000a8805408425f5000150805408000c5017bf8807e08000f15087c4801e2676f00018082223d0006c08002080006b18140c803627d4b0002a0d582c004801dda400580e453401ca08f7efd00003882e860020801d8080063d0687d880140800277121700801e9caa1400a605e038008a084acad0001d48020080d50b002c9c803008002c53300948016047838000c5ca180002a080049300b01c80367afdc0001e081d159000cb4805002bcc4006017f3bc0058081572d002b2c80ec081af69000284805a080d259000868802e08009fd454e24803c180b4c001808000d308000e302e0ed0038,
  0x804a3900162c801a08004a9070300804008005cb9b62808090080179f018720800e02f1ec0058080241911c1b4823c02066c000a0ace780008080759d0011a8804608ee9ff00003c803e0a8a90001065fd900066080027768822480080674740036084a8e10002388012080026555fa14800c0f8d1c000612c1c00010080002b06fde08018091c15b000030806602f97c00780803ae500290482de080013d08002a5028b29019e05b3640072843e7802380800409087078801e2b758c002a0807cd5001a58804e0916cef00003c801226f628005408156050007b080140832155000388801008035e701612880b40802f5700b340806008000e901458080ec0801d990354f8800c4ab510003409cbb8001a0800af1003a0c80724481900004083157d000918800208030df01e17c8004080084148afd4801e0d2240000e24b84c0046b8cc3800380800a49b17d48801c08008cb793b3080bc,
  0x80a24d008cac8156080005385414880660800c2f08475c824c08008db103bb4813e08008ad065358803206308c0048023384000c5cda1c007ea261400010cb2020000e0c968d1000004800628aa6800640800313aa9190808c0800af33733e8800a06f3cc014a08c16fd00009081a0082688d000af0816c0ffa68015008000130e6b68803e0801763009c9480340800dc90483248018292f74001a0806f17005b30801202e5ac007e0801f9d04ad70800476573800080800a312cbb68804006de78000e080017502b29480221f630800080801565350728814a7a30b4004608002390800359033799000e05968401b649ee6000c008214b500062080100800059098580801857abf000062e0a7c0018084f2df00005480bc080051501a5b4800a0804e5f0344888008c226a800460800b2319169480480801ab1006f24823c510e5400ea08007d3005110838808002cf0a80008066,
  0x80438d00e14c80de08784a3000130800a056cc400fe08003972d560083302673e0013e082b17b00040c8244411ef4001417219c001620b8d8001808034d302e968801a0b6d04001820bea400060801c550f3e68801c081c0ab000390801e0800a3d00eea48078080031d0180b4804e1c48c80018080074f5f8848800e100001d5c239c803608048cd00a250803a08001017a7b64806c19857c006e08020b9004eb8817e0801e130bd9848012036bb8005a080068318f95480180ae62400200749e4009c0800b1b0027c4821608018eb161aa0804608009590180e480140806c970075a480461a1720003c08005f30500b8806208009ad0a88bc80160800db714aa988096427b84000e359950007e0e2274035a023180001e0803071040b4c807008044d7036f6c804e922ff80012187284001e0d83d8005a040524000e037f18000402ea10001e,
  0x80cd3f0007dc80100685d400180807e2f000534803c022ecc00360981745000018802a080125f0019a4806e0800823001d4880400768d802cc243ac0025853321001f8040820014e044ea4003252e3e0001608006c5bbacf48024080254f1029e480020829a3d000a488012a31e840028080082901109480500800a7507d4c4803c78f53c00280801e890b771480680aecac0028027ec401024746d80020045e78000408008bf1731608006080025106603c8090080022d00df7480540803a6d00429c801208028db001ba884c81d2f98005408032cb064110806608142270004ec80262ede28001e080067f21a4b48004080143b00daf4805c8bb64c009c0ce644008408144c1000874806c08003f59e9abc800c0800371647e1c806a0800c25986dd880f604074c00500334040004080003d08000fb04cb85000e08082b5001a08804606717c0014080060d019b6480b4,
  0x801b650017f48018088f49d000084800e0b4928000a050d54000c03d9d4008a02b488009c0800527034980803602028c00964b32e800d4083a62b0001c0823e08007b5004bcc80540800655097f1480b408001376dbedc801e081ba4b00049880740a236b7000010803608006830025cc800c0801307001da48004b15de4003edaeb98007009e099b000018803808002830840c880220800bf516a6dc808c080157d00f23c804807ecdc00360471a0001e080013d0313f4807008009250023dc805a08065a501b9908660080036d004b9080060800f2908499c8002080003d09efc0802a088a74004809bf8a100001c803c0817d23000374800608009f5510c98805a18bf14000a08026cb03f570802008003e517f2d0809c6d2fc8002a080146f12a9e4808a080bed9000170806001ce700088a514a0003202a2ec00160803ab7002eb0803e772f64004e080008b203698804608005176e1d148038,
  0x80010f0800337033bb1012c01f738012c08069a301dda0802e0806ee9004bb48036080042501393880d8080c15b00115880181e310800300b677800302a73f800d2080050b0800581005245007808002bd006b1c8078020e2c00680bfab530000048102080159b013220801e4189c4000c080823300821c81c80eba8c0064346aac001e082e61f0000788032080254b0e3594804002865c00961fc8d8001e08000590282fc80560800053997b4080a01c890000cca0d41800080881d800300abfb80016b4e4cc00984a9ce4002277c7180038085aa8b00005880a808007b5005df8802e01ce2400660aaaf0001803d14004dc251608001808104e7000658803405c61000060800cf701836c802c08003d7003cbc800608001cf19078080720cec2c0012080f8470007e8806c0801a51020da0807229c18c005e8ce200003e0611fc0220,
  0x1847dc00628e1f780034100001f0800115076201003008000b5035e20807808670370001508066080006d2a3a8c801408044ab007ae4803c404e94000c04de0c003c08008710c7afc807e487958037e04350401480805ae50005dc80687f7cd400040335dc010a185840007e080012506a144806c08012b5004904816c0800b8900171c80600800c4133b30480241372ec0026044cc00066080109d035464813c372fe4001402b1ec005e0800c7302c95880962525f40072066d98009c0800251080032b0418b1015202855c008a080015b08001b10fc2d9000403d4100036b74944009c19b36c00365eda00001a081816d0000c482220801a931e5258817e0804d2f01964481140821361000f6c81327cfe0000060800b510014dc803e080f80b00062880242336300016080d2c7004c2c804a04d6f0007e021dcc002a0a76e0002a22ed6c001e,
  0x80112d024a4880060800c25001cb480dc0800fd1489dd480b0080023b00832480c40800ad914768480fe0d02e0001c08a370b000048812e080534500b3a480c43b595c00480a95ca500000c803824e60c0010081621100044480a4080019140a824812c0830e69000a248052080013901ffe080b60242b400300a286f100001483600c3b44001e0f6fe800540800239034b508016acc0ec00661c2af8004e085bb5b00012c80ae4cad0000260800ef9056a348016085f0800320800a7b05600c800408248d10003e48036080021d030e10805011d9d002c8152280003248b974001c0800125080026b00e425001e0aada8000896d6d8001e0804a81003d04802a082c603000098801c08360d70004b084500c3f9002100801655004f5080060807a59001134807a05fa50002a21becc001008002bd026e74800e080003d08000e3091e81001208072710029cc80280802e1f06147c805005012c00a0,
  0x3c35c00126b5a6800ea08009773e409480f007517c01023f250000160819697000444800c0a3bb7300000c801a9efbd80004080009508001cd0c2e8100364219d400060803d2d0041e8801879207800060802f7d03789c80140801aab00126480b808002090c4a6480ec089bfcb000034801e08003fd0454a0834e201aac008a0802975000dd080a65446d400180801a03000e64800c030354004e4c71c00078081c361000510805a78b1fc00d80800dcd246204802c0d21940024082db40012237d48003a080a39f0016bc8068112fcc00a8299b8402e210000df1137d0802228515c001234c3680024080c7630065a0803ecbe79c00340c1314018628e57001ac034aa8007c080150b186ea0801454c86800541e6890000402bf08008a0809af700021c80323755500030382a300040080009d280ef08014,
  0x6cc63c005602fa08005488ae1000be083fd030001ec8008b4b1c4000a080061f00f750805001b6b0000c32a248000a1170b400420802543089580800c0809fc1001458804202639400f2080094d00460080fc081b82f001df880a6080637f020bbc80382dd0dc008a84ba280012081ad1100143c805a76c820020208005f3023c7c82d6325230006c6fc018002a08003fb010cd4801208000ef095ca0800608004ff1fd51480d20342f000327eb45c002e3129f0003e13e31c00420814ce7000fd0802a08003772fa8b48016082e62d000150801a7e1f7c001e08007cf005b00806608003550af12c805a210980002a13c5ac01a44e44ec00be0ba6d801a6080188515ad54800660851000160a9872900000c8042040860006040eae0003001cbc0014614e75c01960303780006b1bf340050,
  0x80665b00061880260801bc51026a480900816b9b0008bc801c08013491e97a4804806d2e400145f1d7c001608077710097b08068081744f0003a081ce57414403ae0800b290066988058049728008008009f7002588809a08d41c1000024800c0802e570046a480080aef64000c05e274002e0808b5d00241880360a4e2c003608013f30010b0803c084f8970000a8800c080064906e280802cbef44800280801fe700b6888006084b1ab00003c8018080006d0648248012080beb10002e880060800dd302ec4480380344840046080024b08c2b0801208000a779443c801a0801b25009548803c0800a9f001d2080e20dfe3c00060813c2500177080a408001cd007f28816608a09c020408017b9000d44843e08007d31d5278801808000f1013098803208000970b7f8c806464320c002030e4f400361b9a1000900855c97000130801e4302340024020344005405e2dc000c08082070003ac8004,
  0x8064c10004448054080033532310c800233e4d00004080069dd818a880209adfa80040080e08f0010c880260bdfa4026808006bbb807348218080024104ff3c832a080064918a9b8810e0801445191c6c804c7e33e4003208026d5001e5080ac05f3b8001e083306100006c8002080035f2ef028801840ab58000a08005654f9a64800c024e64003e0cc1c0000a08010f1004a94801222819800487da588002a081dec100096c80080802333070424802432c674003401babc0048ad7e7c00120fd6b0020a080319900363c825eb728e001ce080006d34e1bc800e520658002202da5c007a861f50007608286670000e480502a9f9400181f169c00060930c8002821f7f80048080004f08000fb05af7900020bb9bf3000004801e7472f8008a0800e3b11f7ec818a026220001808002570d251080b408001b728de98803e0b444c000a,
  0x80025f48f51c80120d9c68001406c6800084080202d0034588072076ab4005e67e108003c080016701146080924b9f0400a0080015b06d20c81fa6ef4380246055634011eaa5d4000180fa110003c0800fa11b2b68808a0800233198bc4809891156c00940803173048c248066080008b080010f0be2610030021c0000140205a8002a080019907627c80a008001eb62187c80b0211d0c0036080c27d0037a880ba050ee400460f2da8003808002e70885288004d0fe00001a08512bd00002c802e08005db004dd08252081133b0020f48170024d6400a63e6fa002ea04e3dc0108272a640004080c541000cfc80120917d00068080cce90023c0800a0805da30019748014080078d065b34802208002cf0450c0805606b7a4006a080034700dd40806602d7140020080065508006a3003d2500ae080026b055018800c08058d5000640806c08425990000388046,
  0x803275008954804c9f52140006901d280078028d28005a0801273227bd4802c0920db700003480660800af10027b080e41e8a88002e080155f001a64803c080235300c3e4801e0222d8003208031670057148040178e6c006808004cd00befc80423312200022231fe40008084a1130003ac801214585800400361380050082083f001618810c08005cf0179d0804a2c49ac00246b236c00720402700060b9965002be37600c001008002a50248348050082fc0900016c800c081539b001f0480d60803e63002d30808c0800d2b0b6db8807213f4440010a283640012080b7cb0002108078080006508002570558010024383e08005c02ad000036cbda1c034e0801fbb0041c881bc08000a3204580802e08279a10003fc802a089117b00003080027efd040028080004709c6b480300804cf10011c4801a40e87800641863600018080045d6a36b08012,
  0x801fa50022c48046322f80005a080002f08000c7156e7d002610cd80003608040f900298480520813171000810804a089540500001c834e080064101804080b28d8f040044081053d0002bc802a08ab00001016d5200060080671f0095a0803c080634f000fd881b208d471d00004c82fe32986800260817bcf00013c800a29da0800243ef2e00056256f7c004e080085f061688801e0800b5d04523c802408377b900011c804023c5a4002a08079cd00150080561212a4003a04fb60003e086f74002a0801700082085529b00005481a6088a19d000040803a08343b700033c80240801e3d00f5ac8024080017f061be4800e03e7200070080002f19e240800c0800443004ab8807e2690ac008c4d602c01ae651c780438080015b1410a8805c04885000180998e41000020802e080f0e30052bc800e90c098003c08151cd0011f08064080078b004f98800e060f940018,
  0x8017230039e0800c02a0080030080cde70001a880e80f601800181b5838001ec773f4002c08007450b617c801622a088002c0e5630029e0881ac0012088036500003080247c55b8017408000df0800161026ac1015e286ff4001e1fcfe8004e081df9900032c8136033b4002cc036e78004cdd0130002a2968740012080017f076bd8800c080042d08004a3007c81000c08064f90003d8804a038b0c001e0800dbd0017c88054082af790002b080960801f1b000964802a08000251fb290800408004fd0403c8800c082b12f0006908098026060003a0e2194001201cfc8000605565c00b08b840400840c112f3000004802e080005302d678800e080028302b1d481062ab970010408042dd0006088286080220903f9e48050080103d01d68c806c10931c000c028604009a1b328800380801e13023488800a082296d0000b4801208016b50041d08002,
  0x1ff85c00060800959b9d70080821d09ac011010a6a407f60800283844d108062082011d0005cc800c0855b650000648012080746b001870800a0808b09000eac8048080e471000834806c080f6070001bc800e0800dcd006f0880700805f09005ef8804a08059e300cd4c806608684cd000028803a50478c00180801ddb1b480c8074083b7d900005c803485aafc003c080151700990c8030080c23f002d6c804a0831b470001a8802a272aec004e06b938007e082a3bb00007c801617cbe00018072990009602b4c400560800de52122a8804e0846991000044807008002b300756c8078072f2402d85e6ae4017204c6c800a408008e1002b308106391eb400da08006b900835080fc01b09800d60b7fcc002a07d02800140800089045d30805832a0c000140881c7d0000b88136447abc003e1f7a7000580806571004500800601f224002c08001674f846c801e,
  0x807d0300bea480560c80480010080035901b198802a0b58b400020340c00258081533b0000d084e00857bfb0000d0806c080114543370880783ee79800228b76dc003208040eb00c4a0804c080033b09fdf8800e08003a9009b84804e08007452e71d080241690e8002208004cf1b94a4802a08006110273f08018080068508008e9002e810084080775f000438800c40d6a00012086c67d0001a4805442edb400260360680024a0ed000070aabc2000360800151045e04803c4efedc001808023ef0009e482dc08000710fec0480a22d639003d40805c47009d48802e03290400322c6db8007c2e29f00012080037302bc8c8002288128001c111750001238253c000617562000360223d400b038248c00b8031eb4003c0866e7d00006c8002080413502514880360555bc001808085eb00856c8016dd89200036080010101ee1c8014,
  0x80044501cf6c81ce08001b71f1ff8801c46c1d001c4080122904f628825207c624005a080285b00a3d08028080026510fb00801404f6e8001c3911a0002608079f3014dac801608039eb00739880a2080007108004c107f10500360f9468005008dd4bf0000688004080080f0cc8708114080089f0138788060162618005a05bddc003c01c7f4001808017cb0211bc8098d196740046718950002a080091d1a05ec80141bc8cc005808026b3001dc48012080059f5f3280817cc3f1a803de37facc00f01071f400ba065318009c080540d000640806634d63c003c486cec002a080b50f00026880e4044ea0007e02e92400340802f0909045c8036ae32700068a43240002801eb10001e13c67400246f3c3c003003f03c00600801877000ffc803c07be64001808092ad001794801e0802065002b0880302bc8480012,
  0x80e6f30001448344028d9c0088080299b003b7c800e660520006436f0180014080138b0d777080ba2fce54000608e3f000540828fdb000098801c88b690002a1790dc00780486b40090a4370c001a08001a501020880062ee17c002805b4dc0050179a9400b8440c7c00c60801c8d001d40831e08870fb00003c800e08024f5001958801e2b6b4c000a0806317000498808c7000002d537d0c030080006106cfa080600804cf100aee081f6057684018608000ef552558802666ed5c0066080189b000af0800a080085f0a206c80300806b9f0005f4801e107d60006002d060000808014e33194b0808417832800ba080010d03749c8004191fc4001493bcec00187cec7400060811f630034188028533e9800961652ac006e0801849000bb0804008000c50800335031ad10002081f9db0000dc803008bea400361a12c0025e,
  0x805efd001034803a893dd80002080014b086cfc80180817c57000344800408012c103cedc803c0801741035004804e092b080032080669500d714803c08009a384f5bc804009da73900000c80620807ded006aa88030401578001e01cb4c000c09452c004e33f38800e80999780044022e70001c47d1f800500815e3b00312880f40556b001b60800f4d01b8dc807832ab04004e085740100031880140800779002590805a02845c001e092e6000060e87cc0006037ca8005408011270011608042080c18d00107c8066b9c3300258080380b000ee081b0154840006a080341b001d4c804a0807a150006e880040800101011f708038080344500062080181c853000c40b97d80030ce17f80048025cf8008c0801ad702cc6080c4082a76300007882300800305037028800c08005a700cd6080c4080476f008ec880de080002bbca3cc80620809c010001888022,
  0x804be5008c4c800e05b4a800180802c41008d58800c08006851ef16080360918f4001e08001af6c2378800603a4ec002408034af00094c80d004539c005408001990d1c34803208012cd00482880240828e3b0005b0803408015b501a478803c080069d0048308068076280029e01e0540198080051100d8b4821004e1ec0066080011508001e709fbb9000608021e900f504801a0a6228009a08103e5003bdc811a0800373b11980806e02588c004e065a280028946e78001e076ac4000e0801bbf02c6e080780ea370001e08044510020ec80425bb9b0004208b570b0000bc8004280000308000ad68d5c500480d1ed4006208000a308002770186d1002408010f1004c488024200000543c040808e080163d001c74810e03d698015676aa9c01440802a830d5a14842005c85c00620800acf006470800c02e628009c820780001802da70010815c940002a0800427008c8c8018,
  0x8ffa9d00003c8012080001f08000a7573ed1010e14118c00540cd14c001e19bed000127b9684005a1ae6680036078c540092322f5800760800b510076a480480800e3b0511bc803e1872d0003003abb00090096c1001960801597002e2c811c080033b08005b3004c25038a0ce6a8003a3a6a1c004208000df08000ef15444100300800cbb136260806209c078100001480529c83b8001407e3700012082b5b50002bc800408023ad005664804e5b5ee8001e080198100194480c608000b5021840806608013bb000d14810e07bc4800da02146c000c041f9c00600804c2103e8e480c4083edef0000fc815266692003b2081ebbf0008c480c0080065b7a05bc804e0800115031620801808018b30025508008039da0008a17476c0052080135d047298802a0821d0f00024c80440801f3900ce54801c080187d0130bc80141595cc001e06205000540813c0d0001288142,
  0x81762f000284800a080657d000798804808011473c0e8880300fa8d800ea08130990005948186036cd8004405cf30004e09157c001608a094f000078804a08018d9001454802e0800eb10070088252916d9400e070096401360800397075c18812c2905b0016a09267b700001480460801253003ed08018bbb540003c072be800260e4ff4000c23a59c001e080ba5500018880880806863000618803e08048ef00140c802e3a56c0002a0800655050c1c8020080105100370c806a0806745005bc880560802329000a94811e0800329155e5081ac03782800de0800c0700213480ae0800cf7001d8080220a6257f00000c804208000c5012978820c0807d33002f6081c838eab00010726870001808017271ca040806c0805855001cf880a80804fff004128809e080279b001f1c80723eec580028080128f045ac880a808014bd1468388002080228702dd04801e0800655052358803ab82edc0078,
  0x8000e5080025912fc5100ac0800679052a2881100800fd1011f488006080132700260c80160806c770072008030081930f000960801e080279d0200948018200b44000e0559b800240800ed1517cd08042080c3b5001aa4814a0801bd9003c2880840809a7f007c7082820807883000314855826fd74001224be1800946ec1900006080325901cf748024080092b04824c800c09680400b028790c00180802ff5000a9c803a0c7ec0000808020e3002410802208000b3aa046c8020080116f09efb4801c0803445003d8c8008080128f1eca1c802201c860007e0852b1300003c80fc0fba9c004299574800481afdd8000e06329c00cc12b2e4039c0804ab10119b480660587e00010080011b017ac080141929b8003a8cdef400323b7ec00052069b04008c15854c014408097b7000a2480d80800e7d004024811a080020b1d2e8880101c330800488e5fa80026,
  0x800ac1001ab4816e08004a30082f0803646f80404b67a58c8001e0823fbf0002bc802a0804a810013e8802a08005575d998c805a0c68600018080006b032ef0801e08582110001c4802208483c100009080300819b3d0000f0801e027b64007a0800c41001420803497d1a800500abf2ef000008801c01aca0003241a16c00100807d4500051c8018080014b08004c1033ef5000c0fd68c0018080b23f004f2c8042027d20002408007b5028488802c080722f01c0408054080a8550007b881d2080160f003e6481be6084e800701c02d8054e080014b00d5d48064080133702bf5c806edcaf7800040adc700030097b9000120800cfb035a0c807a082a63d000298801c5ec4a0000e16712c003c080003504b454801002b8cc00200857cd100005c801c08001910283d4805008121b1003df4801c0a5be4b00000c800208001af0782a880280800a75024018800846a5d8004608d66cf000024803e,
  0x10aa64005a08061550023d8800c08021e5001240801c3d2f1800060803f3701a6c4802c0e6abc001c020db400a802ee9c00603ff6cc00085b856c00061f7540002e416fc4006e0a3975f000008804c08008231a4c3080720800185449c7c800668e200000278cfa4003c02684c004c084a74021e032f500346061e9c02d2080058f002f8080160800b6f2e01c4801408048790021f480460800a391b61e080a80801d3503b1f08002061d4400520801ea1000828801a080b3030076fc809a08023ef0006c0800603f084007208003f500a6508068526880001808000a30404b080126884a4003408008f90018fc804e080036d1d7e28801808001af008f58801203e67c000c0803eef00060c80320800a9f29f5a880308aef48008e09c69c005672a3d00292c39a440024081b7db0000e480420814e0d0003c0800c0800b11143988803e,
  0x800dab2c0520800c080014b08001af04b9d900020801cf90093c4801236ea20001e08050ed006284802a08685130000b08012080a0ab000e24800a081244f003228803e066a3400060a2d7710000108016a25db4004408045a3000c0480dc0865de30002348050080b50d00bfb480b8080007108002a10377c500f622cc680614043b40005a0801b6505efb4804008019b502bf2c8042080051b031c98800608071f500927c804e08005a705886080180572d0004408001cf0b4ed8806460ac200090149940003c0825a0f0001f8805408000610298208006080030100b2bc800e081ac290005a8800c08031a9002120800a08001c107c95c80266c6500001e080a52b00280c803c0861e9d0000a4800a11dc780038080f69700056881180801c4b090138809208004550089bc82b008006ad10362c807a080082912232084a88ca030001a96892c0004096478f00000c80bc080010d080016712398d00040805e73002424800e38c678000a0803a67014bec802c,
  0xcbe71c001403e48c007c0b556c0008080de590065a480520806b11021060807a080268f0127ac83d80802a1d001ce4801e08003df00ecc0802e0809d55003b0480325c6600004210ffcc00580814cfb001704802c400c6c00103a892400060801a230009a88014022a20007808015170015d080be8ec38c000e44b11801600800ef90ac8788002054e9c004c7f94ac005a67684800ba09413a300000c8050cf0a54005808010c13a752c808a080eb3f0004b081d429053800507045e8002e3bd6e4002c75967c000608016690010288078026708013c08007db348b40817a08001b1b483dc82d0176f6400026ff158009008000e908001b10256890054b63c2000060804d81000614805401af9c005a08043ed0145e880340e5dd0000e08030010242a4808a42caa000300800139015b8080820801ecb03ddc480440802c930255c4800a,
  0x8000df056ea0800408045610025c880180800e75001008800e84d8c400160415200008375250002e844104001a080018501760080be06fce4019e511758015e0800d8d022ab4848a080b6b3000168805c08003fb0049408010063ea00002024a04004e085400000a0804c5700b19c80a408018430055ac803a080025708004c7013bf10002118ef4001c3727740008358b340048080b131007864813e0800c9511d1488036177cdc003a18634800484ba008000c08052c30054f0800e666b84001e080029501dc3880a6080b5ab0018fc800603fa200084136ea800260801e250059ec803c06eb7c0478ccb07c0114084d1400aa0815f3d000de88144080017b047a2080881635f0005008022091264708016080ad810001bc8032080055104c66080060816c49000374803c08001c900a52c8072081b20500074880c40803a79001170800c4caec80012,
  0x801cc90187ac80060800e5d23a050800c197f7800a80801279380f68803008c5d8005a02a04c00904bada403a80803551000764805404463c0078082a2770000748010080010d069ccc8020080006108001018df8ed0064180000b55053c81ca0a47bd9000010818c2482d801d40806b270073d080160800c9d29055c802634455800160eb8540012080014b00e6588006081f8670001bc8006080051720e290801a093f175000014800a080132d0075a8805a5bb7ec003c08157670000b4800803295c0082a5b20800f00800b152bbe8881ec03c870007a13cebc003a080009d08000d3d535b90026527b4c002e11bc80006e080820900021480420800ce503962080840804735009e18841a0806fb50077d480c0080dc990023a48022bc38e0003677195400200879aa700010c8004082e7710005c48054080027708004430079d5001e754a58001a0802615021e8c803483502c00a21f4c280044,
  0x834c070003c0808a0828dab0000fc805608008cb00290080a8080227f0103f0825e08064db00216482b8082f545000ac480e2080009d0800371042cc10050056ae000ee08d657d000054801a09a2c9900001080540a8133f0000088016776f640068086ed67000034804e0800db71fa57080d0080023303f39080ae0806253009bc4801e08000bf015fd8803008001cf3133f880060800ae500258c801e0807dad00219080600800b5701f0b0800809b97c70000208078080214f015e90805222d87400bc7c691c004808000ad08000fb0ad99d005e08000df03f0a8801402e4200016080460900434481c2034530040a160744000402a1ec00149aef4400f487d43401b008009713dc014801808009f70dba44802c080a09900027480060800a6700533080be08075bb00050480e01a4f74000c1a0f5c00760800ddb007e308008378e80001e080056501787c801c01a604000e08010af10def080281138e000960804dfb02b794805c,
  0xba88680056080115f1e8e6c85aa080cd930001688104081c549000d70812008046450004d0802808000c102dc00800c0803fad0045d8800802648800422ada6c000a943140000602529c006c080393d00c0b4804808001a53e5314802c080990d001b5c80960881289000128801c0806b87000390807414bb28001801c0280052085599d00006c80500ef4c4000a08007370034e080b008187af00014080180801b3102ef70805e053d3c001e087d82100004880780800d6902bab8824e0800b570ce96c81d8028884040808007eb9989f480087601ec003a0816169000198800e2218dc0012080481d001c488018084f880064bf0a3000260805f4002a039730000a64173c007855941c004e043b9000480800a8b0024c08006049a34003e666668005a79072400340860f4007e08006fb3472e08068080cfc500047080420808c890015048046,
  0x32a298004c08002814c7ac080ae66243c009c1e756c00440f2aa4015408005bf15dadc800c0801459001a04801419882c0018101534002e080013d00ef1080c0080d259000150801208005515859e48018080051b031e5480440edfc400120800949bbd050801208089b90003c482040412640060cb8f54021008019a3002cfc82a0080001d08001b113566500782c7cd400160818b3f0000a8805a080161915fa74802a050c4000e408012d100c0d8800607d994015e080ae9d00649080160800577003174805406b064000813426c000608005ad0e294080160804021000384800e154738002416bc50004008001910465308036051a74005a080f82d0045f080181356600024082e3cd000b28803e081b1cd0001cc8034055a1c001e2d53b80062775aec002a0800295015920801c54d4b8000e022abc00a65e1640000c0800d3f01b8588048,
  0xe98bc0024080417701b1bc8042455cb8005a34fecc006e89aff800480801871069f0880a824e938007208004cf13e9dc803ac4bae0004e05ca6c0012080014b01db208042afae8c00062334300066585ccc00ec2c14e400c4080135705e47c8036080008b07fbd88018109ae80102027894006e0801271001978803c1031f000cc08000970718488208080295d02ab5881e608a5dff00003c8188080021d03d13c80d0080042705fc94809e08001c14688f08006081410d000fd4804208001018f2780805208002510aa5bc8096080637f00f210807e0806409000624800e0800335130e28802e081d6f900078c8038080db31000674801e08015cd005750801208b3b4002e082e3370001b0800608186b300117c80aa2c6dd000a674769c02f65c17e8029e080828500314480d408003e525de9c80f40c54fc00301acdfc001a024c38002a0801369001acc8036,
  0x81ee9300022881468c6d4c008208000e309c1f8805c037c10001e0ae79c00703f39e4004a08022e501fc4080d808202370000b0807206eaac0018081dac01180800655037fa4803008000c515327c802c0f1f3c004c05c3640008080049d18aea480c4080033b041a8480fe0f7a7800d610b81c00ba080043f015c7880fc9b93d001b808064ab004e2080345156b8004808003df0158e8802622f21c008e142200015c05a85800483d14d800da08053e900cebc80d836f6f40018080586f00335c80a81a5d9c005435187400d0ab885c0020094cf4500001c804630564000120800b3f0044dc807e08006ad0037e080142e94780072080035b0083d480d80804511048a9c807866d324008e08000fb08001bb0b3719004404a170011a06bd640138080080f00259c82f408018351cb5bc800a08006d900459080180800d03376c808006,
  0x80016f00e2f8808c05c8d000843941a8009405ee0000980800a2131e9d084140802029000c388024080067f1bbde08138386b9000240800f4d065168800a09a4f7100000c80680df88c031819cb4400460800287005e088018080045d094cf8802c12b1800046b7e4e40014080006103b01480100839e5700060c801e0800eb7261690801e70c9bc000c080094d18aac48048080130d006834809615ff600032080020b009884801c128f7c00361b6ca8000684510c00661f7580000208071cb00d744801cbb2edc000c080028d006d44803c080b6e100417c811601f1c8008e085f5070000e480427ee7a800a8a8c2e800021993e4004808c199d00005c80302fa5bc0022086128b0000608042080160f000d5c81b008931eb000024805c0802cb70007b4800a080066500b3d0801a080004f0c063480120a58f31000008809a03b52c01d60800a670617688160,
  0x8000b55e69a4801e08196d30003d880620bce719000004826208ed7005f608006d906ec3c80065d3548002834747800080804d2f0057288012082d69700094c80183f24040088082044900030c8018080063d0053648024080058f0bde348032a71cc8001e080062f002c9c807009b209f00000c80062a60f0000c08011390048a880680801b4f0c0ba8805e12191400360d20c000084687f0009a8a2b740096080821f004ad08050b2391000ba1578a400ea080ee190033e881540de240011cb34b0800fa081ac330001ec82a00801ef70725c480501ab7ec000c26d244003c08008bf0d8d0c8082035d600026bb9b1c000404982400620801b250055b8803009083610000288054080d16b0002008042139ebc001c2c8884002006acac00165636b800a8080009707c03880360b418c008c081c4a1000ee480460800ed12ff3588018,
  0x801d090a1cec802a08001cd02b598800c04d110002a1edfdc001214eb3800061905a4008408003710b7dcc800c0811e990006bc801e080016f6386f080120773e4000491760400061b3438006804e32800a80800a1300a498803a08001a30d1d6c80cc0872905000054855a037808005a87bf8c00240805c4b00283c801e08000df0143c0801c022bd8003c08030bf012e10801a080016f038f5c805e51dc20002013696000d202204c001cb66454001e04cea8002c3373f0010e08722150000348016137d1800860399940046042ab0000c08032990806888012081bc91001c8c80200aa5dc008a12e980000c4a1d48002830c438000e0816cc70029248022059238001e2a88140074085475100019480040800d2b130314801e08004450053d080180362a0001e08024fb01694480380800a8b1dbdec8010,
  0xbe80c000c080157d20eddc806e23c770001608007275fec5c800808210a10006748010071d0c002a080078b1e2ee080860bd3c4004c8cae4c002a08755390001c8806e09b637d00001c81e67cb4400286502b5401588d1784012408018fd09f36c8014080faed00058c80840839a6f000094806a5106d8001e0800f0b0022bc800c08041330008ac800e080188502ca9880a80b73f800960369dc00460800a7b0c2340800c6513a80042080243d0628a480120ee08000780802cff01e2108002bfe99c003c0804fa9021c64802a08c484d00004080100800821002fa0803609353b300000c80980801a23001ce4809c08025f700292c8064080314b0066e480e408012c10019748074a3e96401540a2174054610a82000a80d2390009608006471617cc80440808acd000bcc801c0c6f3c002c05ee1c0012080a5d3002008805406fdc0006a080098f9c4c448008,
  0x91e6cf0000308300052cb002160801ab1002ab480b00807d630035fc8012c00be0003c0836043000238802e01c0140012083208000c080afcf002d908038080015d80aca08058a2183000560800a3919cc54805408002872b8244802808027e3000b3480381802140036356f5000728dfefc000c08009490644a480220800a75032010802a0a2a44006e080079d00b18080160804bb300071480f6805cf8005a674ab401a60800301032ed8844a080d7570079dc80a00805d470003b4809208002f9017650808808064db002760800c08001e7015cd8801a08023a700b854801607b31800540800c5f001440801e7bf51c0032921f2000880800dbd02247080d20805c8700029480a208018f5011b688032081df7500115480460c1fc80024095f7000660814a350000b48002024f20001c5ec7e8000e04c6840028080628d000c9c809c0800bf507dd8480e008188ef0000d48100,
  0x227db400d80802acd0201fc80322c614000040800829006bb880740480d000480815247001940806c080a8c1002828825c080139d002370821607076401620ff54000382324b0000c0809d550002f88030067cd8008e5e93a4004e08002090863a080140ab1db30000088036080247d010d44805a030da8001c08112550001e0802c080047f97cd788024080123100b68080360952dc00120804c15001030814808008690df020829c08005174a859880d6b5356c012c0805f270003cc800208005d1002e608096021c7c0012080005941fef080522f693400aa080061fa316688028069a68000609a344001415df24001e0801b2f01a33880303d5d480024068050002e0807a1b000654801208001e7086f7080680aa4a0000c01f268004c49d8b0000e34a8f4003c0800125011d04803c0b2b5c004208001eb013ba081a40813d9b0015688124,
  0x8000e90100c882cac5fb44001a87d3a001180800025080005935ac9100fe080363700043c81f608009070679088048a129380002080a53500e404806a08000e358e8a0803c0804b850004388012108864004a08020ef003e50802a062be4003a08046cf013ff880140310c0002a0800b892dccd48024080804100026c8022080004f080018d10122100800fe1200070080040f4f848080da080ff7100055c800c7682ec00300bae901000004809c088fb5700002c8004b06cdc004e0800ce31fdad880260800e87002b6c8132080c1ff000ad8839615367c028c12ba3c003002070c004e0800107526db8802c080b309006230803a080002b08e1c4802a275838002c0800ae701f690801608002a5dc94ac803c0802173000744800e093ef95000010801e0802f0500c884808a08000e3877000811e2aff0c00240838ce900048c801a0210980018024c68001008000530c7f3880b408004eb00951080de08039cd000f2480c0,
  0x8020c309a90c803a027e58000212131c00301ac86c00047b6714001e142110001e33102c006cb726f400720807d3300100880b007d4880084081047b004ed08208080001d08008cb0a65c101b80698f002e60d035c00860800281010aa88010080563900e4a8800e5da9fc00340802bf303627c806e080009d0722188012131fbc00843ee87400288b39a40026080067f940370804c021dc80042a214940062234a30002a7e1274003608da6cb000070806c080597b0052d8801c0801cb7011580803c0805551006c48802a08016a9040f2c80060a4f28003808098410006f880400802a5f008538805a080b7d10004d480180808747001d04807a0801145003e608006021f5c001c081d65d0010ec809c081e02900018c806008008150731f480360885480090080244d005cb8805a099834014603d8e8009602d1e400280800bcf0647c4805a,
  0x8001d32249d8804c258ab0002415b8c8001e4edbe4001208000d3172f08803211d494004c0e9f64003073d40c00d408005fbacd20c807208006550054e08042080326f0077d4803002afac015a026898001e0866c4d00005480c00803e33000a8c815e084dffb000190820208002f500984c81c80800161080035f00da350044763f8400e201afd0009206b24c001608153c50017a080140a4398004203590c00be0803f7901636880326595ac00483f0cdc0052133fe0004e08175d50000b4800c080a651000eac80061f5f60001e081603d00011481764633d80006080f1070001c480244e39940064080066534905c80ce080061f053d408216080ff2f000e5480b804ddfc00a20709e002f60800a67001cdc80040802f7500258c802018e57c003c080164f00325c813002aa7400ae847fc800d40a4090002830d380001a,
  0x802a1d0ad94080200677000156874724020a170b4000900805b970141a0800cccaee80034080952d00e8e0800c08019150103f88072657b340084083cf070005dc800ecdc7800040083bf1d000600800c080013708005c90126d9001e023ba4007808004252adbcc80440c258400a00801675010bfc80c001fc5c000c0800e1708006480b00805db900039480d80adf54004c0865ec00080801d7101c8ac80cc080018d0800313020b9d024c8cb9dc00cc10da7c004c0800821008a0c800c080019911d084802608183f50006e080de63899c00a208001257788e080102394c0002a0800b9300d794801e08005fb0abed08066089c52f0000cc807e08002390273a881680800053655e78824c08114dd002400803c0dd178002408013690f9b408068080011508001f303c071002808012b500a3e08002080539500efec80900863823000194804208002c5005fc88318778298003001de48001608005f3230a9c801a,
  0x8056b10132848288086269f00003c80a41a18a4003608003b3005590801608006ad00a014801473c24c001202223800604f0738002ed17dec003c080002b0800551070b850050080071301de0c803a0806f8f000570807208020b1001fec800808002f904ad1c80c00556fc00a808f205100001481c608001c90e84a08042080017f1ce4a4804a08b57ab0000b880580802e2502d378805a0800137080021d00c445028a080065b065cb0810c08646af00007881f80801ec1052db880301d12b800124e63e4001877dc6c0068b11054001e02b8e80046080161b000dbc8006023430006819f9a00028080013717e410802008020110c265080660c98af1000004805a08015bb010f1080240c8588001e13d11c001e082157d0005b0809c01b3e800e2082692f0000b480840802975006774807a08107cb00015880b22a987c0200069ddc005408bd0490000ac814a08093430011c880400800a939812e8809c,
  0x47c114002e08015830313c8805a6a1f7c00ea080e09f0009008020080082700c440805428b028000402709000140f2ed8002a080526d00baa4802a08001c908bcc0800c081b917001208800a0805eb700c2ac803c080011506db6c800e08050ed000580801808127fd000130804e080351d00d91c81fe080f0010048088360080356f00986882b008ba31d000048800c0800779193c8080322a0c8c003a117a0800562981e4000a8527c8001808032b3015858805c081c0c90007008022051c24002a156fa80044247420001808000c103d010809c08001c10299688004080ed1f001a1080440e7fb80064080003d08000fb49b7e10018080026b2f949080b40800e3b013a58804408132f7001d00800c03a74800040802e79068d6080147a975800700824b81000078804e0465cc003e1ca5c000343d47d80042080029301349481fe080788b00031880ec073600006c080968f003c3881ea,
  0x801bbf028870803404fea800b40805b2b0021608222055344001a08034c9000458801801e008002a0801237052094807c080cc400902e1e44056a08000971605d8801405d6d0003c0836881000548800608000e50f17d480040800a99002a24800e3602980024080003b0651e080103ddc40004e0216fc0032080020904a54080548a4ef800060855b0500002c803c08003b96be37c80060800dfd0010288018054c88002808002d706c528805a0857bd1000084808608012b504ee68803408001990284a0807408002230a769880184023c80012088152d00016c803a01bf30002a17a99c000204dcc80024134b1000283a494000260a59bc00220801bf7002730802008077c50079d08024086320b0000288054439d00007808002b3abb1b0800604f5c4005a092590001c27a2780054be3d10009804504000a016f200000e,
  0x14aa1001f265c17400760800029080074f077ac1009008013af06f4e08174082d32300013880080824551000b78805a080059f1b6164802a08013d9010fa0836c080f9710002f880220812bd5001854802402c13c0008054854000609954e5000020803636790c0010080025112dadc80142a1a540004080016106e4fc801418b7640082080e4e9006288802408cad090000308014b0d2c8003a02d6840164afb764019e080154309f5f0817208006790027cc81a0080263500923c800a08040db0150488024080ce51003e10804e0800d3d006a74800c08002e307221c80060808e8d0002d080182ea6a0001e080003b045564800e0a40c8014e0cc84c00380808e1500023c81aa080465d0132c8810204b32c001008017a500216c8002100001178dc0080043eab880006082464d0003848018132a5c00242d71ac000e4e7e2800640801fa5091ad0803c08593a7000318801808020ff001668805c,
  0x5b45400100805803006aec8024081216d004a04804a0803ff1000c388040080004708002a10701b90096080025f02efbc80b608001cd026aa0805e08022e504902c80740800ddb02585c80460843fbb000150801a0804be9001d2480be0800dff40218080a20823b0f000594803e080191b0010c0804206d6dc003a08006b99130c8807208007cd00330c81b608002ab61f0f884da1ec4ec0008856e5c002a0565a000b4054b3800661c83a4002808098290008dc8036080017b080044301b1b1006008329e10005d080080895a190000208006080082722f4a480641c8a14000e1d4c70003c7e2eb8001608001cf2ba004802c08002bd206e9c800c262d0c00302acecc00240805a11001f1c80065827a800a80827487000088801008b7b8f000018802c080078b03c8e0802e081b9e3000114810a08008e9015ef0803a085e2230000e4800608016cf0009f0800602916c003c080051500a8fc80c608226b10004e080cc0814731000b58817c,
  0x802d4d001c98800e080150b0016b4802278baa80038089f780006104ec4002a263ed8000a081a26f000594811a0b84d00036080018d074814800c14a564004a3d2a28002808128ff00463880140801d41000bc08082080004f05154c80920801c4f06ca48813608b9d400a40800b7b4b0c7c81364433e8014a33be8c03a208c0d3f0000608044080103d002108809c0a04e0001e30187c004808000c10256fc80ac01c38c0012080472301312880120775d400322f2850002a03b89400362c81b0005808004454481a0802608061550127b4801608011ab2685a8807a080060d03b8c4804c043b0c004e22698000360527ac001a0800bf515f3a0816e08028ed00103482520803857021760805e08003e50075cc801e0800f530029888002080118304d32480d012864c010a08278e10001d08034155b0801100e8bb8001c0d1d30003e,
  0xd16c4009e0804c01001b80813e0e65c4001608000a3017fe8802008004270116a880480880431000068800408002ef006c00805a082327f00033c81281f11c40096080109303d39080060debd401ba080624100777081100802395019010826808005bf6a5ea0800c0800b150017b8806c080003508000fb1e7ad1003c080015103e7d880180590b8005a08000b57f5f54818caf66bc006c177984004a08007130bc870803c0800a21d6dea8808a2199a40052080d20d000a20807408020ab15d388807208088030009d4809c283ab4000a5e7238002a0808ed300fe4c800cca185c002a0800e950015d8802c08002f905b930807e0801a890a736c833a08000253d02c08014088dc8b00002880220aa0c4005401c254001e0fac50005a6e301c023008083d5000b7480f60800a67043750805e0809215010014826c080c76700052480343ef36400120801e3d028ef080603d7a90001a080047f004754800a,
  0x800f4f4ac7d8802a17eecc008003b6a4037e08003df036848801c2a3690006808015f7300b80804c17671800120807be90037ec80180802225002394801e04c8a8007808be75f00001881dc08c71000d8080973700020080be09d662f00000c8074081073f003f3480043eb86c01703b6e6c001c080005905be3c806c08002f95e6a7c800e1abe08000c053410003a3f894c000c0805bc9028b0c800601b378004a041c84004601b1c800740800d8d001db08046080008908ad2c80780800259d071cc81ce03ea780062080159126cec4804e08024df000a5880600277a80018a38cf800280df6f80366093ec4010e1a50b00056026b340024080087179d704800a0cedd8003e08006231e16c4806a080010d093a38800202b0fc001c080016700ebbc811008004d5535f84800a08013d9009a38800208079cf0002cc806008126ad00032c80f4,
  0xdc9e8400501b60ac005e18a00800080800191080038b04aa99002a08052db0041bc8010029694000808173e30003c4811406e164011805ba34001a08002419c85d8816808002570082288372361964005a08001eb035e90802e0a4da2f00000c805601c5f8006002fd2800180802bcd0006e8800a3309fc007808001df0a443c804e020118004e08001333a60ec802002392c003a06dc680044082e2000c408053b90007c8801a083e04b00008c810608001370520c8809604892402f00802ddf025f3c80940800a6f00177c812e08153af0004588006080076142692c80588439b40042096a4d300001880300805cdd00c9d88008080031300d13880ac0801e4d014580801a27c49400240a4e6402043b34f4006c029254002a080c3a70066d08004081f5b50004c8800e08029f300811480340802a2501c67480ea080612d002f708012082220b000444800c35bb0c00ae,
  0x8f372b00005c80406d7664004e0816bb9000438800e0800ceb01c094803607f6d000400ae03001dc037be8024a082888f0001bc809c103d940020087f34000c080634f00499c801c08002dd080c4c8048b3bdc40018080c5fb00309c80900801381024e94810ea9392000f8080094316cc9080280824065000d20802c0af71800a808017c9143c488196123d44000e0800101304550800c080100f052dd8807cda9d600066080007f08002a501c3a500c81776040070080026b53dbf4801a21a8b0007008004454b1ef0800c7d8218009e03ab740040081a02300024c805a0825b37000198802626dfdc000c02f41c00049fa14c002a0803d8500232881686cc7f8024c02a2a000ec0800871004dc88094105c60000c0800b3f0e380880140800985003a60800408016bd00ee38804808087a100a48880f008003050a93f8804420522000b8084aee1000030813e,
  0x80d3fd007570807e107a2c002e0801ea1109758804e133d94004808021350c9b94807808aebb300003c803010b09c00025392d8000c8977c0001c03568800c21b07ac00100800c1101485c80840801a93030dd480780801aad18f47481880615a4004001cc74002a08412c3000078802a02e6ec002008116a5000ae480220828e050003308074080364f00a478805e5dc78c0086080020951ca0080be080446503126c821206f1a00064081507900286882b80802a0100af38806e0802a830949c480600fec74001808018fd004e1c800c0800151151f6c802289c400005418019800483f62b8002098bac8001e0367dc0046080015d080020b0438c10080080a4cb001f4082580816f610001908130080024b0d9a10808c080a75900d3888018628358003408000a707f80080320def440012027698001608f876700003c80140805a9d013a24805e080008b381618804a,
  0x5521d00018080152b1843a0805402f2780240059a6800ac0813a6b0001e0805008003c72fb84080187de610001c08103e100019880020d2b4401720800dc7002a90801a2ec7140064080a85f00056480122752b000e60804a7d00043483ae0800f5b209f188028080060d01eca880b401d970008623824c000a03fb7000300800119014a90818e0875c3700010480fa0cc060006e2cfa7400a002f094000c0800fe9002ed4803807496c00241c6c2400060577d8003a08006c59529a4804a1416a0001c02f23800120800a97002afc8006080016100d6c8811c08012bf0266c08004082b9090000a8808c2d43a00052022f44013a089a67f000068818a08265d500015c802608003f547763880ac9654900050083b4650001d08294029168012c0800a7b6fe83080480597a000224eeb8c00180829a370000fc806e08007db6cca708150,
  0x800133080018d047ce9010408008330072b0819805f44000103f5fa000f0080229101cec08080080019100a6c080a00801c2b0010808006a8c1bc001a190940005408092d7002bd8800c0287800058085d3dd00003080323c261400a2020b48004e0802eb1003af480960800f0d014c20804602559c000221b6f000220805bb10007a4801e0710d003980800161080017b021ee1001c080059300898880240800c5ba15ce081920810999000294810e08010790169e0800e0209740040299784000202c740006c0802d4901a378806607966c00400804d330132248036080011b01d910805c080ef950001b882380800167a4cef8800c080006d17caf0808c08003970126888066680f5c006c08025010c6944805897b9b4007e080025101db6880260803581001024807e3c20c000040beb48001a08008f500223c800a51bd9000200801273000f5080301d55d0000c1f4cf80054,
  0x3cffc005408000e508d9e48048080010138438480449ebd2c00047776b4000c02b794004277233800020613e400340b3a540030030c0c00381665bc0046082e78300009080a2080152b2806a4804808000c56c93cc827c080011b2f756481a40800bdd008bbc801a9f72b800242a79c000760407640038080079f045694816c099144000e081c1d10000d080c6595bdc01207e143c01c61ca5080026080019908a7dc803a9839e8001408456490003d08040a55f70001a085448b000344803c081374700013c800a080259d0055b080cc0f1cf800260806b8901fcac803c08070ed012c64802a0802543003740801e0802a5500917c802e1cd5c8001e08005ad0120cc803608031d5042c0081880a1ae890000108202277cec002a080d415001518804808081bb00cac8817a0802d610670d480660953b800564ea45c000c0800a1f69c0448046,
  0x801a89001824802a080161900321084a602b57c02ee080008b08000e9087ea9004e080692900689c803c08017d500814c809a0807993003600808c08020a1043f18804008e74b10000188018080031d0ff678803c080163900f0c08024080a543001a288014080052f054ad0801613707c003608007130073f8800e080f6df0019c4804c080a88f000174800e19fc2800164004ac00bc0868a7100010c80042e503c004405bf04001e085aa250000288022081ad400680800fd1018f2c8048080926b00213480e405ae3c0516080005308003371a1b210016080067f095acc804e08010390018d8802a080c31100651c803008006f71708a4800c08011c300a49480322add38003a0559740002021550005208000e9080018d01e2350038080023b080060d006d9d001208005770888e8806a024a8c00120246c0003008012df006ea0800c8c12b800a208019790547148074045d6c020a1ac7e800968e9c7c002e2763000042,
  0x3303c000240812b3f000a088024080008901f3b081f2098194b00000c81820800ed10d575880d808002e309ada88244179670007808eda00032076fac001c08249f10006e4800e083074f00050880660c83fe5000004802808017770392f4807e01a130003208011c5327bd480227da5e8003c2158b000260c3bd850000048070875c64008a08010250a9e30804808001eb2630a0804a26e5c4004227a6b8003c0285d000600343f0003408000a703ca98815e0f031c031e17e21003ae08704410000f4803a0e3ee0006602016c00483bbfa4001a080017f00a0f08004080250709cf78809e05c95c00240800dcd346f3c809a173010004ed5b7cc00200b5d14002e87a96800020667c40004114c2400260800f25170d8080240d1b18001eb0454400ca03acc800540820bcd000840804211b1c4003c,
  0x801d3901c7b880140801f51017ef0809c039148002a080403f01e9ac824a01b69000ba08003fb0d5414824804b904003609122000161f6bcc006c080006508000b30ad065003e45bf6000060204040064841d7c02e42d404c0012056c6000280800ac1697f508114080f5c9000198805437878000ae0e6184001a0802cad00635080220800049139ddc806008028610260dc80fc92f2d4001808022ed0c5f648014ad534c0004080b855000264801e09f4c2900001880205d3bf8003c02ab20004608029c30029f4807a243aa002b0080230b0074408008080240b00c4108036080511700235c80660804177046508809608002a10a755480be0802e3f01be7080f862d2e00232083801b0000e48044221c9c000a08000671d69a080320800fa70030a4801c08bbd0900003c800206afc0004e080006b046fdc80180801fa5000764801e0831ee90007d8802e0800281013ac4804e,
  0x802531003d6083d20818e7d0002e480ee0359a0001ea1400c0020081aa410001cc80340e1d2c00322575180046080132d004e2483de060210005608002d7325bd4804c86787c000e080ad000061f67e400124ed7000078b04b30005a022c1c0030021674000405dfb400600857f050001a4803008016690170948042097cb0000e0800c61023fec802e080064908006f1003eb900320eb8bc0012082bebf00065080340805d470055f8803608037a900dc44814602dd30002e3c378c000e2aa0e800dc0441c0006018000075eb00080ea18cc6c004a0800d3d0258e880664a4674009608000c10536608154080146f00f52882a002c59801923bdc6c00260a6678002408001fd54400080340ba01800503bf1c8000a08197270016bc80a40ab2e4001c0808fb90009b48026594ae800300814bb10006388010,
  0x801145002af4801004b03c002608019c7006e60801809b52390000108028080038f00a26080300279c0003c1331e80008ce4d780010d25868001808019ab18fca8803c095565f0000308072087d140006990180000e08021a1000a7c801642feb80164361e1000ae08013c30103f4805e1c3638001e2b206c002aa39d2800541f82a000a40801b410048c8800a08134ef0002dc80320831c610000e08154080035900d608801e080128f01308c807a0800f6b1482c880a210da8c0472080001d08006fd10a9a100120801f4b15503480140801e3d0ee9ac8022250e3000260801e4900dffc802a08006ad0024708028080055177b0e080140800a7f015bc8802a7aeda4002425c36c003a08009eb2035f8807e0801e890026f480244eb6dc000805f06c0004080006b03c93c802408b53c005c08080a5000514809608008db003520800a02736c007808006df4559ac803e,
  0x8000b502a63c80c208011ab381ca081b64951240136080440b04d058801e732954005a080006d080017b033c4900360245340152080062b0a136880a2d69d9c003c20ab6c00120822531001228805ad265240016080aee9001458800e23c924005402ac5c000608044ad0137c8807c25b000004e0800d2d05dda4800c08032c90698c480243529d4000208009a9012700802208be54001e080008b022c80808a08017c9217bfc806005855400f20801763000c0880c00280180168d9815804c21b2e0c001c08006d3014cdc8066080166f0885908008021920000a080032902298c800e01fb10002e0808d710001d48036083bd1f0000488024080011507afa0802a082b37b0003fc80a2ce4018000c0227d00050080ca25008b708028080201b02b8008008d1c0300028080c803000ba0802408016f90fdf68804208071210013d4801a08000a33e8fa081fe08000b502b96c80cc,
  0x823bcd0004ec80021526e00010092d000018100000dca533080620800c1101a48c80660801e6d00584080340800463022008809c0825a630010e080500800c5b00190080525f77a4014c080357d07375481ae0820c93000198838408045f5000ba080500857205000040804208007090854e4800c93ffec0058080028763a614800e0805dc7000ab880c40802e0700e5b0802a2ba3ac0026c8d6b0017a080674501e9bc8064b9f1840068080148d009bfc800a08021dd018db08060080127d05c190801a6b6b04001c1059cc005a0800a3db5fb90803808bf88100004080540800f0d16ec388048357908004e235c24002e455fd0008c9aa1880064081ded3000210802c08039cd03d61880c008aa28009008149db00021881300999ad5000018821e08003cb043d7480060801a051d803080ca094545f000024806608065930035d0801208249710006848030059394002a2460480048ccc9a80072,
  0x80a3ff000ca88468080026500b2688024034410001e034a040032072e50004608415010002ac801e4ca778000808007379480088024ae51700048084bd310000a0802aa6f0e4004605574000660800853910a7c80860809fdf00042880100818f2f000f48802c0801849011f90800608c69f700007c801004ef84001e080017f00b478800e0efbe4001e08003ad00a4508060100002934b6b080eea0fd7c007208031c70157b080202700500006081755100053c8022080010f0298e08032080637d0102c480e202b4580020080391d00332887d2189c840008080b40b000f4c80480800125018af48022bff670002a6a3d94000e0800d8d0412c08018080349701bf7080241bd048001233c664001215e780001c0800dcd0c7398800e0c296c00100804963001704808c087c97b0000a4804008001f7080027705f965008a02256000020811135000134800a0f2fb80012,
  0x5b21900076080211311768480140821b75000764805aaea6b8001c01f590003c4af538001808568e5000048804e080529702568c8006245e20002a08144730031ec800c4da624009e1510a8002803f40802e808012230186188008085592700015884b68157dc0090080c829004e8c807008015c1001a3480260801ac90090d0802808001b7010740802007bf80001e0807d0900259c807607b348001e08022e5000e94804e0a1b800062080252701afe480040803b59000b948012062070000e080010701f93480280800617030a8c80300215c40014046024007008005d100633c8012084ca690000a8801277e7dc000e92f39800280a23480018049ab800600802f7d006d088032080116f3fc544802243b9f0005604ac44003c95198c001208040a3007b88800a0803085006774809c3400a4001a19eb3800580381480378,
  0x38694000e0800a3d006e808046c7c9a4001a02b840006c080097183300880880813c7500019882c010b1b802160aa1c4000a01e858002a0803b11024774809008036af00f4d480ec041b6c00fa0804d1b0343088164bdfb500084115448005808012530d57c8803c0801b41007da080486ee1100026117f4c001608019c7016548803e13507c005808009c70053648014266914002408007d313a884800c0f706c005a080154902c65080160f4b6c0006080f30b0005b8803c0800283009840803c08002f5099ca8801808001b1066d3881160825efb0005b4838408127a3002d1481f2080061f014600801008006470337e080723515f400180800709049a9481ac0e1a6400d2797570002a291bcc0016086415f000090802408006a30339788084151200000c08111790000d8804e0b65ec003208028bd005d38803c4675f0003a0800373007a1c8086,
  0x8009351a4f28813e23570c00c40800cb904d7e4801a080017525b0208076081c54900089480a2080040920d0f081b208006cd222434817208cb029000018809c0800b230280508084064548005669307c001e080c325004d0080180802291016eb0803c0c1b080084080026500e0f080420849351000104801208eca8004644c55c00d81aeb3c00bcd06304000a0e09a00060080001d10000430aaee100140c57080010082cec30000d8805008001b100870880463571bc0342081048d00019880d40805a95001b8080de01c21c02d008014d5000d64800a080a5c5000270802a776c34002c01fbd40070083e3390001a480200800c5b014894800a01e6f0000c08007eb05da088006d036bc001481ad6c001c19b81c007e0ba7b0005a08000c7108ad480780b0dcc00901ce39c01940711f400760360d8000836a55800060801ae30014bc8010,
  0x80006d080033703c9e50002253210004e280b7400460805eb701ab98801408000bf080033b05af8100fc0806f3d0173d8804c08001e703c0f0800283cd8c004ca5116400fe5b6798004e0801d53135b3c80820273a80044080194900727082aa080210d008afc810842591c007e08005cf015450801e0800445008304806608088fd001ff880660801d990c0a5c802682ac50000c08000bf08000c175a1c9000645561400586e028c002c3ced14006651f598009c08000c711a580805e02ed1c00ba11e770006e9ffb14008a08228b90000e080ca0804e35001a7c81160f54e001da08026810205c480dc08008f9004f44825408042d30006ec809a03d0c80078082a0e3000b28803008018fd009588803c08415810000f080184253a0001408067310043e8800408001911f0bf080024276c4004809a6fc015608003970419f0807c17f478002c88e620003a0801c550970a480aa,
  0xb65d7c014c396784000a02a510001e0800b9b493ddc807809b6ac0024080009508000ad323cdd0002228f98007e0805dad00027481f803f25c038208599ad000168804e080eb6f00483c80c209d969f0000088076080013d9a1d848140032b0400ac080098f0067a480600804e95001f8c80205166d4001c03ee44002a08026830125e8809e01e9440024080b1dd009b9c80780802353030cf4801e0f28d8001e080024b01b884802401db64003c08003371bf4f480702f4984002608039950051e08046d3d2a400ea150300030c01b6a8037e82931400b60800463267c80800c6e6ac800100801ae302af18800c03fb10008a1b2064000e080df87001f00812c08002230b00a8808e052d0400240806b39003da4800804f78400160802bbd0037c8800e03506c001c0a2474007e080004708000954d7dc900020422840036090de8b000038803a,
  0x69b76c002608010b1004448803408009493ed30082b8372c90025e092f43900000c8014031cac00120a84e8006607b08c01500801fb50054ec8124086f04002608137c3000118801208bd2c001e093638006a08009fdb1228c80569e77a80126064a2c007e0821599000aa080160805ddd0205a4801208174c50013b080800c2e900018364fa0002829ae7000300800dc900c5d080080489a0000a08003a900fb64806608001cd03084080ae0803f9101ba14801202acc000740802c0900d988817e0800fe955a3ac855a2eb6e80166080193100b7b4821e0adf20002a080628d00052c80247752ac002272bf40000c1da6d800140800623022400800a08023090017c4803208018c7075608803c083ca1f00007080060711ec0004080236303252c801208023590b0a788012081d539000f3c8030024d8c000e60111800240800805002230809a,
  0x802b4f00471c8018080045d24f954806008016690064bc81f4080040f080045500ac85003abe161000a804740000487973d000260805d55001e8c80840bb97e9000004802a0f1b2800420a03149000014820a08005810029f080fc0b16c800040d5ab0000e08006b90152ec807e030f68002e080ac1500321c80ce138760002208003f100caa4802c080671f00086c8004024114004809cef4000608000e9c96120801e19b144002a080fabd002b5080c60641040438080015b080021d06b725006e10000671ce9b8807c080065b060780833c0ee3c8000208010a500176c80060808243008a9880343b3cd0000649aff4003c0d3e9c00aa03d238006098d06800280802c35029f58804a03691c004208000d304fdf0803a15c24c0002197b78001808030c70324c880220c3f0c001408001f303bf2c8028026b5c00060b0460000209011650000148034,
  0x374ae4003c080029318d2cc80420800b1100a680807a0800529062d7c80cc27100c007c08021730105fc800208012b3202d0880180800313110cc8800a6834fc0018080044501f7c4802a080164f00f690806ca0b13800060803e57000f9c800e0804333002c9080520800d1f00f21c80080800abd3ec9448016109f500008084786d00004080163af3a400180800371006f848018dd3a6c006604c608008a1cc95c00ae18e6e800b4479850000808001192a2b00818a444054000608003b30302a0801804959001040826ff9000998812608380530000d480f433a6a400ba03cc00003208004fd600c4480fc0800107080013920cd45006c085f4f5000034823e080a6f7002790800822a74000280644100020c50ef000120709040030024254002808005db040a948002470d8800520807a0f003abc80380c313c0034080ab890004748356082c135000170800a,
  0x8aa4a3000018806e080386f00197c809c0d5c8c000c8d88fc00d006bdb400020803cdd02b618807605427c00a408022a3001d44804e0800ed1018ef8804c2462a000de0f3534004808000ef01fe0c80d40804b1f00088c807615cd8003cca29a38006208206590000bc8064277134003208000890462c8802a0800a750018ac802442e71c006c0803c6b0036bc80b8082a0bf000c9c801a08001af158e608028080314b00093080a40806dc1000788806a080188f0091ec80784b6ccc00cc080f1930003e4805008002f500616480120bcc7800300a56080070081d71f000258800e20c3ec00a8027f04000603251000ae03ddfc0016099f780038109d48017a08008830149bc83e417efc402520803d850007d8801015b8680018941d180024080035f080036d009a810042425cac000c080007f0394bc80060800e1d001cc8809671ae640018,
  0x8050a101f1e880a801f338008608005bf009e3c805a080078d01d278826a524bdc00160b2c98001808043b5000fd8812e05251c013008192e5001c8c803003624c012e35597000d008031f704ad908056080064d046c24803c080164f03ff7481920807705012cc880040800cc700b94080b001a4a000900898d17000040801c14cc5800320800067080028706c61d000a01eab000600800e8f002a90800c14f5c80036080003b07548c806808041bf002e2481ce080089f01c660801c0800b030030d8803230ac54005208002bd042360804e09a0f8f00002480680be2f4010e4898f8022c4e9fc0011a051edc000c0897b1f00006c801e080f551000498801208229c900012c803e6da1e800460800cfb3261b4800608014b7010c808078642870003808006410041e080303bf44000703f7860009e661c94005208000a73d92008032080065b0530bc806408100a5001ddc801e,
  0x8003b9031efc81521a12c80246080a46900a30c81560808ba3009580803a08009fd006fcc80140800a8100a99c80960800ceb001568800c080114704bd60804808093a700b8708046902a0c0042080008b726000800c08001a308003d1011ec900060800283c6cd44800c08195790003fc808a0d4cd0003c08000c51ad138800c08008593283e0800808fb8d9000010808e01b9540050035bc4012a01ce00004a0800d6912e76484b008006550e37ac81920804a57000a188010085f7cd000078800c08000650324f0802a08378fd0001ec80180811da7000714802a08007cf04c33880140801c8b09727080046090d8006e08028df022874804608003c70270c0802c11e208000408011a70137a080500c124000d0ad08e0006c0808a4f00b208802412a68000721b1cec004208002f5047aa8806e0800bf501e584803a08006650045a880260803b5900b55480280801d3f00198c801401cb4c003608003370d73c88012080f535000a7c8046,
  0x8000d3080014b0f20650008080ce7d00478c806c080377500058c82ee0310d80304524d0000a80803551000a50818835722000fcb99c9800900807f87007a78802408018b3026e40800426cef8001e18b844000e08c5c5f0000208016070164001e087c9c300010880140800df30b3990809608000f101107480060800059080026b122259004008024c5015c788012080201d00450c804207c71000200801fe7001db080520884f4001224d4e800860828caf0004b4802808073c100050480060800065080013702b981005a0dafac00e02830dc01b41000751002bd480442fc84c03881d6afc003807057400b808001bb516b4c809801bf64004606183000240805cd7001e788008408458005270a7240008081c69d0000ec804008002d7011e14805c098678d00001c805a396a2800460ac725300000c805a75475800780804705000af8801402042000b8085ef27000150802a,
  0x43758010a0339ec013e052b38000a846b1c004e0d48c80072080a4c5008e74806c0800df3147c0c80446ce60c002a01f9c000e4080189b01169880280803b89000708800c0800295040110801206246c000808008f5016ba4804608000a308000b30437710036a91484001208006d325d640804462e77800f698de84004008007e1139f44869ec1e3b000060800f47042bcc80060815fc50001d880d00820407000a9880147f9d90008a3297a4009a0562c80042080181301dcf4809e9bd2980022080038b08008270044c500260806df7008318803a0358ec002a0c5df0001e37e18c001202f070000e08002ab05222c80120818e4b00023080760800115038d0c80320814d790000e0802e080026901611c804208000f1037c8080025f491400a808051710080d480543b747c00100891f5d00003c800208001a30e6f60807608002cf402cfc803e0a1b4230000088016,
  0x74c7803fc0800347c2b54081a2adf3040152080080f24a6d880c40800281885f3080300800c0b006c308078080059500bd00808493c018003c0fb8800024080138b00f70880540903ecd00003080140a4cc8000408004c101776080022b66b40018080181d055c84800408007b500485480d21c3f8000020806887001fcc801e01ff40004e0804f2500346481081d291c053408003f108005c90039dd004c08048cd049df4800808005ab00595c81860802a4f0a3378808403c5f0001c08003b32a15d8801408fc3000460800d0101e27c808635f1b8003039b4f8000408006fb5c32b0801a080760300044c801c094793d00000c8002051c200034088cad9000138808408375c100045080360800c1116e3548006beeeb80042148e6c000c080002f0df1ac805a09553690000188006080158f02d7ec8006080a0d9000510801e73df64001a08026f50b86a08072080521b00398c81141bc9ac01de,
  0x80017b022c6c801008036bb01575c80144c843400120878e890000888018080075703af88812408000e535a0008068080e525001790805e0804f6d003204801e062508002a652f2c001808011a7013c7480840bec440036275040001808b4d000b60805071003cdc800a08001fd00d2f0802603dfc40052080011501e5a080020810be5000494807805ba3c001208013ff0c3938802208000651b492c805408110f50013d4809008061b50233c482b80800a8b02dfcc8356080535d007960807611a06c0014ab16fc001e0804b4900b77080221f8e4c0012081a4590012a8800808804430000c88046084a18500003c803e2216b0000c0801e6d01320880b2036ffc00480800cb300224480083407fc003408029f30018e480240cc09c015822e98c00180800493004d8c807208059f3001100803a0800e3500b1e480143cbc0c002224b9a0002601af9c008208c394f000030808c,
  0xa93b8007e08353e30007f4805811f694000604938000963c381c005c08056890013c480042482ec001808016bd0eecd4805c080078d032d34803a0901527000018804a0801835001154801208000b502288080ca706014001e080090700e6d0808c08000df080051501f499008a08008e900510482ce08002330974b88092bd298400a0080004f080005302e80d001e35f83800680d77c8002206d5b4011408000d301785c813802b8cc0068052b740012080894d002f788046080006b20b4c48030075ef400c2080061109cad880280805435000408810808000530677b88020080c1330002a8801eb744a4000c4d2d0c0024080d597002b54802e09f120004a3bff8c00400800ddb00174c80120801349001f688014080166d0475408004081348d000f188080024c2800280800fd114c598801a624c6400825d31b0003c0800d8b09e80880a203986400440240ac05c4,
  0x8083570007508038058d200150080033b134840812cc47ae8019c02e0b0003e080f1750007b480a8074a740034084701500045c80a80f7d1c0012080009725dc58805a534ef40018972dec000e1364a8006625b304001e76c780000a08017a51f23cc808a057d6801c80800265030348819417cba000f0a831c00082562314003e0800a137088c0800404fc08005a08004ff145a94801208000bf504ae0806e08008db38ac7c800a080134503c1b081740815aed000a98819e386e740020080cfc500583480040aae96b00000c80080800fa11d9e3480125879b0001808006f7045d60805808000c70161d0801a0853acd00030480be04e9c00014080040f499448800c080003b132400805acd812400520800d8100d128801a0807dad00022c85ca0a4560005e080219700162c80180b8b54001a04f34000b20308ac002608be495000050806c,
  0x1771b8000a0804c1b0006cc800e080055d002ab88006080641500af64800474e1ac000e080e171000218806a080395b03c81c8134c066a4000a08103ed0024d880241049d0000c0817edb001158802c0467e0002e08009a90030fc81ca08000d34d56308106100914005c07ac8402e6286aa0019816467000420c8f94005008048130004cc800c06a5f4003c023dac010e080210d002120800a08001670694ec801405ea2400401993140054080057708c40c80560816475001bb081120800a63002844808406be2c000e081c36900017880360801aff04345c804808020a101da74800a0cae18005409507000aa08046c700047c8054082c0f900086c805a0800dd52817a080c0c6f7a0000a3506c4006808e583700002c80c608000a70e3590803c0fc2a800c440c53000ea05028c005c0808a19005b1c812c080228500de7c82260800a810033008018,
  0x8006230058ac8012080232701a8a08010682c800038080221b07913080c0087d669000070809c082228300078880700807ca30007088020080036d01d57880061d411c00109e4fb40038073d5c00840800f4d023fcc80a60800c8912de48811a047004005408000df322a4c800802014c004803dd440010032b2c00141c09e4001608002ef0575e880b0030e6801ec0804a1d0053208220029fa00012080138b00921c801a4af0980004080730d011880801ab8c1b4002e170fd000c80b76a00024067e080036080017f0111f480120347980066080bd4f00836c806a0800d69002f58807808008530a87c883ce080041b0637ac805e080555100f2a08032083b7bf0001e4800a08176b9001b1881040800cc7001420807e21e624009a080035f00651082c0131090004608012470050ac81140803a630179048050080683901a05c801008008bd1d0784800e811a20000c,
  0x8006470031b0801e08032ad005244800c08009f504f2b480260322d000483990a0001c09535800020802513000f7c801601ada8000e1d3f9c00040bd9e4004e449aa801b8080c857000fc8807208019db01ce748172080045500dbc08026080006708000a305000d008408051e30006448162081cde70005a881060800425003bc4800c080c37f00081c804e085b1db000168800205557c002a0801ca5001070800a0806e93000e348008080067f3e2694808808001b1080048b010b0d0042080011501882880360826fd500059480020800d8d7044c8803408000e91426808032080d289003b5480a208000c501f528813608001af00d37480d22ace8800080c0638001c0800af306a680800ea7dbb40030acf87c001c26073c012008006fd0044dc811401f9ec03b411e704004208c087b0000488128045238002e0834eb90000b4808c01edac00340adb8c000208006fb04e758801815a3e8002a,
  0x802f410014b0803602917401060800ae50bfb98808c080039701598081c0080026b61c200827c080021d0c3cd8823008123eb001a4881ba1ef99c00080800bcf1bd90c8036080b71d0072f88016023a24002608000c50800259050fc10012080046310534c80400893b8d000024801a0802b8d017228800a0806b5f000a8c8014041fb4006c2b2b240090081cbaf0000ac802403b6bc00ca080154303d8d8817606ada40010a8a76400aa202088001c0800139062040800604341c001e08242350000d8801408132cb001e70802448870800ae06c27400220339a800200801fd30239d8807c082a0b900045080241e4128000c0810f1b002c708006080253d00686480ba0812e41000150804a029f8c0036362e70031e03d0cc041e23d7f8001407d530009cd925d8001e090763900001480340803c1f045e1c80061c64b800a4747f80001e06b474003a,
  0xd6fa4005c1f3f9400186039f4009014db5c002e03c8d0040a08ba4d500004c803c0800e590cb344801c8ad914005a1d134800125f7bdc0060080041ba3dfc48042c1f6b000207dee10006001c990005a78226c00720839ed7000548801208558f5000064800409a32c006e080d591000e90805408001cd08002f9011459003c021410001e08090070017e4804c080002f0800239055a4d400e0fd360008808003f156fdf08030080011b02145080800dd9f0006c080020b00b90881300806485002a4886c8058ac8002863adb8000208097390020e4800a44f340000e0e5084002808007bb224ba4808c04da6400100801d9514d9e4800e167500006c02c19800060cb04930000048028080279b0b37b4800c3c6a2c000e1aa3f8004661802400444022e40012081cc31000320801608002e700aa1c807e11dd080014,
  0xade9404d8080074568cd24801e0800443004308803618c30c003008009ad017a9c800c4c9584001804686c001a0800dbd2e58808058081c19b000390803c084b29f0003a8806c0800293017e80800208001eb00df1c800c080110b00118c80b80800757026424800c0800b510829ec80180800305076e84802c0803f0d000de4809a0800209012360800652c49400a40800ac100554c800c591a0c00180f3c7400400832e4900018c80609d6f1400ec08012730066ec809a0801247019f6880b60510a4026e08003710051308204cc4ba801880876edd00002880fa08008db00b4b480b40801537002c4c802c36bc54009460827400da08046cf00aca88030032ff8002208003a90201e4801a6893f00010042c90003c0895cc90000d8804a0820063000a8480240865b1f000074800a0800d85040ed8805a77574c0092080009701abd080040b8f9800380800617b150f8800a2be6840318,
  0x520088000c080095f007180804e0800aab0078c4804e3ba21800960800d69004f24824c080690d0104bc80b40800b7b0038fc80040801c4f00570c80aa0e4a40000c9791c8002208019b5000f0c80020808f3f001d608028080089f003930804a5fee1400c60803a5b0169f0801c0800985009ee8805c0848d43000200814a07a35c001c3465840018081fd6b0009848018450e94014a08098e30006c080fc0800ffb15e988830008011c328d358800c08004eb002df081fe0800c95174abc803201fdb0003c081a55b000758805485af3000408afe1000140803605017858804818a1c8007808007cf00bf6880b225baa4004808014b10c1b9c804408051cb009154800a080539f000558800c4745a00014080047f09ae9880826ec2ec003e1fe09800120800eb1001144806c0c439b10000048052080721100e538803208005030322e4803a08000c7080016f0b0341007ad779f4021011e10c00fc,
  0x1082b0006c046ca800040801763045270804206f1bc002c0a56d40004080756b00050480540803dcf00057c80324da880001c304c38005a08ee5401080800175080040701c3d5006c080042710955480422bb528009008055e70010f8817a142cec01b60f6f4802a058fdb8001408006a1ad32c080040800cbb8cb698800603807c000e53c5700018081170d000160800661f46c000a42a140001e6f812400ea091fb00282c4d4fc0062080645d001418800602d4b4001208000df58b9288024080038b0ca19081320800a633c3b6c817209996c9000018807210c17c006e060f580018080475d028d6880124120e40030237fd400040995640014080aa17003ff48024080050b4003fc800c08010a300b374811208006a34ad600807808003d1011f7080360975441000024800208007f701252080360800a39011fa48046080016102a2288008,
  0x80008b08001b7048a1d002208223e70003308030081cabd001d708008080032b130a6080180802a97006910806a080754d001e3c8026080085f0656508016081f23d0001a4800e0800a8b38336880360748b4004c01e8c4016e080055100bbf88086b5a90c027c5e755400340805827006f2483303c732c02de143aa00028124b300008080143300938080221b888c000e78b1a000040802f0500352880060b7fe4000cad828400081031bc001e08486dd000038801808005db029a98801605aabc0008b8361c001608002930bae7080140807b170012088060dc91780012080d70900016c80360800371240ff8802e384984007405fdbc048609d595100000880c608000a39aae0c80221931e8000e08016e101e0c480340e7f54004e080048100af38809819d908008408b651500002080c6097913b000014800a01f6800012aafcf4006e08058b50005808018,
  0xdb3fe000f608036f700167c810008205ff0000b481623a23f001500228300026081b9fb000df48034080040f355f5c801446ce7c007608004d5045cd8800e5b0ed400120800c91058a98800c08241e10007908010057b10002008003df03bab0806c08038650164c880820800e5d024f6c801e08001c1080035f00ed19013a0819ab700131c806404203c0042080089b3a5918812c11e560004808260f3000ff0801444a2c800481d05a8003c080dd15000160804243f34c002a0939d8f0000288064080076105be00829408009eb0017e883de2aac74004a12d4380042091ff9b000014801208001cd0c3020800a080479901b2dc80021a4c08009a0cb94c000e1c0b98006408008830075f08038376340003602e5ac0042055430006c4b42c8001608005a71782cc801e25c4d0001a0803c01006f04808a106b8800480811abb002f0880b2085a7b100006c8020,
  0x915ec0034043554005424b514003c0800a3903c24c804a081d5210000b0801601d094000804660c000c081fa87000644801008479d100003c805c097594000a02aa50004e080006702cfc4800e0852a41000178806a080187d004164806c080047f00732c80d808004b10760bc8008083648b00047c801c0801ea102711480a408005cfa02b6c81022a063800fc0d925000d2080316d02f444804e0801d3f029710802e0800b2906bd9c802a0823c83000d208020081fdf3000c208034190458009c08036d100d980800244efcc0034080017b034a4c80140290fc001c09a244700000c802a0b8aa00054084032d00037880a408005173980b080f008009250aa33081ea08019490025d4803007fcec003208241cf0000c8806410f9500084080026b458c28800c08110830038d0809cb14f680014033ef00018080e1e5001880800a0cf9e40042080036d0a75f8802a0800af123dc0c801a,
  0x15ad78010c08027550140a0807a4d750c001212c8480012080fd7b000c7c8022080161b153120800c05218800aa50516c00820802333003f90800e08028610e387c8004020124000cc2505c001808001cf061c2c80840812779000c6c802a0805cbd001cc8801a53e17400de081d2010001b88004080b7050005d08030080511700141080a229171400740800265080033500f17d02340800de511343480d2080ab73000d588096c3ff4c005e608c70004208000bf016e0c81ee083686900013080a008003051afb5080980800d03002da080a0081c8430001e080a40801a21084d888006159e2400161061a0001a444c44001612cf00003e342cdc008208003df7a9880806c2513b800840802a1300dfe0803808013af00ddb08018460900002e0a5aa400360802fed00f228806c08000ad08003ad01a5e100bc0849627000158855289ec3400d2080002f080015d1ef0a1000408015c1028cc88026,
  0x23ed0007e02f8e4003608043070020d880460800f5b003e3480200865c4700008c803431845c00120800557032730800208014e3012634808e08018770064b08018080a939007b60800208003fd73634c807c02fc34007e08004193c26e88066080294700aecc80ec080078b0a429c83420f27800030080454900802080342638f8006608005bf03063c801e08001b14042b0801411aae80184080013d3c108080b021aba00066085997700017c80ea080017508df8080d82e7cf000340bba28009e080bc1d00053c80222e37e800120f4c8c0024625e2400420800da302d648803808010c1009e48812405ea40000208001c933b524804608012532cd4b08096073dc400240803c5b0245f480960800c9d001b30803c080a41d00070880622cd014008e0803bf5000ac8841c080006d220e8080100fff60001808002bd021a50805c0455c800ee08012fd0dcc8c801a0800709009b988018,
  0x8009ef63fd3c8238080015d00b2d48110080070900275c806a08005033ba300817c04cac8007e08003370108f4808a02dc98002e08003710819b4810a080e629000238809a080024b040e3c805c080083f0affb480b808001910857c48006080001108004cf150ae1000808054e9001730803c080281f015e18802201dd5400021a41d0001c080076101cb48807e08073810003cc80380aaf54001008fa84002a080081503eb68801e968a24000c1547dc05ee01a50800300332e8005c4d2430006008072f5009c50800a08bc5ab000054807408007e100244c800a08012b30031e08006022ac400260804963023f68800a6c804c002c080a3af0008a4800c104b1c00220bc10000500830e230009a080540253a80042738d4c0004084050500039c801a0805d410021c8800c45ef20006408343430002588008080586d000d78807e94bdf4006c0231ec00120800dfd003c508030,
  0x8047e1042148802802f3e800962943540030080015b0affd482b804289400fe0806cb30038b083900a10ad5000010800415553800320c8fcdf000004800c08076b50175fc8096080ca090017c08022080025708005ad008fdd00780800c1103ed6c802c0802b2700200c80d608039af03ba4880260807d8d001cfc8022042fd8001a0eb1a400706bb5cc00440808a3500283c804841f3ec0024039afc00404a603400a80803fcd00201c800c02e4ac00306a65e4003c160d6401021293c001103eb660023e0800e09010e54813a19e8900144040c88006002b56800420dc57c005808303df000a5c800208055ed018d10804c08000c508c898805a0801723002ae48030081297300042c820a4a925000bc287618002e0818a7b000204800e0803ea1025b80800402716800e4081772b0000f080d208025310023dc8014234f74003a08099af0057908086,
  0x81c117000afc80220801541002b80832008133690001c082ce08139d500021c802608000710937a8801e08003fb00d40c804208129d9000158805808009f50427088042025c440048023604002a3dcf80000227c904002404a434001e194678004008006a100cb2880ae08022030212c4801e028da0005a080358d05ee9c805a080008b01d0e8802008115cf00156880123d34740006080035b004ca880060908539000014803408be240042d7a210000208001f700abf4807607a160009c085ace30001c8804e08010f3019d1c84b8080062f66835c82520804bdf013c2881c0180000b929178c0480800eb90044288008afded8002806bcb800083440680082080013303b1b480083da08c00420504e0002203777c00240b3cc4000e082220b000fb880060386ec00240801951242c8c8066080011b031778801c6284a0002c01fdf8004c080035f2f2fb0802c,
  0x9b74e0008c0809b8d0079b88036084694f00041c807c01e20401800c7fa4030e0803853000638801c703e30009c6e407800240801a5114e1d0803c3e7af8005004bf98005408005770075b08156d0a69c009002d79c00ea0800af12fabf08090080060d020dd08016200000d1b735c80260801d890040188058d1ad08000c0a65300024080138b002a7880545945a0004e080353302754c80cc0813fdb00159c817029f3cc02561000013a0afa08032080038f194024801c0804aed000bc480680800c6d008c8481240800bb70080dc80e4081133900342c809e4f526800180592e800045a50d0002a0800b6f09ba3c80320801eef0229e88012080b4b500048480160969d8002a0668ac00b68f3408033408001c96954c080360800851718adc800c02466c00020ad88a5000008800c77d820003c080259700068880060292ac000a08269330000788062,
  0x8317ab0001ac82ca19bea801860804f19014a34800a6c2da80012080087101395c800c080a04f000b64800c72d68c0050021044002e080038f064de880300802b330178c88096080013d03bb74801e073fe0008c08110690003b880460805cd70080f4805608028ed000df0800407f6c8008c11fdd0006a2fd54c006e08e931100004080460bb6ec01c808255730000b48008080115905b9f48072080540d002c5080243b550800460805b3d023c6480380a140400407280ac05e8080128f014a3c808405f2ec00020292900072080d6bd0004b480060801fa5002f20805a13c15c00100800805019f14803002811c00140e0aa40022095e800008080001329f63080120807e61004f0480726d8a1800240289a00142080037700abcc80a208007eb081f18803e080296500e1d4803043eaac001e0803541001e408012052184004e08001e7080026500b3810070,
  0x1e4e540008085ae810000dc80161957980048038b98003608919450000248020106e2c0016080002f09a7a08048afa5b0000808004bd0121008046080a141000bdc8042080175d006930802a212514001e080033715bb20808c05b83800c66b9d8c0006067a30002208919c0042041aa800420800a6701200c803c10e99c000208006f10020388016d476840024080061f0138e4803287ded0005a080260f0a7ddc809401ed74005c080257300080c800424a35c003c581f94016e080042500a32082dc080378d0568f8802608123d3001874807c080074f09dc4480c6081ec9100046880560801a17000b1481120803ebd005aa88170291968000c08000b50310708046036294006e0c0548007e03e054005a0800eed0a6e98801608001b1080052f012da5002c0d5074001e08037450030f880243310d0000a10953c00a8d6f14c0050,
  0x800d874fbe6c800608043a9004768801c08003970bd87080740881caf000058802e0800b890f8c64804e5fc19000480be14000b408005174782188014080035906379081f202665c0042c8b688019e08078bf00112480fa081348100091882e408684f1000070800609fcbc008a0800f0d5f35f080e2086138b00009c80240800ce30934448080089f73d00004c8052579c0000300800065080018538a06100080808af1007850800a2c804400140800b9b13603c800a0eed40009008001d3275b20812001e66000060399fc003640add80030080f7550007f88062519bbc00240cbbb4004cc18f540122080427d001720800463a69800448d73f0000c081ddfb000b3880460d7364002402574c005a052350001e080164f1c0854800e08019c70712e880720813e6500023c83c002adac01ec06df2402460918171000010801650196c000608003b3010c98802a,
  0x9f2ac0084080004f6ea0b4802608000ad237b9080220800ffd0028448042080023304eca88092202a540004080020908002a100b94d00020800c410b3858804e0d1a8c003401eb7c03960d7a18039c01b9300012dc66bc00024e9ea8003a0802f0504a13c800808102fd0034dc801605ee48000e0357ac000608002330c7c90805a0802429000a3c803608004d50322108012080b7c10002ec804608011830121e0807e080157f1413e48020080033b00c3648040080037300552c80440800d011941ac80604967d4004208270eb0000b8802408450b9000050801c2813b8006e02836c0016a62cf0058e0b3304027e080028d00d958808e0800419020a0c806622569000260823095000d0480483be1fc000a080013d080045d021d21006202734c008408042d300542c80300806e81002674803a081f8a3000780800e1733cc001008001eb6e184c8020080c02f003394800c06a5d4003c,
  0x80052f052ea8807e08002c5041424800e0f1f30009008002a1007150800a095ae6500000c8024080077323b8e48086beb36800600811fd100041883780b6548001202830c03a2080a3e500d57081182b23c0005a080024b00981c802608254350001c0804c0800d21038cb88012028b3c0030080028100dd04801202d60000780801a03001e30803808022e503cc20801c08102830054a8801a2c4fa4000c0815fe9000974802a01e3c80030cb13f80034080151702eb0080b618dbf400220869b99000090803e09130c0040080009d080010d2bab45013a3321e0000a080116f049cd480360800a81107760802a08016130107c4807e0800ac1001b3082de34f624011208001a31a673081fa06d67c005ab63d380022057dec00240800a7f005274801a3ac708004e08008f900f0ec800c080107b008e948066080071300276880580800ce502a2888134080069d062e108040cd11900006,
  0x8029a7018b2880620810c5b000a4c80ac68accc006e03854000700800d2b0908a0826a080005908001e7062cdd035408000471b73748102080349103dc208206080061f00356c801880ea2c00600826167000e8c802a362ef0003008175810003d0802eb64594001e080010f51bcb8803808004a3009bc8801655e7bc00240800115036bc4803c4789440002080c2a70002f8802806a1580014080003b1ee240801c0802ba301a2f8805c0801069001090800a0387fc0002cb06a8002808002e708006d90081490050090118012c080070987ae508028080040908e3e080d2080232f01a4fc801208e968005c08021a101c12084ec11642801fcc1c9b00066080881b000864803208000431259e0803a01e7bc00980d955c000a08062170002e8801e5a345c003836e5dc00a2180000b0800067412eb9003009824800520808e630133bc80c60a768800540b2a4000020808413002eb4800a,
  0x82c8ab000558804208060bb00a494801a023bd000584000003ab508080302189a0001e07f134000c16b9cc0006080025f0090c08072083e1c7000504805c04939400280b3f94000801c5bc001c02c2a4006e0800d211bd1908058a92300000c0801ec1007f08801e080033d027ccc80300800be101983c803c286854005408010bb00d35c80500800685745a3c80e412a64c001e039878007632e914001e7dcfa000240807bd301348880060807ced006c84802a0805b49001548801a08016c300239c8018082eeef0009dc8028c2f97c00ec080159b06282481f6080581501be40811008000a708002410b32a1033ad756ec003c0801609009d14802a080788b0001e08002080013908003f5018ae500a60823a5b0010b0803808033790048e0806c08932030000b880160801ab101aa3c803604c530003c0800f59000f4880240d2ed0003808002ef01dd80801e08010390e1e9c80123a46600034,
  0x800827012bd8801e11623c001208070a5001ac8802e08094c3001a9480140800c2f0077a4800a080823100fa2080420804a4500164480aa190a78005868029800562437ac0040030aa400200800bc30cc484807c0804a570050c48008080085d00803c801c1d38140048084c2c70002dc80d4080188f0151dc80900805f4700193480fa080003b5b1be08018081e589000270806208011ef0b791c806408004a32261f48014080141b054254814e0742e000b0180000d9999408066785a7c03ca080236b0536a0814c08ec58000408453bf0000c0802008008291cf700802209961e1000024801208001f7163608803008d1f8000c0805b87000ba080120800e576798b480680836da50007b48024083ab6b0003d480f408008270ea1bc80124b6a0800200817c7500018880ea1df94400705fccc4003c351f2400200813b6b00020c806a080062f022cf88188077218039603d7440036082b82f0006108064,
  0xe2d44002e025cc8001e0800185035ed48042080005308000831b0829001808037c9000468801207a0ac00120d5a20000254320c004e929000045008024c50015a0817a0813a5900154c801c0802af101dfc4806e091d38500002880580803ed7000b28800608001cd017b448014080359b00becc801008abc4006823308c007e08000d3030f98822e10a5ac002a114ce8004608022e10732e48030666ef400060800b5d168360804e080774b0024e4803008004695e158c800202ad60000a08001f308007c3009d2d001e096f30001a122a4c000a01c698001e08004811fcd34801a08030950014188004080b0ed003090801eb925b4004801d2a400724c9da0003002b8c000de525a8c00d808ae7ff00003c80d4081aa5b0000a4821c080051b009e14811a01a24002c2080136711a60c80c802740c003a17e12800480c721800bc0802c5900f770800c,
  0x800581021c30806208006cd029c5c8016080f60b0001808012451dac0080081e6d900092c8028080ed790024e4801a3312e80018082b38001e01a7ec0010080357d02d57c80c2088db1d00009883e21697c4013808004fd0e64fc81ac08007b505305480a208004270723b88108080ab4d002368801e08009f5076b348034080006b053c648044084342f000094800c0800b99020ddc802a03ac10006c9e90a80046080148d003e94803208096a700192880906e0228001c71bf50000c0803a2704b9a880240803a1500357080480800089080015d0c39c1006008065a100198080420804165031b848012056a480074153170049e03898c00b20c86d0001a080119b018004807c0b535c015e115f2800b8080074b0519488092080011900d84c803601a9f800108b3f98002408001250723008164b5f838000c2e9a60007608024d7006a2c805c080903b0017e480062b7ab0001e,
  0x801e3d000a5080841de2d80006117e4c000208000e5087a288016032acc002618e7a000ca080576d000e34800c08002bd0c8f4c801e054b8800261d300c0052080018506a5488026080103d203a4c81f20804ea1009c68805a7f367c00822576a00018029d300006080045d3d593c802c0802b970c7a14803c0801fd3000ca4814408743c005408035bd0035a480ba0828aab00067080cc0805293014b2880c40800ce5002bb0800c08004bd003048801e0869de700021c804e2320e0000c0814c6f000168803023ee1800240857d21000060805a9cd19400540800af3032d2484b608003fd03bef8800ea3930400840227540076516bb8000c0802141026f708044afa3f8002408017cb04ac60817205045400440804177000a2480c40800c5f00800480023f5bd8003c0ad57000700569d0000808005150e5c408030036fa000ac080215905f2f8800c,
  0x6a5c00006080064d002a6c8008a1a40c00060817c6500086880280283f80024080416b01d1008032080772d00448480ca44bb18002663fc7c00ca122568001408000e301e100802a0800527021f4c814e0804a410293d082cc06e6c8026a08032150176d4815408026c900366c802a080028100ab788018025338000235a0ac003a1d64000054080109d00a8d8805a13e75c00429e6760004a0800c8311ee2c8066086bbaf0001c0810e27f5cc00103f2154007a019f100010028110003e0a63c4002a0801f4902a8e0801e08050530008b4800c0803e090088ac802e0801b2300cb70805408002c540cea88026080007f089b3c8042080a35500074885fa09144400040801cf309768c806e080753d0071e080100800e5d0d6980800c08000b3080017f1631b9008403072000840367f800141b6cb0004e080c6cb00359c801c08025930013748012080024b7c28288084,
  0xbe41c005c0882ed10001548018080b04100c124800a080204d0174f0801883fac00068080ac450006b0804e1c6114000408194990002c4803209615800040292e0006008016331a34608006080007108fe44805008000970326a4801808757130001b4804c16cac4002601cea000f015070000a66faf7400320800167080031300c231011e05de1c019a1612a000b408001150c7ad880a0080010d027858817401d49000621f53ec02ec08001fd05430c80240800cb30082ec804208003fb16258880260d4aec00222367a8002087a718001208002b30565c48058049d04002a291b10004202883c005008005b30044bc804809a5c2d000014802208000bf080030104cb49003202d124008833b2ec0170081c27f0017a4811a026390028c041bf80128422918006421b640001a0848cb90002fc810c177ffc0050081394f00393480ca,
  0x90ef01000014801c0e799c001a0805639012140812637429c002403e4ec004e08000c508001250178f1007608115d90002948048080085f00fbac810a0800191080055d021081000a08265550003cc80420b80080074080007f32000081ba54639c037a08039eb0025e8800c15d280000a127af400e408000bf76dfac800608a7d47000018800c080004f1baf80800c4e37f8000cb315d0007208022ed01518c805c082b31b0001048030461b9c00280802d43007adc80924d75e0008801e2d0019808001333c52e080600800515764160802c0810ab7000268800a08055850019a4803c08025bd01b75c80140801cf900164c800c04ae0c001637539000080800101a43f80806658e60400308870d400120801ce10007f0800c037d4800280801d7d140a7880a206c834014c4aafdc0076080b807000300847403de180006592d3400aa0808c0b008f6880cc73d0e0015a,
  0x801c4500c1ec80300800d030021b4803e0347080030db8ea8005a080422900295c800a0800287876a2080327d614c0006513950002a08008f50044d48022080cac3003d3880bc20f560007e08007272d98ec808e0804d33023988825a10926403cc40b31c005a080046911b4188024080002b0e998080e80c6030000c48c378003014cbf8005a18a7dc003c080224b0c552c80620800595178568806c08004b10439d0802812f5a000b4080387d004ed8800c082869d0001e0802a098748900000c8030761ed40012047ad80018dbf22800320805fe3000af4801c0a1694006808019ed004d9c80580250a40038139b140088080733d002dcc803c825da4003208002b3080052900bde1016c2bb70800d80a82e801622afdd40020080003d080060708fb9d0022080006103b19081028ae8ec00742831bc019208019451fbbc081187404f00032,
  0x8012c1410ccc80a0080122b38102480c2237ec0017e5496e400ce080fe4d0011a8806408002ef004ce080622900fc008403bf9c052c4710cc00500d4d2c0018024ed400060846cf70001608082061584001801c11c0018080b1730063fc8008080927500080c8028080020b021e9480020800805011068802e19deec001e080103900b8808090133c20007a080167500c0c4801c08031090004d4803c02cc6400b001f4a400222ec1e8007a0800a6700401c8006080928d000758800a080003b080022303e72500720800f17001f2080a4174ef8008e120a5c01e801a59c032e6eb4d0020a0812b2300075c8008b3076400580800a7500210c810e0ad52000085f8b50000c08000c502b7c8800c3a58200016beaf4c000e081c4db000088801e08003b318bb2480668fd590002a080246700893c801008104530045b480600202bc003c,
  0x1bc5ac00361592280104a24e7000fc0960080108074cd8008806a6c800780800cb904642880060eee6c003c080249b07eedc8086080b8eb00536882040804e9500b3b080b204dacc0068071024003a080a0db001158803c08000e30197d08048080010f011a60803008005030b43c0806e1013b401e00800119014b04802208028510aff20800608001076999fc801e25ca88002a08095210002dc807a10471000040470e800320804df900705482ac082ba050000748052083305f000948800e0809bcb00064c805411546c006408000a7752e8c808c8a056c0334081f0f100009c810a083f7cf0000b880522bef6c002a0802d1d000750807e361ecc0114080043f2231648042080110b0012488008bbd998000a0a68b4002a0809397000690800e2700bc005a07e320001280b174002a0804d5100d3488040084b949000048801408033fd003ec0801e,
  0x9b783400360bde2800240802fed0979b08284047d28011e08007510a9bcc80800802fcf00470c80640657cc004e08115f900106880180801cb5000b58802c14c3c0002a0800d1f039e54800c080018d01fa3c80780b88340150bce69c03e40c47a400580a23e7300000c8006080033b00534080360804b0702cf9480020a76f00004455ce80024188700001208007f71ef5f4805c080035587557c801063d40400f00506f400500ba07c015408025cd00ba5482460872311000030801208003770fcc2480140800eb70c38fc80180800161214d5c807e08030fd00a2088028080260f02ce98805a0800b5147186480080809d9f00514480700ec25c002a080047f280950807e081853b0000fc803e3e055800184de2280114080023b009c40806408016d91c2258805408006cd059fd080c808057af00074081f2081ff8d0002248082080d8370006d88020504898003608004bd00991c8064,
  0x3e264000608002ab02cc78801c0813b890015f0800808000430426808184c0ec58002008000bf08002bd04c019004e66c194049e274660010208460cf00048480880e3f4c011c08016550c316c8040080e7d7000d148012080024b154d708026080116f07b3d4802408088030002a480060806b0f000cd0800a7c6dac005c08001610152148082081ab4f000300802a0801ecb002d0c801812234c0018031464005c6e836c00640841d0b0001d4806e0801d4b000ad0805e04d604009c0800a6139f84c808a080089b97099881d40800b115553c08068080ac5b00a8b08180080006706fa108130044d3001fe02bb54028876d4b400140256ac0028030804000e0805c33023e708060080003bbff9f08040027b10001a080910300a9c4800c08082f1001e04800c08fe16d00001c800a2c30e8000e25331c002e68db400012081183d001cbc804427282400540a44440064,
  0x8003f1b4e7b8807008002e704f0f880260852bcd000064810c080018d21f90c8014081404008e656670015e33a2ac0108080049d00455c817a080957500d8b0803a080df730017ac803c0808f1500021c802c045584007608298130003608120272d60001808003018bee10800e0878d19000134801e080062b00a7d8804804a0d8001c0800b5d01e390803607d304004e0803f9100061880864c2cc4005403ae340046080af0900640882842f840000a60801a512322b4810a0b4ca0000a08035bd00192c803c08012b3002604803c09a79f700000c806e03f4c00148082bced000090808c0801f75030248809408000650440708080099e5000340801a6b01c098802c0800b3f04da5080880800dfd002760800c13b768001a,
]

theorem S0 : RSFrame.seg 52999865000000 52999865997104 0x410400000110500114000114100041454410015450115504415414510045555005555510514514404115510401404414510550505541014551551544554405551514515455455555451554554515154551515455515455545555455551555450555515415450541514515514551551555515455154450445455455555554415545555555554555555414515551555415455555551555554554555555415554514554514515555555555555504551454454555505515515551555555555515554455555555515554550514555555555555555515455555555555555555555555554555455555555555554554555555555515555555555555555555555555555555555555555555515515555555555555555555555555555455555555555555555555555515555555555555515555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999864991808 0x0 D0 8027 = true := by decide +kernel

theorem F : RSFrame.finOK 52999865000000 52999866000000 52999865997104 0x410400000110500114000114100041454410015450115504415414510045555005555510514514404115510401404414510550505541014551551544554405551514515455455555451554554515154551515455515455545555455551555450555515415450541514515514551551555515455154450445455455555554415545555555554555555414515551555415455555551555554554555555415554514554514515555555555555504551454454555505515515551555555555515554455555555515554550514555555555555555515455555555555555555555555554555455555555555554554555555555515555555555555555555555555555555555555555555515515555555555555555555555555555455555555555555555555555515555555555555515555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999865 * 1000000 ≤ n → n < 52999866 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999865000000 52999864991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999865 <= b) (hhi : b < 52999866) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999865 52999866 RSData.cov b hb hlo hhi
