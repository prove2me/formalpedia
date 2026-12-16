-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999857
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:09.502975+00:00
-- url     : https://prove2.me/submissions/7828bd56-b16f-4130-9df4-b45df7071833

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999857. Every even n in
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
  0x802273012374832a2a99680442080acf7000ef48056080541100e558803008017330070788064080103d019b60800208543bb0000c4801008002874c6ecc8032082763d0000c8804608006830047f480140801145002e04800401c11c0012080049300415880020811b3700059c80a006b00400260801e4f013438803c08051a70010d080100800b1b00585080ce01af8400c4dce18c0020022304028c2883b4001808f784001e08086ef0097f8800ed64f54055c080e5c01700800623007084808205f4f0001a08001cf00c524801e082162300074080160805e270060cc801e080ae1300967880020ed89c003008035e70269e4800a0817cb7001fe0804e64c4340002534940002a787a74001661df40001408093e50001a880400801021001f38801e3d410c001a249548002208004550036b4801e0696d8011016b3b800b808001eb080025102fc29004a081292f001b8c9606,
  0x88a5090000e480423eb488009216ddd400583f7aac00548820b40092080022d1750d88034804c6001e8104350005e2bc02c047491200c00740800a3103a66c800c0801a6907d56480344306bc00bc03e33c001608005d509e5e08032c2ddc4007009d0a4002403c21c000c2936f40012080035f0800833006c490012052b6c00180801d87036294808a8afcf0002c0801e95006548803c31d7200060080266f04fa6080f008028c1000c80805e1e7e6c0090425c4c001a8a0c100018080373f0092c08040082a40007e0801087027d74807a01f8b000820803b53057c24809605442000c2039d340004081661900132c809c0800ce50070a480260800a67991b1081180a092000020d0cac000a0800a210033d8801a295d9c00460800fb3001338801e08016b5007e54808c08823a500008c809a3e9700013a,
  0x1be1c00a80800bdd00b93480a2080013706625880e40800503a70a9080300f02d000080b8ae000460801b91001014811a0baea0019a080183b00b1948226080119b1c43a083060802e370015fc820402709c00300be38c00680fcf2c004c080075704b234800222e700001608014bd000cfc804e0d2f780036080f58d0001bc8008057734006608017e92856108004085503100004880320807a110081d4801808021e903305c81200804b6d000f6480366cd3a8009609b7d400060801feb00f91080160800d3d734ebc8048080197902a444806e3525b8003608d4e8d0000448046030060005a10000470a674c8150020b1400740801549001694803008022090007f4807c08012df014cac80380806cb300172c817e080003b17d7208002bba82400ba082c83d0000e881420899040026080a373000db8809c09839ad0000208028080462704bed080501b713000120b3f5c0010,
  0xdef18000608039790003fc80540801231176afc801e080008b04ca58801e03dd1c001802bc5c001a08026b3029d28806c488330000a0811e930001bc807e1dc340001a0234dc007c2732940036735948001401aa80001c199128009e2392b4000a023a18005c08000616eb540803c8ecee800d0083d18000211312c00462ba1d8000c08006bb01d2808032048c8c0016835dd0002c0800be908e5888004326eb000480808f8d00570081b8d8d250058cceafa801527a690c00660801bd70358a8801c08000672600d0801a720c74001008006110043a4806c0800641005cac806208009551e6220802808000c10d98f0801e080010d073adc802a58da0000320caa5c00160800ad90d437080262c4fdc0064080f847005ebc8008038b9400a2073ec8007e28dc84000c034c4c0004,
  0x221a00026080219702486c800c0806e3300105480480808d410007ac802e026df000426e994c00780800139d423a4800608013f91493d080141fa7e8003a084908100024c802c74f4d40010080149902946c808603b890001c08034910084a880440800ce30ee870802e42a434001a08a61150000a0806464a11800484a6328018c08072e30134d082665a4d1400ee0800a7b0c2bc880d208004cf18360c83c2080015d1254a0801208006a3cf16c480300ae5fc00060468b000820613440032120d88000a0807e4300ce948006080017f3a7b68808c0801b41010db0801206cca4000a436f08000e0606ac00b25dd8d8000e0804505003634801e3cb32000580800313207630800c08009ad352b788012084e30d0002c4802a08003f52249a08018024e100032080030100d0548084047cd400e408001d33f79dc80ea08004cf034568822e080169f03aafc854a,
  0x800035046ac4800657ddb800140811fdd003c4080ac0c44280014023b400082c68ff4003e080195103b140801e19d11c00b20807fc9000d20806803d3f00004080169f0123d880021d88dc00460809cfd00f7f8802c08005ab324f20811e0c95f404c820c3f4009016a2d401920800ffd263e508156080db1100219c800c081e76d0002c48072b35a5800146f7d00000606ed0400181fc7cc002a94c0f00052cfcf5400020804a0303c2d8803608008e9806f3c8054080433700054480a20801eef090f7080249cad380052080003b0b136c805a1118d000084fb14000543a082800300806a4b00af48802a080a0ab001d2c802e0f75a80026083b333000074802a0800bfb002a08801208012df001a9c8162080002b1d698084303422a002de80f744002208002b3012120801a03cc7400060228a0006a08008835e85948096,
  0x6fe200004008018df006a808002080019100940c800a3d4898000c4979700014080092307ec38802446f420004608000e90800259010cbd00740800bcb001d5480100879f0300003c80685c5cb40004080010108002390e62150048080186700585c8018143a24001e0814347000f488042080146b0dd5a4800e08024cb000928802e083e9a700003c802c496354001c03aa7c0048080151f001e6c800601cc5000f20fd07c0016182c40004203f264000c08007799f9e048002080f0d90008e0804c0868767000168805a0ac7c4002a08018b3047d0080500801499036be080100801e9500c9c0803608000a30800107049ced003808006170077548394080f6070055d4855a0b55325000008801c0802ea3002430800604e77400060812bd10000d88036806d24009061935c006e2c1a30002a0801d39000c2c804e081028f000b20807e0812c1d00271c8034cb75dc00140801d4b006464802a08000470632008046,
  0xc4462000220232d4019a0800b5d8ae5d880100bfcb8002c0e4710010608216f7000774826a08007bb27591080080800655012200803a080c25d001c8c8020080116f038d4c80a8081cd4000a0c8da8007e082785700039c80140749bc00400801faf002ba4800c05303400120e6928005008006830431a8802a07795c014201edb0020004db3000cc0a26f800de0814a3500097480ee2108a001280802b2700077080225f379c00140cad6d700000480102013fc000e243518005a61174c002865d0540050080ccd100016c801008176ad00081c80a808200b30004a48050088fb610000ec800c080e027000124801c080924700149480b0080033b059b9c81420800f0d0a578080548cbea8007208019b10951548042080002f0939f0821801b440057c0d6238012c03bb90002808001a38c77e0801e080059321ec1c800808003b900b72c802a,
  0xbfa6400420801139042e3880040802f51000840803e0800335121d8c804c08017a5007d64800802d1840048080015b0278bc80120800f17003d4880104183f8009e0809e530046cc806a0d5fd80056081b9dd000cec85c20bad68002a58fb9c00200adca401aa0934c930000208066080b5af0002e480300803ae5003b0c802a4551a000ee0802065003bf4804808003d7064bcc802c0800dbd01cdec801803694c0016080004908000c5038b81003008001cd080046301956100b4172a880018095f23b000018804e08008e9016b84801408034370046dc800a08002ef021750802634007c00a60800b65003918801206bde4006c3cbc34002c05280400420800281045c4082f80801dc50011d08018084a903000420807408d17d900002880640814c1d0000f08036080091d0053dc803c02a71400120804eaf0226f8807a021154007e08b75090000288082080619d00459c8084225e1c00b00807a9300065c8096,
  0x8000595b1148804408016af020a70800414d07800500b52c8000c22e170000408006cd658578800608006f10083dc80bc12827c008e08000ad36bce884b644f4e400aa08008bf01d3a880780805a1f000ed8801c97faa0001a0800ab50f97648010082104000804f2ec00220bcaa800087d291800a2080044900c6bc80300847d61000104801c080d29d00017480540308940074204214006a0801f0d002e08806c080a29b00111080fc08000ef08128881080801bbf006b8881626b46840020081bcb30011a4800603f0e8001e08054a9000a64800a0836fc500007880628d6c7c0024081495f0003a48036080084100f610801e0801cf90303948006096278005408000bf0505c0841e08001853fc9cc815001f5b4005408007cd00621c8012066a080050080015108702880280a7c8800080801e3d029278802a08020ff00448480540825d3900011c80240801ea101c2148084,
  0x703524000c0800f5301a3c48030158a3c010e080f4a3004398807a09d2c40004080bde300525c800e8494d0007e36c19c0004080100f11648481a0080028d01b67c80ae54ddb0002a080aefd0001f480840aa70400d0081686d000e4c802a08032a70022e080c008003050a5c60822a24c13401cc080dbc7000144803209bd98b00001080160803bad0053ac801e080023905bf68806e08018351bacc480b20801eef001db880ce0807e9d0003948028080cb7100438c806e0826bc70001608024660878001e1100bc003a08001750f2718804a8d1394000a0800fb5001f80803e8d5d640028ca565403c83111dc00ca0800709324f3080240ba79800080b30180028080224b005688806e081e8ad00045480889214d4000e9bb0600040083189b0002a0801a4c468c007c08001a57aed94803e0d6958006a0801e8f02d4ec8176080025902123882ac3547a00034,
  0x385e00036096aec00440204d4000a518a18002408002e7012090803206ab740034089768b00003c801414907400340800e8f00152480120808fad00b310800c141ee8003e080cae50011848088080560f00128480f208012c1001628800cca6c3000062e8d1c001c0f771c003829a32c00cc56300c01c6c8f0e8012208099fb000ea480944e555c0072024cd800507c8bf802b00cd878004829122800a41d54f000721f33c4012403fbf400060800293066198800c0800d210029a0802a0808c39004d048012033af8000802c5d800300806fd30003588054081f0f10000b0803008e6c51000050804808517150000e0800608003cb0ba7f480404b67ec00aa08005110077c0818408008050061f8817c080032b1becc081301c06e001580353b0013c55b4f8010409147c7000010806c08120e90007d8802e,
  0x800a7f0061e08006106d04000e081b4fd00083880060f3cc400060800665092ae0801608002950074dc800c0831a390001bc80600b5cd4012c0801f670010a480686ca1fc009c1bdce40310083899300005480c80802a5f00714480dc0802dd3027edc8042082edff000a5082f00800eb140a3f080520802c2f02ea94806e0801b9d006f1080040801fbb002388800e480a8400300802b550012ac80160800293041d008038034bd0014e08000c1bd419481149ba48c0006080021d0da7c0803607fcbc00540800b5d0d57ec8002774cb800305058f800123969bc003601b9380004080c6eb000750806808003d722dae08010081ed150000c0804a080fcfb00011c80105fa15c00020d3bf8007c0817065000d5080cc1b0ee8005a10edec000e08297d10003088336080361101a41c811e080089f0d3e00823c080571f01919881ce08008ad022d5481cc08130270005ac8074080582d0042f48046,
  0x19e74012a0387a80128555a88006a08002f50560f480d427fdc404a417f14c02a0020c6c000a08001bb028650801a063bfc00340511bc00f001df4c002a0f8c40001263c2340012c72f7800380813e910032d88004080002f0dfc8080180a4670003208019310279dc803411ff34005a08003b900afb0800e080d2c700031c8024bfd34c00607f00e4001e080015da85c5080d008000f108001a5047b51004a083997100005c8096057550001611340c0032108e80001c08001e733f828807e080d48300135c80380809faf0001dc801003366c069e185780003abe917c008008f99b3000014801c0807885000cb4805c0637f401922b655800580800a9f003138806c1323f00042081174f00042c80069c82e0002a080348100048c800c1b8de4001203bcd00050080166d0010108058080001708001371419010030,
  0x80285d00cda4805a0801faf000768802a08ccfb300002480b02aac2401300800d8d001d0482ca4df790005c01fce8013644d1bc015803e29400760800683427f5080140819727000bf88094080041b6f9b40815608029d5001b9c8008395ecc001c080276d0705fc8014266414005a08396df0000b0808208001cf01790480ae083a3730006f080de080025f00dfbc80ae08086210123488086044f24000608322690002e0800608011c3145a6c805402aa04000c04c0cc007008fb0ed000054812808058f1001e44816817ce0403b80808cad000294805c08013c302a22c8052080351d049f08819e1298f400f05a5f1c0018080022326a48c805029603c000a2d271800080800281775808800a080015b0605f4803608005e7017268802c08001856cf0a08006081cc0d0002d48094361194003e677dd00006080025700bd74802208276b30004e080628c563c008e0800107876c00801a,
  0x2b066c007c0800209080025104c5b500ce0afd78030636f8fc017404d85400101d946c00183ccad4003c470844004e08291a1000540802625db54001c19b96c003802354c01fe87db500198339a60000a71c8a400120800175422a4880140812f71001cc080ac11c868009e08009590082dc801608002a56f780080480803acd0329d08038080001f0b9f00802201f6d4004e0803085022f208014de185800a0080016101d328806634a37c024c052be4026aa7b98000623c55fc00a2080013d3682d8803c08039a701b8008040b8ba80003c100638004a08003710c715c80fc12b27c01f60802ce100a5908044c933f8000c0832855000470801608000e50800125016bcd007808000d3018c0c803c080035b9765848050086cfc003608024b500095080ac0f2aa800080800bb7346ad88006080061708dc14801269fe780046,
  0x18deb4005008043cf02701c80060800fe9003200814298ccdc024022d5a4015808089270005cc8034086c97700015c8006080010d2c6e38803252b124001c1489d40020080004303a7b48126080017b6c0b30804c0802afb0007f880623de4840124080266f0007bc80ccc0642c006208749000701c8ed0000e027a54000c0887aab0000dc801604fcb00014082ec6f0001e8860a07b60c00f237b3b0001cd88c8800060806c1900033c801407b6a4001e0eb9e8000ab8878c00360259c8001a0809e5f003b148004080139d2ae934805403d1f400260802185000848802a0b88ec0070080016701ed148024080979300030c80120d43b80056080038f0046e480300802359001a148136080095f00ff6080200b786000d2260d6400a00a4181100000c804e362b20017a029d24003c081e9230004ec803e08003c7006ae88006,
  0x150b1003f2043bbc003408001cdd5951c81fe082ed800680b96a8002408002233423d080187518200094753b88000208232a500007c80c49edfcc001408038330236cc8030085781b000074806408a6f3900006c8048040e84008c81ccac00760b5cc801f83e7d98002602cdbc001e08328bd000190801c08009d9173c8880840800049080015d398eb1006608078bf00024c801e27fc78005c0800593009af0807202e604001e089e6b900007080064f9c94004e03cb78000c0811593000170806401ac8800600803b9b019488800208ba7eb00001c810e027668017a080227306dcf48186080b4130020a880584f73580084225c9000800510500064b80c0800480800d21005c5880f808013ed014698809080bfa8004c08001016cf9f0833610881c00141e69640012b1f63800240a2baf1000010801c6ef2680156,
  0x80635f0006f88010083a94b0002b8801408004a30070a0800c028d980004080015d016b0080081169b000424c9bc4005a03fcf800d6080029501a9c4810408003470266cc803a083d2490000f080028d96ec007025e71400141d2ba40064aa84dc001a3bb028000408017d5001f8080303f40e0001208694e100003c80782d97a4006c0800dfd0100448002080a80b00109080e808012b320172082ee08054404a40810061002814802608000e50b317080640803e810007388006089964d000024801a0b6288000c19477000161a9bec0026031c88003c36f4600066080158f009e4480280801675002e7480060233e8006c2f18a0002a0d9b0c000e2b0c30000656be0400a201f1e000c4039df8003e04c004004001c1340018167dfc001407750c009c0c60dc013e05c1100010,
  0x5e760000a08000ef0631d480aa0800be11e38c8805e06f44400240eb4dc002008001a307934c80b8442494003608007090058688042078954006204cb7000be06a0bc003e080014b00e2e880d608020ab09951c82dc2354c402e2091b415000030800e03533c00100801639003c5481a6080064d193ef8800a080041b008d54801e94c938003043bee80048888678003e02875400704d0964004e0800d8567b09080620801d9f045c7c806c080146b01077480660829d8005408013431a11608006316924001608010f110ddd8802a08006070178bc801a08010930012208018080180700b2f08004080079f0665b8801408009714e0ec0802408004e1133d68809408000c70355b0803808784bb0000208052080766f00038480da29b318000608039290051d4804e0801105001ca0803447b5480056080ede500134c8046080263501284081d608016b5009a9c8474da5da400a2,
  0x8006d90d186c804605f0a0002a080385f0034ec833e08038e1046930800c0808341000ef8806008008410022888048219c680136080018d0729e480de080003d080005906ad4100860e74240016080366d02e248800c126f300020029a100018273e80002e0802ba5004a048056080058f004588801c0800ffd08dfc080ec2e07a800180882031000068805208137a10016bc802c080436901729481a22dfd3800060208d4014608b413900002080d8080010f204310803008009494b1cf0807808019330246e0801e3422ec0168088af790000bc827a08001b101e060800c1c075800ba080904100021c80183ed984000e0fdcb8001e6646f400420803ebf01f17880cc084bffd0001d0800a08012df014c64800608033a10056d08006080029508004c10087b500c651e928008408008712ae4f0804a08e264500002c8010080143b04824c8044ab33040004080103d084dec810a080016f02cf088018082b0db0001788024,
  0x403ecc002a23f220009e082065100008c80040f5b8c001a08005adb863e8801e080364d03ad548096030200011a032a1c000ad4f538001405f650003a0800161106b8480080802acd00e08c8018080ca73001454810c08017f30034bc8014080a6bb001f048034080166d18ba84802a080075708007f7002221000602423400b4216024015e0d39f0037e05086c030a08001b726b860803c080006711b0c8809c0800f0d008550806e06291400040c639c00266629c000041642080080087b28d0000f880780801459000ff8808208015110d9fd4806008062e900026480245a180c00180239dc002a713658000892e5f800100800599005da880a803718800087fe428001808011ab0017f8800a080008b08003050320ad00f051821400060800ec3010d888062428b54001614e3f80032080c09b00107c808468e1a4010cc6d554026c,
  0x800427123384809c8af84c0042091f91500003080d229cc34012ca4c64c0036080019110c9c8809c0803ec9008190802c0ae1a97000008803608039fb0052c4804e028cd001480800bdd039a2080a2cbfa0c0350575b4c005a08001df08001eb00a4090084058e80000c089329b000038806008010c9123c68802208919c30000248060079254000c080034777d60c804808002d70ef5a4818608000a73f4590801219c044003e1b0f70002a05e2bc005a0800b570600f8802408000e321700080ae1ab23400cc12f2fc003c080a2b300816480a006459c01c80800f670055a480a40807489007fc4800608029230007f080c402a37800a808001d300d39882725d3b74001c0802abb056fc480620802ed3009cb8800408008db07df108024080100f023d4880a40812f9b001ba081080800745141710811a7122940102038558001603ed3c00180835e1b000264801e0800be10050408006,
  0x4b8680066080a06100763c801c08047230029ac80207fbeb40190080015d00b40c809e0c70e8001008034d3010c38802a05f6040048068a0c0182456c2000100800517787b008026085a6eb0000f4804c080078d1305548048084886b00012c806e07d9b00244080017b01b0a8808420e6e00056080cf7d00014c803401f7ac000e0800823001f10801e08013c300a1ec801092b9a4004e5fd678005c081930f000140813808018eb00097085520803ec5008be48042b9264800b208fd9c0024080063d004bcc800e08004930201a0802e08013570055d480249098f4001e080002f09d800802a080032b667014801e5b6f500044082f0ed000118800c0bce9001d402c1c800960800a610062fc800c08039af00079c801e089628700003880060802d1f00167c8022112248001ac88e14004c080b6d700041480960802e7f00af2080385c0350012409ae78001e,
  0x2312dc04a608059ff0003c88084489a90007638efbc001e080034708003f50045790006080044f00341480864ee330007208159c1000584804c0a3380300000c80fc08062db001284820635eb10001008000ef9774908030046e30014608d9ac002a01e190003c063308000c115f00003c34d888005201b21c00123174c0004804eb7000bcae7c78000c080025708005ad011661007208332d50000f481420f7ff8002a0edccc006208004ff010d60800c080032b02060880c40803bad031980821c081451f00046880aa07eebc00b453db84009a244ff8003e0800ef90088b4803c02cb6c01b67df04800460800bc377d30c80020807de90009b88030a86278001608132cb002964803c0a851c0032675d00012c0d889800d2084c03f0000d48054039f7c00108cc16c00246e4c540066099470b0000188230,
  0x3cf3a8003804f808009a08007ed62354480420800b15002d00805c0f88780016080100f00204c80060846f390000f0807a08035e702099c805808e7d5500003c80620d60b80010138438002408004c10468c0809614ccc4004a08138730003808132080ba17003a348028080756b00218480dabc99f800cc080015104b3808124080037720e18883740801b230051108024080df2b0011d8803c05cdb0001c0800641003be8801208044bf0004ec806c080102b0a8204802405408401f4080a021000e8c802e08637cd0000f0804e04593c0066080035500c738809008027ef001968801a04dc74003a08009c70c3ae0800e44de5c003c0803eb90010dc80d243df38010601a904003606393000140800d2b00e4b88046bea7cc002408013930ae0e4809c01a7fc003223b6a8000a0803b81002634801408033cb00367480b4080071f184ffc8022088dbe1000030801a11501c001c,
  0x1ea630055810d720000a08497090002348048080059f06942c801e08000495bbb408036072684000608007090ccbe8805008059bd002798801008003730048a8809601b7740062080c1ff0063c88016080101f013c2c8018302c6400960800e27002310803cd8f67800b00934b8005a05bc3400707a0f7c001e420e58007e08036cd02748c801e08002e302cc10800e02186c006c080c2cf0008d4803c0801d750014b4800a343b90000e022004005802afb40006081cf8d000b5880540800ed558b9f08012081675d000fb480180800fef000fcc800607daf000483defc00020080406101b3808022264ce402ea01b3e802a408008239470a0812608014b108c904802427702c00020804ed700e33880a20801517043a0c80d001b62401a6080091d0309388028332418001a08018d7103b1480180916b4002ec23508005c080661d000f708034,
  0x8000532b1f4c803c050604000c080026900b6c4802004628c00cc0800a758ecd3c80400801c2b000b3480380800ed50021148016add108001e080013d02baac803210a798006c0826d05000ce0802a080c28900026c801208003710bb1f8802e0533dc007283479800860812db7000be48024082746d000d7c802a0ccb00002a3fcb9c02ee0834a87000130833c0801f1b00de0880d0423ca8002c097de0001e0805ebb000734802e080024103f3d880181cb0780042080127300b994801e0800139193b7880180800257128b9880120f6324009e0265d800462583b4003e080004f03c8c0c018028c70004019ae50002a0800b650060cc80020aae35700000880120ea1b4000408217bb0001d480ae07a9d000200805d13001e50815c0823dfd0003588010080e61b000d08800e5882bc004008201a90000fc800c080013d080016f016ac500b40373bc00180800e3b13631481be,
  0x3aa54003a073c08004a0cf974006084c2cc00963cda4800040803d9d000d80800e4f631c005a0710b0004209da740126082d6b90008e087f20805c05000b3c81200d433c000a08a048002a080015b04fb6c800c372fcc00301efccc000c080751f009aa480180804c4b01025480480800125022c2c800e080006b0d68688018082a235000058807e087674001c08007cf0032048030084d11700003c8072080378d000cc080063cb694000e0800f29013988802e082ff230001a4800c080035906522c80025a3260003a93593400500815d130012c480120801567013a38801e86ead400720e0138009608013d50b57b4809aadee78012e080008b04ec64821a0804645011ef8837e08060bf0008dc800208000ad1069e8801c08006f1012ba080740802c6902cfc8800a098160d00000c80020800cf100b720800c0800a990023688010a11f1800fe339b0c0148,
  0x1daf000360802a1d00ed24812e649f780004080033507cc80801a088d06500001c80640800cc700156c841a080368b032df083ceb9b7440006a28d58003608005d1003e3c8066080374905e3d08016720bc4001a08001511021f080ac3620b8000e5a5234005e08061e100042080a219b2340018188c9400142780d4006a080098501347080c80b68a0001615ef4c001e0809f23000498808c0817d710009a080824f7f9400566757100036548c2c002803704400600f6864007e44ede8002c3681e0034846a210007c0801c730015a8836e0806fe30014b4805a08017bf0c69f8817e080230b00ce94808a08003cb0295688030080360700091880900831b6b0000a8800c2296e0002c084d753000038801e324be4000407223400420fc900002a0800565029acc804a0800b3f141398801c5cf5200030108d800002,
  0x800199124cb0802a080c0bb00737480322b839800100809ac30026b8800209109b1000014800a0800f29051ae08002090dfc001c08000891adbdc80020800065080013734b461001c152868009673e45c003c080495502556c801e080db3b000168800c080052f0056d0804e02e1940012080015b08002ef01d49100904aecb000b0081052f002330825808000d3015500868a0803d2d0011ec8046080b435004020802640bd0c0034966e94008009da14300001480046a28dc00120808dd3002e80800c0800823018468808a8fb7640024081de19000174802408002950481bc80260802a6b010648801c080112d001a40801408002c51ca6d8800a0800a630165e4800c0800049033d2c802008007db01825c8030080718700029c80580800c2500189c80720c295800080805e69029b788034080052900b940800640716c003008004450a69bc807808021f50022a48104080653900badc802208000b3095fb88002313cb40004080085f001b24801e,
  0x80003b1b2bec800e080013741f3908028087469f000060801a01b734003095be7c00101d9de400fe28cc9001ae38826c003803e78c00c401cac400ea082d41300022881800801d3903f67883180fdf3800060802bfd01c05c80080800a97001c048024116ddc000608d5d3d0000288046080081523625c804a27d80800105a9c18002c02195000a80523c0004e080015b1d0f24816c0892ff30000548006221dc0003e080028d01757c805a2f1cb0008426d4b8019001ac28001808006f1002d48806e0af1840052084bdcd0000788012080b663000594801a0806e330003e0802808002dd007d1080080802573027680815c0a2418017401dd2000420802a8904e8ec80460802f090048f0808472175800a841a588016a08ebe3500001481f80800067080008905bbad036007870c000a026220000cca8078003605e4dc0006,
  0x794dc002a69a17000120ba93c005a0e8968002a033e1c003008098dd003b4c800e080650b0069f88042080195b17375c802255b06002900535c002f217688c000e1cfdc000640f4338001e13aae400140802c93001dfc805e5805d80006080049302e0bc80561cdf20006c08023bf0a63e88064080f821006000814008d08001fc080b99300034880121964c4001e34a898006e03ca6c001e01def0000a3b4c6c007e0800071080019909690100a8535d70003808010a3021a408048080491f001450801608001bb0aa25c806e02688801660cdb54005c083e951000194802e080008908000e5023839002a08000f10420cc80de0806e3b000738801a080071f005a2c82140800b2d00a08c813a08000e91fa828801e08001bb00e1ac800405a7d4005c0803707000a3c802808006dfd73124800c1078bc00140805beb00b0448028080067901a2a480c0,
  0x837d8f000180800e907754002408bc9c0034080078b004c2c804e0384a80084080260f004bf08032080005308000df074195003608051230046c0803c0800dc7002df8807808002e7005278807202ef9c001608183bb000528800e02854c005402a7dc0024174c3400721e10d80066080033b080035b02989d00ae08001a502a370811208017f30011348002024b0800a00520f8002c0fbe1002ee08022a3023e5480880f58d4001283fa60002a0800745001f2c807232a948003638132400204aec3c0018080025700c6bc816227185800a2250724004001a0dc00e608008cb004d9881980806b27000968808a2b087c000408027b30cd344801e44f0d000304c0a70002605431c000a1c0a70000c03d12800120e05ec001808dc61f00005480060835d7f0007088012080003d123b34807a9a6fa0008208086ef002f1c803c,
  0x80010d0c9180806214d2740036080240b007bd0808204faf400420b944801c449804002380c8c70003e55510400483572d400240800c95087ac4802801a04c001e53f190000c080c07f002b988036c361a4000611d5a00120080cb590055e0800e0803161005e84803425976401a01120240168081b9f70001cc802208389630000d8800e0801dc500a7148052080079f0c24488018775188003c0832119000120803c02101800260f9c1c004e080058f01b08080be08178a30010a4800e081824d000298804e2e0994004608005b30405c08024bbac580282080497300038483f008006ad008d0c802c02fe4c004608b75d500003080980824767000080809605773c002e080eab9003b8880de0800f25001224807e08007e101bfc0807a1ee63c001e08024170066d0803a3ef004000e3e7b80002402ab7800a20808e7f0071fc803a,
  0xde6c0001441511800661d7ddc00f6081bf910012e0849e08007570031248016080064900523883f0873e58000e48afcc000a0822967000e58804e0800a63029b14807a531fb8001e08000b308001cd0bbe7500100fd5fc001208015670049c8806008004e100df088018b3b6f80020081a25b0000c8801e08002bdcf9f7c800a0818af9000348800c250740000209c751300001c8088081b54d000744806c08000df05583c803eb94bc800f008000a70318f88018080364d000aa8803a0805c7d029904800c11883c0042082545100007880300803b030004c8800642dadc00264f8b0000e205b65c002cbf4f1c000c080abf1001ae48010546a8c0036080425301c44080ba05bf2c01880800c417df86c80dc08004c70037ec8276080059308005ad0068b9001a080fd19000bb48010066dec00e0080065301d4bc801008002e72eb69c80c208b7f350000208048082e52f000050801808019b50141208010,
  0x80ad0500123c80568d69c800c6080033b0044cc80580802b7b02cde483b408009a901c1348018094085500002480b008004c7b9b82c80ca08000fb023820802c080238300d53880220aa10c001a0800f0b009f50801e8561bc006408000b3016af480904dcff4005408112b70002c480260803103003d1880660d3e2c0010081d140014087cb6b00005c8006080258102a80880d80800a6728f3e880040801f4905112080080804121000cb0808408000fb6995a88046083a0fd00017485b8080146b004dc48354080027715a644804424b69c003c080135704bb8c802ea79088002608a0fab00001c803a037b18004a61996c002402c894002808024b500ce7c80300809e8700b634800c08069c500459c804408037ab0299fc803cababac006001c54c00188e1a440064097fbc00020fac580016d8ba2400025b802800588de7d800aa0803e57008bcc8024081b6010007f48016,
  0x83f5800424ae554001a08bc56d0000208006080049d04bd3480ca1f53c0003e5e769c004e01d13800580279480062080085d00a96c80a6083a4f500055880920800af3006a04804e294748006a08003f505f7b484ec0801e2f000b34813208001b74a602880147508f000221bb064004a1e7b8800280379f800020800eb10029cc805a080103d01063080280459c000a4674308004e37546400460d5870001a9d59c400520800e210febc8811a080189d0d6644812e0703d8006abece54013e0317880104dd7350008ec91404001403cfdc00486b3a2c009608058ff0040d08006080ecc9000a0c806a0829cab0007b08024304b48001e0800ab54cc3a4800e60c5900036080179b00167c80e20ecb2000ea0456fc017408755db0000b4800208000e508000f1045fa1007e080092f77cb24801e080030100ec08800a,
  0xf521400500809e2d00b90c80a2135d30000c09d9ddd0000088042080102b06115480600eb24c007e081d72f000fc88064080080f03cff0813a084b72d0001fc809405ccf4002008011d70bae5481c008055e70153fc82e408013913bdfec801ca75314001256cfd000920832191000994801c080092576b17480b6056558004c037b90004e102594001e080ac390059b8800208067ab0002bc804845c64c020e0800a7f002598803816b9880004080011507803080180810f37000d80805a07e69c00260800301056180802a38668c00d22abab80136314b5c00800c443c0016080043f0751508026d60fc403d81903040184080008924ee14802a49fd28005a09cdf4100000c80380800c2f26f3cc80403d4454000e27d8e800162147c4001209685800a2029f7c000c08172f10008648080070bd40030080df4b00043c809a,
  0xbc9ef80006080010708001c9072b6500080800a1f0090dc80100802c4100660c80300800269042ef4801a9d778800461ccd7c00240805bf100540c802489a8dc00080802267005f0c803c082a08b000994800c08001df04225c8034a9850400b408029f3001dac804206a75800241dcd90005659905c00660db298000a6799ec008008c6bc3000014801e17838800049dd9a0000808030ef0014b080060806b8700073c807e084da0b00008882e20809df100043c815627e1c8029e09704402720377f800940801021001e30805a0800f4300383480060800269016770802c055148000a080144506b64c80062a02e80060080003d080022d0b72290054353910001433b16800183296d800400aefa8004240593c001a08008bf001ba08060080229f003b6080660222dc00580803e050039e480965b43e800c0126048010a0876f3300004c8028,
  0xa7c2c8009c081707b0005a080300811c3f000cc080360802ecd025a3480140802185029c14805208002ef080044f009cd901802b98a8020a080c13700030c822802483400c60802f830227b881b00803e2f001b18800828bba8012604d414009609acd000060b4f6400488fe17400101879ec002a0f9f60001e080046906093c80020c01a0000c139528007e02addc001e084ad6100005080366b0c6c004c4e753c002c0867e8300020c829e4b361800500869c800786a6228017a08000b515d724811e08001c908001d30af7b9003c08047dd000e408090038ee00062071fd4000408075890004a48018ad4a2c001408003730071448006080083f2980d0802e080004305d3cc800807cdfc005e080266500220880140800f2500266080700802197013140800839397000120ab6bc026e08020c30344d085663cf98c00220e27a00024,
  0x800e2101a61883c6655d74026a8eb298005a028544000a08005d1007320800e2f47f400420807741003f4080520fb2d4001807b9fc00300509940030080098900378c8078c5d4ec000c0821905000b3480120241800026081b17900041c802e1dc118004208000bf08000f1092acd001eca5dc8000c08012410ebb008002254834003a0803139000b28804282833c0072080a04f00d1a080203600a000100801565038f40802a080008308001390987cd000608000c753a4e08018081d18f00009080da2f597c001c0800067025434831a0447d0058208bd01d00007c800c4bb474002409289c00ac1843740096037cc80062082bd7d0000648022080010d01f6e0800e1addcc003408005ab044304800e080003d0899808004051b28001a0ea5bc0040080467f0211a48056067498001c3c2a60001e082f207000594806208003730ec8608004,
  0x135c68001c0805ad30139e08024080fabb001c68801e0803491004f1480129c472800380807e0100bb88802408008a53b834082680800133ce1d50805408002b3080037701bf19014608012cd0ccbb4800414eb24001a080125f012200802208000c1080010702262d00501e997c002e0c4a40003c0803a5b0223f883320800449108d0c8118055bb4019a10c7800034a99ea80020080a90700ab08801e0828fc7000094802e882540001a038e54004234622800ca0a83a3300000c80480800e7100780c837a5144f0001e084b55d00040c800a080281f00a1a0803008000e3080030108724100620d6c54010e0800ce3466ea0810857d9900064082bb910003d880f6080018d080026b09b8d5001e797160002680ef5400b80800f290609cc8012c8af0000aa169c8400960800557003980801c08021a109a668801e080032b080038b0046ed00920814035000c688006194eac006608043270087d0806aa8acec001a,
  0x76a1c8010e536c840082080035f3469688092080011903578c801e08003d7085a48802820cbc800860800dfd003cac8054082b1c0004205d940024080071f3a1b5c803608006df0024788038045b180088d9ea0800ae080214f0024b480360801c330eec80807a08044ab000dc4803a08045bb04d65881322d303c007225ec900308106f40024a0804a3901e2c4807810e5f4008072df54003c0242540034080083f0032348044080a17d00cc44802a08335210000808010910aa000680802905008ad0802808011a5004a4080680802063002750802a080025908002950369ad001208a12800a0088e9e70000d8801a0678c400d81f749400dc0800761004e8480200803749006314804c58cf2c00660856c71000078801208340c011a0818b530010e0835a03cf5402ea089d73b0000f88018080490d002f988018080139303f668801208016eb0040248012026e70000c,
  0x825b3100077c80660801933018cd0808801f86000a2080015b08001eb023905001e08b260000c0808131003618800808035710046b8801208041ef05062c803c0800ac100439480cc08004c10b85bc82580937df5000034811e0800c61630c18804e08002d708003cb01a8bd004a04b4b8001c0801471002fd0800208023f909a42c800a8d8d78003e0802ccb08f63c82c20857fc700025881d008006fd011d08800a08266f5000d2c80260811ca50015c88028080005308004d5030be9012208000ef033c14801e080010101a918801208098e300035c80040ea8dc0008084c60900004c80b20811cb30003488072408dec00da08000bf08002ab0b2e11002e221bbc000c117894000e08000a701790080ba15b83c005e080042713c350803208000f10788cc80940800e5900a9a480c6080014b4993c8801e12582c02240fb9cc017e64b888013e08abac007a0802f6f00075881fc08026ad00411080140edab8005a5135bc0006080008b1b5ea880f0,
  0x7e73400ee2444d000d80800fef00f7e0802c0b5118000a07f944000205f2d0007c08026cb0020288060080003d0589f8803c0800d4f0102c0806c037248002c083008f0005b08012081b7d90007e4803651b0000220792e4001e006d8000122080153700190c8010d27014007408005cf00670c80120a0476300001080baa42394002e08000535a12c080c0080011508001e703eac100300804f3f0259e08032080bd6100166c8090051f74004208018c106560880721e826c00120800fa30061f08024080076d047ae880660800443026f0c803a080036d00649880ec0804e950062f080280db72000440801597000f8880b2117f24028e080011b175e7882762e341c01be01c25000300800e27001a3080100802f75000b7080080886149000020802a080c1970001c480400a34dc000e1494d000420808df7008e0c80160800191080048102d781000c08784af000048807a08727010000bc815c,
  0x80048b102314802a225d30007ca747c800620800a977edbd480a80e1ab403960b5d75d00000880420887ef900001c80a60801021090678804808004a3085ff880267ac7f400cc0800f290d4d0480f4080028d038664801e1ae77000360802be7000c9c8056c40ad8002e090924001e0844833000060815e081d081000964801008b3f3b0000b4806e030ae80052080b4dd001d7c80320800c9d0108e080349b4f48005a0811e3d00015c802415e2440030080024b080029500b5d5000c0931d1700003c802c080c091001d4480360d7d800318080120d32f0f0834077dff002242e533800042e1280000808003f1008f3080e20803eef000e7c802a080657d0008e8800e08778db0000a4800408009071cf22480200a1de2b0000148034080048100411c800c08065ff002ba4804419c264002e41ab70004808007c93b9700804416355800700800fd93cac08816a08c21d900001c80129a3ee0005a,
  0x800f5b4d96c8808a081b5e100024480ac05a02400300800bb9006c84806e08000c5101f80801c8fbbd8001e0800b11001fec80182e3cbc001e08000fb0d6aa0802a38d8c40036080376104356080eca7e048001c0800445070770800c1318c800380827d8b00048880040804b0d00c840801e035a54006e5c53d8001e081082f00137c80186e8cac000a5a5508000e0827d970001fc804608003ad1e2a0081aa118ddc03fc0801655008634809208024a1000a708148080958f00030082400804465008880807e080043f00bab4803c23e05c003206c2d8004608013eb00b31c800640b2d00002080024b0a08dc80160800a6f4948e080aa041804002408002f5030854803c080023301eeec802a0801307265478803c08001df01190080280801039033c9080020b571400540802b8d000f0480cc1bb9a4014a080299b00966880a008028df000f48800c0f6a8000f00802335000660800e,
  0x953c1f000018800e085794700004c802e0cb5b000622b007c003a0805ed90033188072186e1c002c093a240046080040f017cd080240800e4b0011b8803608469e100006c80566218f000420800a67001f7c80120805e0d012c588022080220f05afcc809e1f6af8037803330802b210d4a4014a03e3c000ae08008210085e480300802d9d00481c80702f82b400140800779002dc4813e0801c4f021e80800408005997390088018080011b037008802a0714e40020081423d003404802829148c002a0800685047cd0805008031db015490804603b3ac0006082285500142880a2030654000c081fbd30004a480129af4580012080385f02171481100800d03020794802e0cf4080018080090701ca2880a808001e7016d2880a4175a50004c080007f027c18805a0802f450016bc8080080715f000254800408011271afcc4806c08002231d2be481f4d07f14006c14d8ec046e,
  0x2ee7401501c298c057c080015b01a72c82f408006df08f7ac8058926754002408000c71189a4801e080018d167bf8805605353c001c08011c5066804804e080080500bdd88018080154100ef28800808030c704bba88096268184002e0824a2d0002a0800c184278005c08f8d0002e07986c003e88f798004e08025ab01dbf480340cd08c0026126de8002a080116f001c84800c2d8d74002ead0a60008608075f500d0b480280804faf00192c803c080de610017f480c8080263f001154803a080774b0035e880de01a6dc006e032c50012a0800359058c8c806840bb6c01508d59b400464930e00012080ba7f00018c803c5f514c00063b0d1801dc080ed95000640823408373370000988312080030104b76c802a0800a57002ce0806c08003c702b688801c3c95d000480801645003840802a5cac84002408003f5030f548018080394100816c8066,
  0x8006a10c216c852e0b4648002008f908002a03a2d4003a08000d3114540800808005d10347508070080099b00177080141a880800180e130800184fdf7800880800be1001878803c08021f10086408018080007105e050c0427b945c00122b1dd8003e080435703aaa480780a7854000a080002508fbc8801a49028c002a08000df33a7e080a0083a96900006080324c1cd4014808696bf00003c84dc080057702ff2c80780801181001c648082080007f1e0480804a0805fc5000634807009c39c0036080006b08000ad023a61002c0819ff70000b8804c07011000545139d800cc0609900006080006d08003f106441d002c0359d4002e0800eb15849d0800c0afcf8002608040b10003bc805a0800355007ee8805439d630002401a07800060772ac005401d82400a008000c1080039704dbbd00022f43b000220bcf64001a26b2b8003408041ef005c70801a,
  0x9f3be5000018801a0803e0f01ff54823418ea640022080013d015c188414412e3001560800b8d0294e480a808002ab05135480d8094275f00000c8020080027702579c80300bac8c00160800269115f088020103a08002a08010c1000f1c8054b8db94000a089858700001880680245d8000606b2840022148a2800121331ac00263e4358000a29b5fc0006070a28016207e54c016a08008ad253000820a08003b917235481a408059ed0139e481d408025d90a819c80a228abe8003a080038f7ca75480262747a8005e08008e15b4f7c809c8d95ac002a01d1f00012080223107ccec805608c55e10000208004083c7270001c8801e080042702b44c8006038bb00078045ae000080898d0001c080018d01a1a8802008004ff004dd880100802beb000df8802408003f1043110800e080247d0046ac801607a058009028cb7800c20b0c740310,
  0x682a8000e4022b28022e344d2c01b0080169700422c801c0802bfd002664802a080298f04be10808405c748002a080be5b0003cc805008028670018bc800a58da600012080023b01497c802a20b0680008047288002e082f87f000054802c01c424008e0e9f5800180827dab0001f8806e0802b6d01d194813c08001a503141c81b201f0600070031ec0008c87e128000a11862c004e0800aab00a5488078080529d000fd8840a1a25f4003c08003a102710c802e6c3420010e080007108002690faa05005053cf6c00464141680066024cfc000e0801877012830801004b4b00002080161501cdbc802a3a22d800183c91a800226e406c00840af4640006ce51d00008332ea0003c081de1f000458806029ffc8001c08004c700ae90808c8a77c800c608050fb000424800408073ab0009cc8024c8751c0072,
  0x802eeb000dbc803604d56800320355cc001e6762c8003c02a1d000520893c410000b4802c62138c00060802ddf000f28808208001af03dd4c801245c5a000180812dd500111080260895e690000dc80540803daf00b8948004080040f003d5c80c2097f30f0000108048080032b0f2c2080c66ac42c02c408001e702f6fc8012080f8ab0003b8805a083bacd00007c80280806d270046a480060800347043d5880080800851602768803008002a501d1288064080006b0cbca08002080075100605c80880947dfd00000c80900804625000f6c80ba080bafd00832882a0639048006c08023590abc6080de37cfbc003609adb1500001880240803ab7003930805008006bb22d21081cc07a32800da020764009ac1095000b008000e55e9c70800601c1cc006c20e33400160810693000f60809e0816fc700016c8012080002b08000f11667010018080062b2f3dd0801008015cd01527080020c6104006c161b9c002a,
  0x8001fd409274805e08022870113d0801a0801b83005284801037abec0012077208004808070ed000a68809c07b1b00030084ab000200800065a3e490801629eb6c00266abff804f88d701800d8080283d0054e8806a0906cdb000024802408000a3047d9c8014d85c5c00180806cb301a53482f403b4d40048080040f05469480820804e37000d688012088bc0300003c803e024f28000a03bcc400145e898c000608001df00fac08022080085f00705c8008080007f08001cd03b09d008205ef38002a0801bd103167480120802f51002a30802a38e374000c0800cb5820ecc80b40800617027ce480301a59bc012e0814093000ee0811e03aa3401e20800f070c8a208010100000dca59c080b408014e71a87e8800e0801f9d000c74802e3d30e0000294802c00400803b81004314801208003a9009828806082dce8002a10000ad029bbc81021bc96003840249d80042,
  0x801a93027b348092341ef001f80803509036260855e08001f308007270091c500100471fc00660800683094f98801e6b7c5400ae0801a8900b3a0801e074ebc0038c806cc00461ff6f80008080110b0013e8802e080076d9d110c8024c0696c006e6ba32800120800b8d003f1c804c02f7e4004a080011b03c548804208007450043fc80220800233096e408054080008308000971617d9001208c8b1500003c804e01a2c8000e01f8640082080093500979880481148e8001a09f1b4000a08000b508002cf014be100180808c1d005490805a5fa594000891b61400fc04d20c00a0971424010808570d300009c8474083cc9b000084833e1a7440002a262e74000a0800a7b00a2a8800c0801ad7087840804408d0c13000028803c125d40000c080adc3005908805a202d1400060858e80024066020004202425c0054dc74ec004e1d82c80006,
  0x80092ba26b708048a924200024080006708000a355c969000c08000e501e48080240800185080031d00a5d9001a080977f0019f4804c080602f00279c800808003cb081104802808584a5000144801a08005d5008768806408005e700bd9082661e4b04001e0807d030002c8807e0404bc004208072b30066f8801e080953500871480b4a00b7c04ea080bde300051080180802eb70094e08030366780002a080689f01232480aa9b400800580808a49000528806c23cd30002008032ad004510801804d0e000120807207004a548016047790028808002ef85158081ec01e2b8004204ac04000e080012502e32880302b70d8001c032cd0007a08049ab0148dc803a08044ad03bda880f884f7e80004080135700213080080800133a8f700809408db955000018801a082f303000a4c800608357b30000c8801e60377c002a0a00a8001c080002b538d10c044087f4ff000058804208002ef0319e4813e08068bd001dc8806a,
  0x1f74d8001a049e4c0072080606500134080ae14ea2c00d0081222700030c813a3f80f000060800053078f14800408073f3005cc48006080240b0928b080a20628ec002608213e30000a0810c0800f0d04b108801a080457f003514800a263640002cb4aee8005a0811ef30003ec81d80f155400ea1a283000f608012cd3596ac817a0800b65035550819e1d870402300810979000214802a86b6600072d3456c00700800b8d02b494803c08001c1080062300bc350018080d5c70002dc803c3d72bc00080b288c000a054ac8003e1c4c14001e088160019e08008a5001a148036080357d05d478806c080152900fe60802a0490cc000a8b69c8002401e8d00006081d4730011f4801a082910017a0801c8113d4dc82149e6a9c045e0c7d480084080055106ec30800a0802e7f052f44800ccd0cec00060843f07000198800c41eb000048,
  0x8013af00a850800c4f1ac800281000011080009d446bc9003201c5ac00040800a970155ac800806e66c001c080c68500074480540800ed5002064803808000c704784c802808004ff0044ac804e080017b08006070196b100201570700022080ca7f0062648024080010d08002cf05e075001e0fa7580078080da590001688066087e043000054800c080125f0b042480140d223c000608229630000a080e408442e500026880fa080550d00123c804a080156b00caf081900800337004cb0806208006ad05d7dc828e08003a1004c308076080006b0cdf4480480862d2b0000fc8006080091d013a88801208006d314efbc8002080038f004e2080483ed2f000109eca90004208ae46700002480061a9460010408061cd005b18801c09a020003e0800d6905cfbc804008008ef00761480c20818fd700026080cc08009a30fd7f88186080d343000124838e0842f01000060804e0828715000384802aa1b1100038061400002e08017950014ac80fe0813369000ad88028,
  0x81aa710003e8803c0af3700028080011508001910b05e100123ae144006e0f81a0007802857000880800a7b0ace6080901389c0009c0805747019ab881f2440c0400b0124924021679fb68002a08946b100004c80e20800137080014b07f081000e0800e9b015aac801008b8a2f00003c80140808b0900062c805a080076d01812880e8080a0750002b8814608005db186284821408000df010be4801e01f51800302bf9c800205aa3e800700800b1b05d79880620780140012440cc00036080e6b7003fec80e4080293f001f5480be2f4bd000180f9120011c97ccb8001008001991583288024292d4000120801615054b7c800c21df2c0014971c24003408018c1001ddc802a08004070056a0801a2c57540084c6227c000c0bed9c10000048004080296f002964801a0982b3700001080c408009f70e3328811002b5c803d608132b5001f74811c0801ead061f84841a,
  0x5c20c400460802a4f04a10080268ccd04003c75f16c0028c0a77c00204680ac003603f440001202ec9402ce0800377047b80803e086dd400120e75e0041e78ad7c004e0800515011bf8800208cd36d00005c800408035e70020dc80960215d0003c0800e09010a28801802296800507fd108000c08002590e8ab080360804b7702e804807e081196b0007188072a029bc0046080008903a3388006591714001a09b4380016082467f000414800607a820007e10ac7c00680801a4d000a048004c8be9c005694ebe000469c2ea404ee05fc08013e08000c708004d501c9f543940807883001ee48042a1f4f0000c08000f1080018d012559001415e330002a0813a17000dc480180800dd5007c54801608000c503eee0804808006652c5c508030080166f0231908018052b00001a080094d133b348072080144503299880100803b450005288050,
  0x56244009608016f90330608282718b54024c49011c01561081f8001408146e90001308010062610004e08003d110cf8c8038082715d000f4c800a0800209080037300813100800c9a3000420800f4f06503c800c0807e2f00053c800c0c5fea5000004803a080049d00aa28806203a18c0066080150b004df880643c6090004808079070112e080081ec0d0003608065e300043c80363b17480084074ef00048023860002a0804283003dc480a8947aac005a0ed2f801c0080002508003fb1f1059002a080fdb700618c842cb02e6c00140800e3506f11c802a08002394b9620800a081669f0002c4807e1de770001808016b51e67e0804408086d1000d4880300804643008348803c08000830800137040cc1007815f1100046787e0c004a0302b0006a0836ac001a0c2ed8005a187574000408021dd000f9c8038080148d34621c805403d49c022c0800fad0075848038,
  0x8022f7125d90804e08121430003cc801874db7c008a0804243001950814001c610003c080fe4b000e38826a08096a900040481a806233400980e8e6400645b875c003c772704006208007f70022a0807e08014b700118c80240807c730026248006121d3000340804813001368803814c5e8005e077e74001237bb58001809f9d800a808008bf0b72e88002080d0a300012480c608000fb01553880e8080134f02fdd881080983287000018825808005293b74f883e4075f90000811e5a0003008000b30c1c00805808b658b00003080cc03dd5800261cdd4c00341a3b2c000c080010d08001df00e6ad002c03c2cc0016080b21300886880e6080062314675c802a08197cf000f38801e098e84004e085a39100005080360a4ddc0018080043f2b628c800608004a9005008803a08002390080f48044080040f3abde480ac15f2c400740308fc0034100003d27b33481ec,
  0x800a9f002d788030d5dfc80252055b840020044eac0028a89e64006c10626c00200801dd7002aa4802221a338000e08056d50019fc802a315568000608fa5c00b438a9dc014e02395802a20203ec01cc080021d009c6c8032080166f1047c880ac0803367052170801e0d9b840002ce9d50003c4a2718001e0800ce30223c4805a6f9458001c4541100068080b62f0035e0801008010fd03f48080446d44b8000a5897ac000608018b9020fb88006083df370000b480e0d39d6c02f2080d5b9000378802008001eb010bf8801808003a900bb488010080fd670026e8800c080006d1ff080804e4fff7401220803dbb0064a081080801867008f30801c0803d79002778800c3abe40001408002e300eb58802e0803325058b9c80c008012410187448104720c4c01c882a13400720802c7703604080281b2490001e0a280e300000c8012,
  0x80045506fac0801e039f340034080dcdf0039848006020a3000800800685002270803608212a100007c801c080c2ff004b3c808c080637d00b93c80460800265007698808035dc6801960e9094010a0807ed300066881d408010210020e0801608059030058d4826005d964004008210f10000cc80240801625020f4c800e081048d001ff0800a0801da500096c805c077d1400300808ef700a7d48210080125f0018c480220800cbb041400804e080178d04a094802408003b900a9a4807e08004930070e08128080009562d8b0807008001c10783308080080080f0027b0803406b6b80012080148d0877bc800c1e075c00320800509003538802408004a9041a2080100394800036080312d0768b48042026a3003088b9e8000dc0804a8f014988802c080d45f000a3080c6521a94006a704910001a0cd5bfb0000048058082b71700077480d408000d3030cec800a08013490018f080fe080819d0136fc800c0688e40082,
  0x8007456118e480040801387000dbc80300800ed500b34c802a278f700030080014b031bf0805c08054d1000e0880e20aaae4001401a1ac001e0807f3d000590807e0800209080044500acad0006aa840800ca0974f3700002480300802bf3004fec8018087b64002408000df01d3948066080118100d7d08026021df40168078884005408018eb011dac80a80a09840088080062f333fb482349dd3c40660065b5c000803f724005a080013908002830a1561000a08027730237548002a28638005808005a7d198c88020875818004263bb5400546afae400420800c8901e5788012080236b02b52c8004080df3700054c805c09814c0024878cb4002a0800a490027b8807608039bf006c84800e27f8e00006080bc230001548022080c99d002970803810000970461e0800c02dc98001e4b7cfc00460802e57032ac0800c0800eed002028801a08a24d9000064810c080017f773b2c800e,
  0x90564008c0817fcb0001fc800c75457c0004080052f032b44806e08003f19f3398808a08015171cd4a480162139d800c60800abd29dfb4833c080223902987481b2082b375000070826a082145100016480240801f01004e44800408001c108001f70975e5001408728c004218398000d612e13c003208b5b0b000070810c08001eb02acd8800e318a0c001c76a0c4005c080d45900550c808803deb4001402d3d4000c18d85c009c0800a6f051fdc80825affc000243bf3e8001208079d90075cc806008000890217ec803208003f5006730809a06b7cc0026080194501b17080180800871033880813608046df0014ac85ea1315c0005417f858001c0802329000960806e83f0a400647835ac0008080bd17000fc4800486c40c0012080002508000a7067981002c04664800220801a7d18c96c803e84c7b8009408932770000c0809208695770001648006080933d0009108012,
  0x8000d30c9424802e08003a908518880505b88a80072417e1403a208000c7013db0811e080008b080026502522503200898640012551c30001608016c300236480080800dbd010d0c800c363e2c001608016cf25e8d0807a0813b89003dac800a0802dd3000fd8801a0ea2a400dc080080f0496ec81e20800b2903a2b880100942d8002a08002590131dc800c0a5d9c300000c809e0800257018d30803408005c98e552880f0080cf9b0034688026080010702cf24803a080042d00ca3880500803413005d5880060800851041ccc8030080386500097c801608024850021908068549f8000060c6cec00b252851000783b4420015e08001df0096a484c617029802b808003ad050e38808401a8e00008080040f004d30800a081c4390019148008bb06e40010080033707569c8008080023b009f34805a080a60300dc88808408053470038c080100ea0600008550b50003c0803e0f011df88024080635f015cd08022,
  0x815f3500195c8002080010764e56080580d61d0004a01abc4003adb5268004808c5491000018805008001fd0800257026759004608000893e08ec805a79b1c8008a2c9214005c180d6403f008003d1088c3480120800b990c9f58801672aac4004a08a30690000388006c85d5c0058080568900087c801808037a9013b0c80924c0a0800520831e0b00099c8032021d900018043a600004080045d18a698801a0807a230001fc805804629c000c312384006e055e40013e0a5ed40024080160f000d7c80060839ae50000b08024080a11b000ed880160800f432a063c807e0800061080008b083e81000e080136d19e8d4801e08012fd0511e8808a0801cf3001acc80b208115eb0001b08138080758900b7c0802a080028105a36c80020a2997500000880181cfd38004c443fa000300800151080022304af41001e080ebdf00162c8002152d8000060800359004844804008267c500024c804a09261270000208006,
  0x802ba50071848126020ab000a608007e1014d0c81e81dec04009c0800cbb25d314803a0295f802d2080cdbb0001248076a73ad8016825da48004e08001df0a5dd480540805567001b5480920801c45002c608076166f8c009602f898004a08005d5006424801c4db5840062321668001008019c7000a0880740879265000050809a07f08c001e080009719404082940801ebb03f0a880142f381000304c5710003a0800b6f09cc84802608012790231d0802a278ddc00760800fb35c3d9080a4032c98001209595b100001480d00800283080065b0058ed00388731dc0088084007f0000b48012080002b0b59e080a4033cf800100800b4713e498808c0801cc904ca2080365538ac034008005090062dc81324998f00014080134f00a618800c025630002aa6cbd400367796300054080f2b1000128800a095e08900000c802a080009504e6008068c7c6900046,
  0x2f2458002629db8c006608687000240800bdd206198800a0c60b40018071ff4004e15187800181ff038000e0800c5f00311c80660803571005c30800c038ae8000c080004706dde0811407c2b80016024564000c08010690ed1a48026021118004e08000a701d77c800401e80400121c6f20003e080a53b000344800a3d5c9000540818a910002b880201c6da804442312e0039a01ade400420801541048648801408011fb114a40801c08006dfbf9b0880c0080092b01d9e8803c7c1eb00044105f58000a080b65700063c802c0b000c000c50de2c0082aa160000300256e00008760cf000160805c4d00066c800c08013570067a48008080a93900020c8034080975d001014803065376c0006080364d0007c880f213c6e4000a0801df5001b30808c08000d3080016f11f5a900300805c6f00128880520833145000474808c,
  0x8008e9009610824c06c9f80126029adc006c080315d038a5c8064080813b0001d480120802c0f048828801e0804b070124bc800c083d097000324806c08bd1c002a04fcc800382fb028000c086b2c70001408058080046303e19080d2080060d0a0a34806e01e4d000100800df3003330803c02c0e8004e0a6d5dd00000c80b0331e4c01b008000fb027434845006545c00ea0a2f3800e243be64001e08000650545288008080184d0069f880760b3844004418155c001809b9a40024080034702257c805e0802807005fd08042044634001415148c00900825363000094809405ed94004a037dc80022128d3c00540ed4740042037038019e06f36c0686bd611000160800f59004f44807e0800f6704f128802c049330009c080a5e9008908800a08000fb00e9348080080127107708c802e0b94a8002c080cc230078b08004,
  0x80325d04ed4080340800ae7395c5880200804fa5000928804cdb4980000ca22868001a057e44007c080413f004284800601d550000c041d4800987d8dc800fc0800419003710808208098830080c481be08000b3028e1080700823693000930803e08081af00138484920800dc97e811080044f8df8000208029870a6cfc80220802e250281a080363554ac00729528f0005a0804c57002de480060802197004d10805a2c6f04001e74556000140a98ef1000008805e080151107e26480ec26617401c20800761007720800c0bcae800b21fc0a40072080006b048900800807ffd000340801871001e48806ec43aa40010080739f0009e480063bb98000540802ce9033318803c080134f0024608036bcdc3c001e0800295008d48803c08001bb2a1440808a08000ad021084801808004494c63ec801a0804a87000ed8801216b8240052100000d47c700815e08003fd0e3cec802a,
  0x8075a1006478803001feb8002a21a9e400340800101386c94800808005bf005c6c8012021218002201cd4c003e09c3ebf000008804008062170033a8803cb7beb0000208017ff0039948118080c70d0039e484fe11fd60003658d514009208053ab02d07083600838cfb0006108024080177b00114880220802bf9004b6c80420f5400001e0800185080040f00af75000e080017b080073700f8390060081352b0001e880240863e0002e08001f70291e4803619c188001a0803fad004bdc803c0801505000c94805816df3400720800049428f58808a133bfc00721711e00036096d8c100000c802a16e720013e0803fe9001164801a087f5bb000110873809377f1000040804e0800fd3034e7c8058080006d1a57dc8006a39c080044080010708004a301fc610076809b5c00200850f530001fc802a082839f0002e0803c08e21c900003880301be4080094080017f1c3fe0800e080025701a9cc803c196ab40006,
  0x80065b00cb0880100801381006d38805008063f5004ee8850408cce0013208003ad00481c805e080005902f040800610d844003066828c001a038f6000780804df9000bf080100800c61017250803c08007c30039a8802cda83c000640801bd110057880300800bdd0032b8801e050dcc00500800283024ac4806ac7f0c80014080481300074080220804bd9003ec4803c0803b45000f9c804e080013703ef5880900288a80054080165500b760800627b40c002419053c00aa080078d2a1e0880340825caf00045080020802d4900135480d003ea9c015c6446dc016a170e60030408000a3037158801a023384001c08017c9001a648054080259d000ef48062089f80001609783070000248024085cb810000fc801a0a62e1d000008807c08c04490000608072080309100c18c80062d0bd002a808018a7039e20800c0800df309c6588004080348b04f680805ac77ed40014080266500884c8006,
  0x8008db04a304801a081752b0000a080180bb13000468ff31c003208008c3005b0080120801145000d6c80be080011b037c208024080010f0547f8800e607b0400dc0226d400440378ac003416d34c002a0318000006080067f01d13c80360800d3f6304f88006080028109ad948014bb32bc001e080715f0007a880221f572c004a080098f37e340804004824003c20661f400ee08001a502a7e0801e08021f10824ac821e7d0bd800241ca3e00084080003b08000530411c900ac0678c0015e0cf6bc00b80220a400242c83d4000e080019900e8908006080031300e5fc800a08005098d195080384000600076081a5f700015c802408833ef000054803626ce80002a0804451005334806e82a690004608018ad00936c815e618cf8001c025d7000020230b4000409c3e4002c08892fd0000ac81ec0800cf1003c8c801808003b900a5f4801e,
  0x826b6300035480082f573c00160800ed500a008802c08137fb0025a080220801ebb13b4d480200804fff00328480d605a51000de0804e79000ce482de0b2b1ef00000881f0083c6eb00007880260f2d7c00248baddc0022060fc0005a080538700677480320801d7513587880b40803cf100a34080c008008db00dac082080800aed00ab908072080352d00f84c802cacd50c003c2a157c00060800edb244ab0800a02406c002c080230900104c800a070650000620ed6400087e62cc003a080944f0010e0806e0800f4706c76480180cc8661000004800608008e91a23b8801202c174017e0801fa51697e8809e09da5c00f00862a310000348010080007f01e93c806808026590532948310081c5df000204800c0828bc100084c84d60af569f000008801008082930003d880482b702800664dbcec007e08000610800067049bc1000235785c003c0259f4007649ef18000208313270001048040,
  0x33478025c080207716fc20808c49cf48004cc92d90001808002f90c0fc0801a0801d1b03389c80540568540054080119b31c45c8372082cb4f0003e8805a080028100c364800a08010e7000e10800c082a8fb000198803011df7800200807a5700be888058129af8000c08a49dd00003080200827fcd0001f080286cc4800008080bea900283080280801525012f6080147420b8000c08000ef1701a080e4080877f003308838e051984011408f19270000548038080008b080026b15e24d007e127618000408024410174608026086de710000c4808e281b9800ea0800db7007eb4829a080006d03b190800e13897400ae0801541006118804e080028d030afc8046082e5cd0000f080080ed740002e0815343000204806c08007b5003eac8002174c28005808009ef0018a88032026e3c015c0803ab7018de482820807385000f98806408008f901ed50802a080e50700036c80302bb00c000c1a856c0078,
  0x4abb38007c08003fbd0c4d080ae08be1a700008480081908ac00b80805dc1006c9c805044f47c002208b5bcd00003080780362a000f20800ceb0019b481060810ec500045080d2092161b00002480a808001df09e8a4801e0800a3900870080080806443000830802e0800833002dfc800e08490a3000068801e091f94011a08018fd000e3884b00800cc708b718800401e060002c08026b3003c8880160800a8501827c805c0a9c24003a0807a230040b08108197d60002608011c5008ddc803a0c53a0003208d7d77000014803a08028bd036ca881100801c190e6e8880a2080240b0016b481c21000083049c60801c08000430502f8800c01adf0004e08f28c00660802c0902647880080800577013da880400831a810002b8807401a9f000345a919800129c2a0c001e020e68002608f2b7300001c803619ec1000521531bc007208de205000018802a08018711990ec830608b50370000188038,
  0xd809802520ab79c001e08006fb0b6ae8807008569b1000078802a080051b053d2480a2080068502a9c0809008018eb218b20822803e850017a41613c00380800c310012dc8024080085100c47c8016270888001402da1000163b4e34001a0bf9f00096b19694003c0efd1c00401351ec0074082d28900008c80820800125055aa081bcb42f2801440800c89021c6081441670b8001aab244c00280802395022a34807a0d62e0005a08023a7000ba48048080aa950001848006764b30003c055bc8003696ddb4005a061e5800c4552a50019201af7c00020801fe115ea9880100505680014082874d000200801608006831e300c802a165d80005601f0dc012408079a300047480e02d917c01a2b57f5802c6149bac00120802e7900651880409e368800180800c11003558802008067df0006688090,
  0x3feb0c00460800c9d06f5b8801214163c0024080078b0197ac8024097d4c008c025fe400ee1bc2a004f20802a5f00e07c80300808ba300033c803e3018e0004e08008230cdf9c800c01f0c40010046bcc0062a3e118002a0800aed0e859480289692f4003223d980000a0800425c39dbc804e08010bb1f8bd082f489ca18002c080015101fc30801e02c42c0024080064101a744804e044510006c5e9958006408001eb07cfb080080e0b40012401bcd802f008021dd000908825e080c3e9005ddc80060803109022bb0801e1060c4002408038c5000d34800c02609c0012080b37d009fb0809a0839527000054801808003df016e3c8018081ef6700018c802408000350a4d24809008413e100045c800608069b50052c8801e0906697000024800c0802141003c3c80480abd1b300000c80600801c8102cc348018080402b0007d48098080033733c8e48252bf76a00024,
  0x809b2700236480800ea8cc00060351e800224fb2f400ec084437500007c80a808010bb001094824008003972b6ce4832e02322000420801a4d022914800c24c444002081145c000c0816ba90007f48004080649f0006b4802a13b4b00012080b647008cac803854112400102273c4007208057a9021588807e08003591479cc802601e3d00114080052f005f188118080058f1a3d18818e0c15ec00c44c8bac000604d4d8002c0a3359700001080040800bcf002cb880bacb151c00020257b004263b5c3c0028168a5c00840803833001104812081f414001a080076d17679880103aba980008080277300071880161eff0c00260958a89000010804686910c0008082a70300017c8072080394101acb080962f4a3c00b804fd340252a286d0003256f0ec00240eae4400160801efd03dd88800c03e5e00026,
  0x806367000a908030080170900313080ee081545d00030c84ce0800d1351dd58824eb8243c000c0225d40028ca5a5c000c080179f0ce46c8054348084000e08013ff0435e88042155564002208248d5000ed080200917b000580822b4d0001208012080207d110ae4804e080078b429120807a01ad4c001e67363000b80805e85012000808c03acb8001e081c7450001248024369aac002a124e10000677073400166ef5c8013e08012310021e4804208006c53babb8810408003d7a8e150845408002dd4234c8809c080052744bd70814c08001df044d68800a08079670010a480120800751002ca08014080035510c88880de2ae02c002a08355a3000058803a047ff40036081b64f0004f8802608001b100adcc801c06497400303e6a240024080295d0017f4802c088f7d900005c803c0d5f7c00420634a8001247204c00d208001b700e44082e064fb000066,
  0x80062307ce54803202c0c800a80800455080080f0054890052080037124e79c805c081b97f0006d480a60428100072080319f019f2c800e08a81f30000b0805a94183c00420801307223e2880060c0b0c008208011ab0126d880180acd88005608001670d294c801e080155f0038908034080e219002c588056081854d0004b480040f0f6c004808000bf05f40c80060804eaf015a688044a10830006608023c506acfc80ac61be3400aa26af58073208c4b0100001c800608001cf02901880580252a8008c04c0000004d31598000647ba640006080229f043ce0802408004c1004e488008254998000404ba8000020803dcf003734800a23fad8005002f1380024080006502788080ae03442400780806493025ab480c40808551000f3c801802b2fc004e029fa0005a080bd8f001d64800804e0d4003a0800ae704ce48805c086dd000220fabb4006e,
  0x803fbf00d24480e40800c2500269c80460395700012080ae0500b784807a06ffc80010080025136f288800c08001cf03f2a080503dec8000700800e210f35a0804808001d32929508072c7f71c003e081c8af0003708028ceb260021c080e639000708810e08002591f0b6c822e08a0f0025aa183940054080021d01cf6c801208009fd05e670808a0800a7b006824800a530598003c08096fb000c308020185b30001208004450b0374804e72eff000180fe5a0000a0800ce3887424800630f6c000740222980036080049d0544f4802402c404003c08000a7080028d09b00d003a3fc408001408024f5092ed0803c080160f21fb08802a54927400220800083636a8080680daa10011864ab800170080009508001392cdda104540898785000048802408019ed02dab08030d4b230000246cb4c00120b16b73000008803c1f5050005a08007090076c480161b77100012,
  0x1e572000341d1eb8005a0811a23004b9c817a0800251059d90802008079ab004c70821ca384d8018009fc02100000883ae08001395dde1480a216f448000c95bca000640801517066408801a0801b9d004844801c08105f50009b4804809531c00485b7514000c62b29c001e17230800240800757018e7080660800dcd0d239c80b6080096b0754a881a208017cb01a97c800c154d04001811e43400ae08003010253b08048080001f53eb00806e080015d0128d4804c08006fd0181148014044d0400480284a4001005fb5c002c089a2c001e1a7be0004889141000400800067080006b216c3100484558800066395dfc00babbcbc00084080023900f9d8803c02bd40003231d1ac00760d99500194819b18019c2c37f00242080011500f43c80060759800034269aa8008c08014e30df700807208438130000ec812c,
  0x80039709eb6480100aad0c007a08154ed002920800a06459c00120265980018081ff1900121880142a2e90001808002e30070a080f614bce4005a37124001c20800b1142e05c80600809581000244812c08070cf000dfc82c81bad7c005008002bd0070dc801e08057a1001ca8808e08265c70003e4801e40eba000420802cb300120c80683ae5240022080074b07ecd8802408181f9000300804201ea1402240d240400dcd58de4003625c7700044080abbb00246880a20801c730079fc80100b2554007408292b7000074823408065530008a4839c081e835000214800c0807faf00b74c802801bd2c00420801da5000870808608000bf0b29dc8004cae78c002c099e74001208317c50000a08034084c1ff000048801408057610002f080460801529013f1480140809815002f2c801608024190d0d1080bc1b9f3800c66c073c000a335478000c0742800050,
  0x10b420003c0800fa301ad18805a7b8c94003c0323940036080842300a53087401a6ab0011e0801ae30c1fec801e080062b2950c8800e080046906e0d480060800bf50013908004d99698002009f7b800223f011400da065e90001c08022250009d8802c8a38e0002e08000e57c9c148012080013301fb608048020850004e0802c9f001bcc80f2080092f0293b0800a4ad8640014080006b0a774c800c0816ac30018f48006080055d009d70802e1aae4c00602a28bc002a081cbaf001980803e08044a10003bc801c08008f90069248080080cb3b00742c815408004070ecd9c865608c15e9000038801e085f91b00004480ac2dfef4001208001150138c080245811d8000211335c008410ec5c00120800f0b0c28a8803a0801d5304dba480a27e5e500048080345500150080260285640004080529700ba0c80560803bd7042e0080b808005cf26d870803008097b7000270803e,
  0x8009d9006fc082e4080577d0003c8807c081a4fd00030081f408079a3000328808e86754c000e0800449011560802a114e3c002202ad3800060801fd303c47480124b38880020081aebd0003e880340800dbd00ae30825e3306cc00060800b2d0032b88054081972f00090080360800eb94da4ec802608133390015688018022fb80042a8c014001c080a535000bdc80aa080060d0025d8810630e3dc021c086a37300003c8350040964000613a618002460b990001e08001c10800371018705002a18a840008408042530049d88042080b0b100017c803408017bf002424803e080017b00cd708042120b74005a25811800fc17392000940800e27002aa8800c080022d0382e08008022f10000c09ddf8000c08012b5005ae08028082c3dd0003f08018079ce0003c0800ed1004f688060081cb8b0000d88054161c4000900843f31000060801a17260c00420802ec30292788004,
  0x20427c00540800a6f860f7c803005885400020a232a9000010801208003c700e68c80040800a1f5b7de480186f8dfc04a608009050a6d488004180001341d9c08092045cec000c068e0c0036080285d0027f8804608010e7002934801e566370006cdb0e880074080040965c8f0804608013450013448042080014b2d5d00801810af100002080160f001f548084028a84004808117050029fc800a395ca000aa66a0c4038a1d1758003a08000f1093504803608000670628f88012758334000808e66c0046080ccd10031988006752c6400260ee1c0000c0cd5e80082dc245c007807bb64002408018c7065acc801e080097115b2b082420804e67000ac48072081786100017881ce083bfb30000748178080060d00ee5c804e030ea0000602c7840072ba9030002c0801f01000818801c08000a359fa60800208719ff00004c801602bd100018,
  0x801cb5000c08825802cc1800300504f8006a08006c50185348072080094d37ea208006081966100072c80500800c2501317482941ef4ac01da081618f0000b880aca76340004a0801d7b1272c4800408001d3142dac801e142ed800320816411000e5c807808032b3000b8c802808005d105136c802415aadc001e080064700d440807e080684d007fbc80780800f4301172480120801e17014d908006423b1c008a080035b011f7080f2080b0fb00041c80a8082591f0000bc8034080009d08000f10c2cdd00904702a4000264ded000220800eef0168cc806008001af13851c802a081c11d001e488024081e5bf000b10803e0804645002d14803408019ed06c50480960800b15048360800c080015b0db8e8801e6b74bc003c13878c00741405b400460801591032fa080300204000002081875700051480460800bb901dd30800250997400127f532802ec0a64d001c4132bf8003008020fb007c188046,
  0x800161013c8080a808002dd2f517080020801ae30010ac842a08040db03208885660801dc500224c807808018a70796e480040c93e4005a4576e000067f362c003e080421f000418801c02c6a000a408019b1015118807202f0fc00109db02400060803eef04c6088008080083f5faa88800c0800eed0f83e080040822e650001c8806c0228c00002080bdb30026cc803005defc0030172e7400be079e0000840bb3f800500800527002ee882be873c9402b00800e2f00a5fc83ae082ed59000060801808003a900cb10800e024074001262f1b00054080bd61006bc8805411386000540802cef004198800604fe94002808003ad047fac801e08007c9633960800c0811c3b000ac8805046afc8005a02506c00040208ec004208004eb007a588002080899b00644c80b2134ac0004e0809199000d2c80362a013800020802ba503766480b8080ed8b0042b4812e,
  0x49da080066082f02300008c80ae08003f500aac0819e290a7401264297d801d4080044901009080669847b40406299ef80078836d180024080015d080028d02dd81000c08012fd0022388014080038f0463c0800a08c49bd00003c803e08001fd0c31f0804c08001d310ada8800c84c60000860807f8d00028c809a0823e570000c08072080045d00612c800808069470008d48030025394002e08001b701a5b0801a0edb84003408020fb01314c80e60800841016fe8808e08026cb00b90480b00800db70c731c802808006a1011634828a03efa802a00326a800283c6b28006e0802db300e5b481b40800089080023901aed501760807e2f00fce88076034ddc0020254294001c3e49b400360800359012588801a15aaa4001208001eb065de0800c080006b0481488016027fe4005a08066f500454880021fdcd4002e08000c1074658803008476dd0000d8801e1a0de4000224f8d80034,
  0x802acd00379080c602fdec00d201a12001781384b000c20800c41001d14803a080014b713dd8804408009f500ddf080040807151003a3880a80802a010081d88140619658000c08031610068c0803c2dada8012a0286a40050131474001e020738000a080046300396c808c75fb5c00280800515010e3c806608001b1194c108026020bac01d403b99c024408001010800199059d25005a080097701a4608032204dac0004081d5c0020060f8c0010483ce400b4180001f12ce4c80fc08002e7080064100d6bd03540b4c0c016e080051b01e4b0800e0800455005c74801808018c700ec24802208006df00792080080800dcd0043d08034080828100094880260800277bc4bd4803c0802e9701d1dc803057c85400160a3188002008006fb004be8803008122f900098880400873b1f0000a8801a080d3150003ac802a16f19000e80802597002e2080ea3888fc00200800acf1dcf548012,
  0x80006b0d495880500805c390019488016bd894c0068322c7c00e802349c008c4d5094012602dcc8004608008838e023c806c445f2c01285f19f4000a40d400000608e79400e00ce1829000004809608001df0196a880b40b74600046c5336400360800481013bd880620800bb986815c808e16e6d8000c06aa1000900800101450b70803e271654002806866400d408000c76d8e1480460a8990004208022670a43dc81da082ee0d0000a88206080119b0013248012080663b001808807008001f70a462880440356c0003602fc6c00300802f75059f7480c008260870002d480420294d00174082354f0009388028080469d005e38802a08012c1002844804e0869709000078803c46ce90001e080075721008481b2020bf0009a0cacbc008c08006cd01b6a480100890dc900006c82180802e7f00c40480ac0801253025ac4807e0803f9102afc08038,
  0x8436b7000058802a08024dd018adc805401da2c00f6089581f000040802e08000e5014244800e0b3888001c0800f6b1301108012080d0a30004ec804a082f69b00006882d40800047196f508128bee0a0000a080214100c7bc80780800853001df4810408091c90077fc80e208002cf01383080c2080094d2a4a4480100805deb00218480185b635c00120801aad061c08804e02c04c012e0810993001160807e0800d3d0019c480b4080b5af0090d4801008f2051000024803013757400140806d61004ae4802ecb080800cc01f5600050080035b38048080f66b741c00b80c4254006208030cb003520800a0800fb30916a480d22da2a803900800d13005508800c08001f7107c708032081565900014c8082080009d08000a315c58900c20800821115f34802a62cd70004e4edfac00ac08005ab0061bc80c608016071d2e90815e10f18c009a08018c7215640808caa91080198126038001e4e1f240052,
  0x9f154003623036800340801f9d000e1080120ab45c007e39ef7000320808d9b000f1c801e08003b900431080d008006fd023e5080505b8e30005208010f10811a481b808005e706ecd4808808000bf258c6c805a10000255b12388008100002908000831bed69003c0800641079c108042528e6c00a0080285101a93480c8080ffa900011c84ba080203301c5d8803c0d83f00012080345700600c801e08003f107b7b08024c089b800e6080582d000f74802e080003b08000c7404881000e44b25c00188c85f4005202ff1000061615d4002609a798007e08001a300fdc4801008000fb08001d30198850018080230b010164802608007550258e0802a0803cc7003be4805a6c96b80010080473900520880b40539d000860800e8700e9ec80121e9020001621a2cc008c08018fd18dd2c82e201fc2801a4909cd0001c740298000201ae6c00460800371011088804e08001e7017ebc8002,
  0x81b9790002f48038088e60300008c80480eb7fc00120800e5921d9a08018028790000a11cd3c00360800c610065d080961b04bc000e0803b230105c8804234db9c003c052f54002a0800f7f0100b8804008004cf01da7881708844c800520800a814ce36c818c08003ad1e35ac867e155640002002c90000580800a63566a9080028dc4ac001c0440c400482b04dc0014bbeecc0096081919b0002f0807e13699c00168dcfa80020080048101a8288042125bc400727d6aa0004c833ad80008080107b00414880a608004b140140c8008033b540030904084005e086caa90000c08018080c17b0007b0804808084ef0052808002730acc01660800083944c1081020804115005004820c3503bc051c18f61400280808771002f1c8048080727f001bfc800805c3b4001608072190036c0802a14e0bc00060800527082320800e,
  0x7a7ec0166092e68013856f74800300800a751ff30880144156d0007248761c004c112b9c001a0dd080000608080db00fe248018094154001c0801d5d01400480080fa064008208029650028c8801456df1000308c95f0001606129c026418eae4009e080122314e4c080460800cfb005154807a0493c000580804e1d000ff08168080067f0074408110123da000a208001a50734fc805810aa0c00560831c85000080801e080bfad003cec80960811d3100149881a40802141004990802a0804b3b00107c800a07fa58002671b324004291607800280804be3000648803203034c005e088dc4f0000a8800c402bd0002a01bce4000c080230901920c80ae0808dd3000408859602fffc00cc07069c00284db08c0006d3bac800363436d4005a08383d50000d880300802c9f0988c88036b6bb3c003c,
  0x80078d0079d48030d6d5bc00cc04d844004208008ad001d888020080681100630880a20acd7400781b1d1400901ae86400c00d314402ce080163904ae6880740800cfb3f30208018085b6750001f0800a08033f100779480a208002ef06e898803c0295e0000e1eb38c012007532c0028131a54003044a87c0048915c3c005a2838f003360778ec00960811c9b002c5880801000185019858802a0802303007e7480460800eb1326f28803808072110022d8801c215af00050099970015008016e10226d0825c0800fef02b0c8806016b7080038080005903563880a8091748005a029654000c05daac005208005ab632e68800862e91800348de4f0000c2baad800080800c2505a42881c20801d630011d480060db5180006080763f0024ec804c08002f531a57480720816ed70008108092091b71b000014801e0f9830001e,
  0x313308005002b0780042283a5c019008000b3080010702e7ad40200801f990107b4801c14489400363022b0009008013492dc33081462d0ddc027a43d13002a8080079d050300809613762401ea08003fd01500080960805b49001b2480180d1ea4002a1d643000120b48640012068cb8000208062a500b0e48012b3d26000c0022960009c0805245025d1880c002262800040800a9301ede0803208127d300025c80220801087002a18800e170bdc004e53ad4000900810da50014e0822008055c90095a082302e328000c008006d305d70080220800593014ebc803808001751ef62c80040802a5500600c8068b3677400ae08001b1080024101299900d2ba295c003408007373bd1ec80c8026c6c000a082b871000c7880180222780024087df5300009082660472240040118d7c003c08001610abd5c800608813950000608024080079f0096488012,
  0xcc37c9000004802a0805fcf0054b0800486d79800540800925045c0080362a9f3c001e07b0a80012080d567000f3c803208072430007d0801e081178b000ab48004ccf6e4018c08000530e7d7480660d9d88005a0834af900033c80a807be94001e080049339f828802c083c01700007080540803f7d0445888046c94efc00380802947005a74801c088839d0000548042105d500002082caa900042480220208f8000e080580d003dfc80220800209028cc8800274e7a400300807663001e44804c0945489000024806877b8a4040e72fe2002460bfbf40132080024108004bd014ab1007e08001d301450c801e08e635f00006880224207a40036080501d03b208800c080006d08000fb2144d10038080002b05c6c0802203dd94006c080115f00f75c803c0255b40044036f74005e193a28006208013af00a9dc805808016e100657c802c0ca47bd0000048022b416c8002a08000df013f748036,
  0x80e1bb000108803c082bed3000180802a0800fd908c7e4803208004490039f8807608171df00017480ce0de7c000720804a230008bc800a0819a3b000498807248d59c00ec080ea6d00262c810004b8940056205760044401d6d8000a0801609003c6c80020412c00010378a20004e0803ae504ad54800670120800080804c57000ce8800a08000e364e594805a107e200066080571f0005ac800608000a301c3688044033c4001c808010a514db90824c024c5800063f9d7c00343d200c000e100058000408008f900288080d20801ab90030b4805a08024d9007458803c0245100066080001f17de64801808001190d8f9c80320809557000850800605eed4005e080f02f0002b8803c08129470030308018080064700a0e080180821b45000d50803008002ab017070802a09f354008a08027ef041a78800802b988004002ef38014a04503c015ead84d80402,
  0x1739cc001c080014b016dc480060800493037e9080180800335028200800c080a993001278803c080002b123750804201ec6c00120800aa950d2e8804a08006a10a6c94800a0802b270017a0800608006836713ac803c080013d0800191010e9d004208263e10002b8802615bec401ae0e0fd000ba0800f670045fc83bc20050c004208000bf50e60080180803c290003d0801c080dee300022880480769380092080042708004930052e5023e69f588004e8246f4001e080582d0006f0801a08001bb0414dc801812a40c001e09031f30000108006080428500cd0c801608000830421088048080009d2020c8801a080e33b000f94804c01a76c009c02e914005a08130190000f08090082282f0009f08206080074b007c7c810c10bb34032408003ad4a808c803808007eb016e2c803006404c003608003cb008c388030082aa810002f88262080059300c684800e08005091242e880060837a210004c4803465e56c005c0dd7ec0022,
  0x80e4550002a882f8080294700ead8803c08011c50101d080206fe47000c00837d000ae080215b014f5c804807984c00b2080d469002a008126080357b0036cc80140801e2f00390483d208006fd003638804e08111fb003134803c08000fb010f4c802808002ef08009770055a500420bca00001201bb4c000c01b03c001e080010128b0a8801808005ab0806e880480340f80032021b9c00ca1d41500092088b549000034815608001df093d0080463a785c004e0800c4110d29880d2326c4c00500891f4002e11b668001816a89800d2080bf89000c2480381038dc001208003011cb77080160801c7300228c80121ba980001a080023906570480343a247400180295bc01aa0cfc60041c092fc2b0000388060a10d0800480ad6d8000c08016cf0289c0801e133bf401c2080329900610080a80801a0501b8f0816808401f90000a0801e6287840018,
  0x7a206800f0081a7ad000828823a0ac0e6f00000c80da28e190001603a62c001a0800745063470808208011fb0039e480622fc82802681f40e80044047d5000280211200002af69540012080352d0009e88010080057701e8b8801a08000b52cdeec801c08102fd0059f48044080100f007d8c803c0801247174ecc8018080364f00089c80ee7aa360009e09d7a39000014800c8c01c400240801dc501654c808404775c01ba08007e181469881a6aaeab4004c08003737cc0a4800e0800a610018e8818c080100300145080160801039468aa48008080affd002ddc8004098839f00000c803608000973561c0802a69396c004a080004f4cf768801c080052f01b0608272080009502bcfc81d87a1a5c008408005032e95fc800c08036350010148006058f2000360760740008045004008408010730e1994802208001190130688024080045500d470804238537400440ce5fc0066,
  0xe46d4007e18bb180004080017b014df0805a13b11400560cdc300172080030500f6cc8066324540003008010a31008608008080310300407080b80fa1a000a80800b473e76f0802cadf0f8000a08029c300294c801e0819eb30000d8800e14a01c0028080ed550054cc802058942c000c08005cf2abe84801c080061700a974808c0800eef00323c811217793002fc080c4330002d8820408005ad00d4b0803608000890f052480181b0a24004e0800d69005438815c084642d00004080720825949000134802e1a43000060080dd23001bc0804208051df000654804e2df06000b6080526100035c80367894580088045858001409c6d0000a04fa4c000804c5c4002e0802149016110802602ba74001e03b248002808001070800773019a89003008020ab0064c8804e0c9174001808008adcb5cec8008080004708000490aa975000a029ec8001e080080f018aec83ba,
  0x24e440028317ae4007a24cc98003008746ef000058801c039b7000c025f47000c00800eef02e29080ae1135d40002080055d20d910808a080f0e3000c8c801804e8bc004808005d17483548054080147502e7a480100a3bb4100000c80120801d87001d7080c008008330b601081dc04779804f6148ee400c20b09041000008807608001514564d4803c083474500015c802a01f65000080b9480003c08194e900027880100516d8001a985cac001008007e1045bdc80120825129000090809c04fa280008a61ba8002e08003d10093248014080c6b3004afc80ac083d59b00003c800c272c6400c00802383002d9c80260813c870004e88012205c9c0018d854ec002208000e5010e9080980803afd0159a080ac0618a8003e04073c04780803d7300e87482843a040c0034080ecc300276c801a01ddf8000c0e94200030080031d0e8e408036,
  0x269d8003008024f70910288012a082440010089bc5f0000e4806e0802e250051388082080051bd5b21480323ef90000180802419001850802208004e1383cc4825a084574300009882ce0800ab50a938c803202d4b8002a08c284001208013910250a0807e0809463001534804208006cd38c860800a89a3840024080050b05229c801e182bf8005a082022b000744802a204e40012808a1bdb0000708018695fc000e80801b47039630800e082602900012480060802ccf000838803a080112d0020ac801408b93c003407d3dc001a08004252a76f081381f172000d00800185158880814c043658002e08003ad8f645480140807efb001684807e080329f057c68801c0332d002122f624c0076080002b0be6e080a20805eb700410480440800ae75a977c801e03a86800a8252748009c2fffb001000817b990000f081ca33284c010008c2011000024800602e7700002,
  0x3a0eb8000a080568900711c807e0fe118000e3dad1c001237ef38000454ec40001a08070c7000e9c802a1af278005208021dd0008948012080017b0156908056080028d00ade4800ac26670002c038c080034082a70f0004508012172a3400b4080a907000dbc80b0080023901198480a68dfb28021001d68801aa03f474007a08005e7011cb080547b677800244cdba0004603d91402640800de706ddac820a111be8007408000c107ae90806c0807f39000688800ac69f9c000e0801db7000c88803c08001f308005cb00abb10016030a8c006e081dae900152880288d81a8005008023c500cc08806a58050c0026084b680004100004f121e908002080298f00aaa48058080049d0035c480080800eed05b8ec802a080cb170011c8800c080082900f040801803e59000660d95bc00b404476400dc0800c07284e5c81ee01d6f80030,
  0x4e948004208005db15021c800608001330d13e880323313fc00040801997012d4480480802f51000c6c80722d4608008c08001390137f0803c032be800d808000b31e8138801c1bbe50007208008e9002b74804406cd04013608001bb8dd6c882a20435ac0442adb5900132080016f00b07c80300c2a0c000c08006f70056f480020804c67000710802a50d164004271379800360501440004080015d031d048036080930b00a458800219efd4000a0ddac0005608009f52451bc80660801ead0fc8a8802a08010f1003f2c804008007d31216bc807e2c3e080014081c05d0016f0802411dfc80046056784005c0829c0f0005a480341c87bc000e72eec0000a080039750802c802478645c0026080268107ea488042af14f40138080038b00ce2c851c08017f3104bb4837608002ab463080803c034f3800060800ec303ad0480a20805da300b1d88050,
  0x80022307d5c882b2080b9030013ec809603df6800322a7394002a2f005000160c210c001416de34004201b968000c080432504f76080300823443000dc080523545ac0026081409900023080d20800335026b9c82103ef7a4040c080657100ac5c800e0806c190017a880187b6ae8004226639c000a081a3570001b0802c080103f08ba18800a080065350e9a4807e0800755014e68804a0800d850094dc8006080227f01fb888264083ae61000140801808190210000b080783b46a000222ab2bc002408003df00c714802460f1bc00621d6308000a08000bf01425c803e04d3c8005e08004ff178404801e080011b0574808026080061f00cac4806a09afe0015e080099b02a494801808121c10001dc85fa3f8480006060e44000161d7c0c004808001cf020a24801208003ad0097e080360802c57002664803c0818ba1000aec80080aa71400ca076cf80030,
  0x803ba700058c8082313698012c06ba30004a12e6e400240207ec003ca7ee64003c08c36f100001480220fefa0000e526d84000609e694f000008808a478f1c00100800d4f002a9c80363e97a8007e080d925007524800e08007c317e600802a10321400120801a7b0027b88006080457701135c803c097163d00001c81ae080120d001ff88360108b88036c030a50001a080a3e700030480c408bf03300003c80540800407028f5c80082364d4004e8435000048101950000a080904f00032480080925cc006c08008e90a939c80280800ddb229b0c801a019fd000a00801e4f00d170800edaa074002401a164004c0801b6b0074f480180800c8900207c800e0811f3300272880060804307008bf4804c022b3c0008080051511b874802a080116f00136080be08005d5003cb480805be734005406586c001608027b90007b080080801da7118c008094,
  0x8007eb196b60800c5094d8004e02bfbc004408004bd01061c803a080c0d3001e9080380800d4f4589c08054080085f00f9e880160810f5100120c804a080016f519fe88006081b0dd000c1c803a04c7b8000c0815b470003c08014080254f0a8638804e08f7d400540802eeb0030948064190c2c00203ca88c001220dad800340612c00024220d58075605b164000e77bed000ac229f680060071d1801b0080058f00484880660805cbd0007d4800e066650001008005e7008130807205f664003208000e3190538803c8b25500054080107b0807b880420a9b040006080024108004e1008039003c0814bf3002cc08018080321700f4d0806606afcc005e0801c551c33f8801a08742e7000064800c080013300c14c801c0803071001a7c809e08023ef001b388130184e48024002773801280c1bb80154080123101cfb0804e0828fb5000c848008085803f000064803c,
  0x801c99013a4c801e080020b00e35880148c52d0002208004094ee8448062198668006a20ba4c001e03c1c8000c0802c23005dc0802608027af0005bc804683c6b8003c08091c100021080ba0800af100bdfc805403d2cc00ae5523a80078080049d059748804208009050046d4803c080375d049464809208002bd2710b8805e0800071152de480a408099cd0050bc82ec08063f5001e3c801808002ef0069fc80740801d0900727480941fe9e400f6080010f7b8a60815c01ff08004408994c70000a0802a08041210070b480664a1700005e06e39400241caf9400a4080194900130c802e081a65f00022880140800a390080b0802808004b10eac60804a0816343001afc8016080352d006720800807e9100084101be8008207ac4c004a080224b006a3080189106c00072c62c74008806a74c033e08063b3003a10839a08002331194b480b40800ab50049d480025b47700028,
  0x805d4f006114807e0354480002080a2470003d4803408080e1006ffc806608007791016a08014d4db3800a80802c3502ee688028080ec1b000858806c080002550640081565d14dc00203e86dc03e208006d300de9080200863ef9000230801e080d9910021ac8034586e3c00b6048b00001008000bf0389a080aa83a5cc004608078d300a500803208051490012ac80340ace3c003c23577c003e1ff4c000240cae6800340800dff0051f080b0028d300084a12f480016117414005008010c9005054801208024bb05b1f8803608000a701b8fc8006189ac0005408047050065d8802206b73c0006080293f059a78804a080005905197480c406dc140062881228008202154c05600aa19402dc09f164003004c4cc00ac08004493a256480120383d0000e0327ec003003d75c001e1be7980064180000bcff990c01e,
  0x80500303c21c802a090138001a03df6c003c0621f4007c0800ec35c9f1c809c081ac29001b2481640800a490332a4822e0805c2900033885c44b99e0000a07c19400ae0800fd1014fd0807821d80000080b12b0003408024af0d2f4880120801de10805d48014814f84001e08015c5002300803c3f464800464c683c00180801ec1002d9c801e0800f070d2d5080121d6544002a09973a10000188044d463f000b208062a50004ec80140802b55002ddc82cac7bbb0020408009e30034a8802a0e4c440052041f70001a7c54ac003a080010108002e7021df9005c0800e21027d30800a0800407410f648018080135d005c64807e0801d7b11c97080720fa3ec0260da04ec002e0800a8b0ae270803c0801475005d188056105ae4003c0808e6300181c805e0820ec90014b8800c080015d00a32080860816d33000b1480100800cf186031c81160a0108000c08030fb097db0808e,
  0x8006a310317c8114080040f7bb73c803601d9d001500800287080058100f81102180249a0005408009fd20a338804e0bafc4004c080162502804480020801df51243008028080012503f57080780808233000b408012080022d080032b021c25001e77322000063ae444005a0802d9d012c6080600800007a037a080d216efcc00020805e45006688800c5c1e20003608128d70002a4801608042730007088030182c8800860324bc00300801ae300beb4802a40c6e800520803dbb011fac801808005b300a89c80cc91122c001a085f58004c648150029c0803457041db884e408008e10046b0801409bfa800a008010f10106c8800e085e7b100002c801e3cd0f0000a06a38c00a201c45800783d28b8004e1f6854005c080101f3802fc802a08004a300c980802a0801ad709c254809032e24c002a030db8001e129814003a08001b1081a688054ba87600012,
  0x8067910002c0803c1295380004047dc000066d9614000c0800be9040fec805c4d404400280808495000684800208028c1004c10803008001bba5c13080a80a6ea001420800409051174807a0806c9700114880462000003080002f82af4d417c020b6c01f208000c50ef780842a0803e2903f5c4803814b1fc009497d09400303bffc4000c2f8f440050672c8c00ac01b8c400240800115080021d03fcb5003208255f10000c8801e08000fb08e4a48034080dc990036b48050082771b0000a4804e02d0c8003a0811461000534807208003cb0108c0802a08001b102ed7c80320801ebb0008a88058bb28880062dd449c0012878510003c380cc801360800827039b94800682950000aa121304006003eabc0028293c7c001208001070204d88036040a7c0062414da8008424934000661047140240080013d03a5ac800408104450016d48054,
  0x8dc7e7000034802a80fb88003024509800540802f4502f66080060800d7901dbcc803c77222c000c080756b0020e4800a0801e8f017610802a080082167c89c829060b324006467c4ac01500802add005f7c809ecf1888005a0804e3d004d3c802e0800083040848809808078fb015ec8816014a76801c4082e4270002b0804c080042d6616388054085dd000a40b86d8006609a114002a02d2680016080cc8b0007148014080b31d00accc804208080cb013c9080340581b800200800dd3043ce88004bc18a00050080c91f003d00800c0d10d800a00810b13000618809e080205111f6e4803c080128f2c0ef48016080319f0005288062087b7df00003480fa080d5c1002c7080a2876a2c074c080cfb50007dc805e08007c34ebf288024080026b225870802a08007510a251c803e08080f5015e60804266bf54005e08001cd0114608084151cc80006080035f004efc800e91b7d00018,
  0x8018a7172dc08016081267f00090c802408107290001748038080292106f5248018adf99c000c17ac14002210005bf008a90805408013570099a88092080041b0210bc80060802c41000668801211b6b4000629eef8003c0800c5f002cf080046ae2b800f207673c04a804df0400bc080020b013de48238877b3c000c6ee8e4007824d254001e08f3b800180810b7d001728802c355c60004876ceb0004e096406b00001c801e083ea410000b8802e08005278420048032080035504c46880b80814c6f00058880720802ee70029c480020808441000220800608119e90039448012080144d0a7ff08010080014b04c7d080261356340070156f3c016402c09c029e085d9470001e0810408010a30078c880f436f7b002240805e070031488028080010f5014388078c9bd18002a081a74700027c8086903938000a17931c00f0080adf90017dc80481de4940044,
  0x8000ad038b4480660949c8000c080050b006b70804ad942b40016100001dad0f7080300800557012bd080d808020ab0058e0809e02e364001003117c000c080a9370005648020076c4c005a39d3a80064080013908001df08dd510026084213d00017c801e0568d80004080b2c700042081d60c8b1c0196057be80014083af9f0000a08018783e90003a080059300df7482d60800e2f36eb50823634b044004c08001b10c63cc801255a9e8015008186950000a8802628a33c00060813aed000530804008033fd05fd90805c0d79f800d0082ba7d000978800c08000835eaf40c0060800617028f148014080029301bfbc802a4f63a80006080f1550051c480484fc2d40012081d94500023880340483f003480806f8300960080983370900184080007109fc18832408001250f1f80803008000f12e9f20801a0852e7f00005c801e08009e30069d080b4080101f007cb88064080d7450019808020,
  0x8201bf0000cc802a08002f9042cc08002081752700019c81d2631e180042070cd4004208001c93d1a3080500800f0b0096508004151a88024001f0680018cf21a8002602ad4c001208009f7005668800c080ff5b0031f0802e05232c02be04d3280216080020902e7f48120032cc4001a99e408001e7160840066027470005a19c634009432e6a401b802d92c0054340fb4001c96099c002c0269cc0046080016702f5e08056080224b001784803c0800ab5001e648022080246b04bf1880129300fc00420800af301c5f080ce0802141071c84809a08021a10788408182080e84b00067480f0cb07f403f07d0c0c001c08031190039e4806c080003508004a90682bd000208003979d857880b20b0f94004208011c5006c00c0248377c8000c08038e30155a0801e080006d080064d03912d001e133638000803e3c800766f108c000c,
  0x1de3000043931c800440800e711bcec0801e2258bc00d20800f4f00442080ee324e0402d603148802ea05e5c400340a5c04300000c80620800c61039f588034095cd00024084aa5f00004880360800b8d005ea480500801115000fa480124445a800461910f4006e080014b00faf0807208038a70005e4800608c320003408005bf02a4f8803e21319c008a08012b3001aa8801c4e3810001801fec0001439afb8003c08000531fffa0806a088068100003c80860801c45030140806ca080080132b3d50c0172058e60000c5561580002688144007603874800120aedec005608050030010788046144cb40152080bd41000908813602193c0260b2c33400ee08002e70c7d1080900801307009b10804408010f3003368801825790800240a30700072029ee400240800c5b05003c802ab5f7b0002e,
  0x10316c00e20803cf10007988036465534002608022db03e210803a0800859015dd4803255d7e8007008000b5080011504d7d900503753e8001e0b9b040022080006d08001e7071749002408000e926b650800853710000a208549b9000064800c88120400160801f910041e8803c080018d0f150080740815da9001478802a1a4a6c016608012530037c8805408005ad0170d080b409b778001408113db000740801c082cecd000a6880080b2a4800be697a1c015808004c1004cac84e0306ddc0192082674f00023880041fe420000c0e85a8006c08008db238fb08020080018d018bf0803c08001a3080021d06ebb9000c29f020001e02a13c013608003a9066c18800c080401b03afe080720813fff0001bc800c2cd954000201a7a0004e08000d308002a1090c0500580800a5700c89480020802d3b009d30801c080cea5000d38802008141070003e880342a02d0001add7844005e06c9c00038,
  0x8005950312cc806cb7c63c002c08072ef0008bc801206de98001808426a70001e8808a08016c30121f4804816cc3403c00fa66c043e34bbd800168965a400020c2978005e0800fb300a7f480204689440064035214002c0859bc9000094805499ebdc0174085101900015480661d5b10001608043f100572480125e04a00012532d34005c01fec400160800883bf4288800e08009070da71c803c0800b511d435c80040801b6b009354803c0cbf04001e080f865004ae88006093e53300000c801e7548c0002a081b640072a33e180044080006b070000808e2557a40024b1f3b4002a07ff38003caf39500012080170902907c800c080119b05f874801e075f48004e080293f0107ac800c03d794001e080a8290001c880241436a0001a080043f034c6c802408032170019dc80a008006d9a58f348252085f50d0000c0858a,
  0x5340340054300d94005a080283f0c8180830a03276c011008001cd0818a4803a1f876802000800d210208e8800c02ffc00006080c3470001cc81620830ef5000070818a1b4494000208004690ead58801c08011470ad5e080c00803b71007620813e16a51400ba080012518789080300959d0002a080089b386ff48050085518f00007c801208006650029d8802a073c24001c0800151080037701cd9500080807ca300f8d4801e08064c7001720800c1139c80034080030508004c10125a101f20801f9900090c84700806caf00497c80185aa40c015008ee4c0036080017f0d14a080ca3e328c0032c948f8000a080b7c10003e4802cb28a24003c080d03d002644802a0800c41001db08046080007f08005e70210fd000c08013811a1aec80260e2cc000ae0802027015cec807c080636d00063c800c08021730010a48014083f533000064807c29460c00500822bd900073480280783e4001e080142f16ccf88006,
  0x3b004009008e29a300002482360227480040080035fcc2358806006d2a80042080bff300072c80080814327001d0c802a080067f0133a0800a08308a700009c8038080b0e100139c805e46db20000e549364002e08003a91688b880180801655000d6880569d997c001898e22c00d6080010f08001a30149710134207308005a0800b650ad494800a08001b100a8c080182aa9b0008a080266f0502ec806228d228004e555cac001086ea6400c8080328d001f248006a00460005e2b39d4071008027c5005fec8006a27388000408000c523b470804e355584000208042cb0230b0802409a3b800100800b150017888060080000d527ad881220800f310101e4803a080092b00c6f08056038ccc001c08013bb01413c80066a0800002a08000c11ff1948030a0a124012602a90000020803cb501ce8c800608b6d5300005080280800f1702bf20805a0800ed100e04c8008,
  0x2209b800420801f49072a6c800408016e50057b4800c3c24e40006080003b0e09e880aa1e9fec001c08002a10f966c802c0878fc500013480342d723c002c17db54000c080214f000cbc80160800713090fc0805a08013930029c480089ac8740016111630003c027918006c080004909ab00806206330400d20805293002d0880282553d800a208028610eeb9c832a08000a3a70df08138080009d08001078d69c1005a0807fcf01646480b011917c002e0800397030e70803212f734005a08003d7005b48823a01c9340022082b31b000c00810e0802fb3000e048060080063d01ec848062089c50b0000e08034080047f246588800e08e8307000034809666c7d0002808000d30386a0801a0802849000cc4801e08001a508005510193f1004e2e0e74000605d8d8003608000f10877648016080f4a3003c90800802146000de0378a4007e0f9c68014a08000650af21c8280080004f08000b31c3fa50120,
  0x9d2084007408009ef033964803610c4e0003a042f9c0024ddc75400060806efb000e58801406797000b8180000b35d6c0805a0838d8f0001ec80060819b3d00060080f03d1460001a0800a810033a4807208006d323afe88006080094949bed480c0149a6400760800dfd00339080a40326480532080098f05e05c817c1344040028080080f3358d480560801d5d111bb0801c08000a70164e8802a08001c900f0b4802c665b0400060805d55024400802808008f500d1108062080977f003404801eb2c63000103d84b0008c090328005a14a704002e0aa2f8001e52c2cc00023bec48002e080046300ec1c801408248d5000aac808208002ef00a0208048a08ed0009e0fbf9c0016080919d000348805408005295f7c00808a09f4e9f00000c807440972c0234026d8c01a2099228027808001a50bb67882aa0800859081d8c805008011ef027e74804e,
  0x83dd3f0004cc806a0804633023760807271e14c003208083cb0006588072839eac017a75850000fc590e78007e080491901496c852e080577d0017b08238080024b080040f009b410014081158000c1d7d000004025c68002a079eb400300800af10051fc806036858c00363e383800240d5ab0002c1b7988005445995000645b62a800381084a8002a080045500b84c80040800a31003ef4800e08001bb0137608010080004308006cd06000100360803bf5000b94800c08001fd00a80c800c0805111000f6c80842decac00080211b4006c51c4e4003a08002ab072f00821232a8e401420806f7d004d58836808008330024f8800c0806be10031308040080785900cff0804a02fda4013e080356f000820801808004073418d080240801181004bc880ac30d2f0000c080025902be48802c02ab60002e42c12c00c20851e59000040808e2e40dc0018,
  0x2a14bc0004094a91900000c807e037398004e0801d63128ba481080803ba701ebac803c080a7ab003e4c806e08003fd014af881320809a130002ec8402080a3a9006b00806008011692cbdc08082084634500003c806216aed8000c080049d00f820801c080eadf000eb88098080283d0021e88012080563300202c80dcb6d024008441f8d4004402b00400f017b9dc00040800a75113184801208000ef08001bb216d81001e5ffdfc00026f3040003a08002bd9634bc8054080c839007af48030080088301403480061632d8005606083c020e0ba9f007141e0768003209a6ac003408035dd00cb94801ea0fec0001208053ff00777c80260800ddb02e310800424b2c80056080823f00d9e4801608082430008d080020277dc0028081880b001a4c808a0800a8500247880260b9adc003c01f6e400166a9d280026080254b005fb4801268bb380034080006708002f50a5b410026,
  0x8034c906be64816e0800f43091c5880161a7e04002ac6f828001808070a5000318802c0d9610006630d3e40010092d240002080276b0025008046a5d9a4005a0f24c0003002dd200002c974fc0082085078300004880300803607000618804e0804bcb00683480728a718800d80801e49000918803e05bbbc003409c078f00000c800808000890847248028080206502682c800e2958e800069b9d9400d007b63c001e0800d3d0dab80800c080059500f70881c416b260016608002b3013ca4802a0dc2c00006085ba9b00006c8086080050b51593880120a5dac062a190490001e0803c43027104802e0806da5001968803c112320004e08000bf05a77480080800e4b04874c802a0803f7d003260802e0800c0700659480200fd55c0082080006106798080d45727c801249827d000240800bcb0018d8803008000950449288014080017b011b40802a,
  0x1336280058084068b000138801a0801e71039b9c800c1663cc002208001e7008d4880360805db90049748072087dc8001a088daa30000ac8054037bc40102b0c7c80162082d8db00016c803a08001fd007c80804808136e5000270800621555c0030080aa830080dc801e3260280024080059301830082d801e95001aa08000f10800329018aad020817c97c004a02513800241bd430002a08029ed00530c802208005d103646880960808c0b00336c801208090e900640880302f5f0800180431580056080016f080042500d5d5003a0dfa280048264378000808045f5000958808e08000ad01c9bc801e2b728000267fb3d40082088e60d000090801e08010690061ec800c0337d400360c4cb0008008001cd1f82f08010198db0005c080ed110001b880280f886800a408005cf8e3400806a0691a4020608005c9038d2081bc60a28801f208022a3018ca481f8,
  0x80037300954880100801597001ea8802c080103f009c70800a03d05c0002087798d0000c8801c0bf460000c08000f103a548805408002651a1ba0801804b090001e080364d005f7c801a080e98f0038c08004080017f03b4d88090587e08003e0802911046d2c80041826640032d5ee10000a094d94003c0812a2d00053480f618fe88015c11af00026c05d30802680801a3f0278e88138842628001208003e5018cb48050080006d025b648072084dffb00004080be8ef70400207cd02c005808000473cc024806008001370800139018ec500140802f4d00055480a00fe87400200800a7b5ba8c4801ecd1f900018080903100080080460804d51001f14809208001fd0622f080483ed340005a04781c01a21c126801800800f170293b880ba08089510015cc826c08011d10208b483288b5924001a0801ef7004d78805408002ef1735d0804c080d2e300583880180802a0100079880b0,
  0xa6e6af00000c820410ea8c006201b290003608000c5080031d0a8b4500960877c17000088800605dc0400a20800a67001f188094080067f004e6080ec13cd08001c0802f75005070801208ad63f0000b48014080d0810033a48064080061727755480e001cb7c015408009f511c9dc806c08000fb06009c80920806b270193188004080035f1e25508170080062b067390803a08001df932d3c825458565c019008002ef01a2748042080006d080015d083a9100020afc3c00601635a40006081a98f000f208028067d100062080156b001b8c808e0591900024729318000c08028db00213080ec080174108e8b880040802da902ddb0808a085bb110000b4800c08556af0000e4828a08000e5024ad080a6080009d080020901a065000e08002650a00e8803a8ea1fc008008013ff0043cc80340800281338b8c800e08036d1000d9083d0295d10015e5a1b9401c6093d58d000018807408000d3080044f0286410036080405d0027a48006068e480030,
  0x1d15a40438080035907256c800c08015370622b4805a0804f7502d19080280827109000d2080263f0094002e080006d026ec88030217ba800780d70b8002a0800335005b8c800608a8b8000c0bc6700006080093500252c807a0b1850009a080337900048c8044080c7730004f4801608018371b18d8802c0cc490007e0730040054080d0bd002584800a08a3e47000018806608000a326b3bc80ae080013304ca708378080f40d000ea0803e080f4c30003c4804008089570111cc82580651cc02ee0800c11a0f638803808006c500c308804e08012fd003b448006082f2db00020080068c83e4001c083c373000114800863cd9c002807400400080801d5d000bd480160821a8b0005a08032080006b08000e31d9535004801ea540084b42d44007e05903800342070c000241367b8006808231350005988060318ae800ea0800ae50299e480dc2f208c00b68904b000fa,
  0x3efdc0032080dbeb0013a0807e0f8a8c008e903468005a0802b3102763c80b403b13c002c08465cb000034801cd721940024080008902d36c80aa08013bb002d80803c024b380048223918003c09a10000228f3a9c00082dd8c4003c0766b4002e0801273006198816408869000820800e09024da48026100001f4055c080c60803e0503fdcc8030080033d1aa034805201d3d0003c08001d308002510349690404132a70032402c7c80028080016f08003d1028639006603849c0024080035962334c803e080041b01a1c8802808a052b000048801a080b33f0003ec805e0e13d800060802e850091d4800608035510006f08006080493d006144800c208a1c00ce2071d0001603942c00b44a88b4000e4802c000a80431f0006c0800e2f003ef8801208fa3af00002c801005d30c005008020470007548012027cb0019624342c035c,
  0x1a7c00018544650001e4c0f44005adc9aa000120da7540012080009704d5088050025b9800840857e3300025080b2080004f88ee4c8186a701c00002080289f016604801e08011fb3651808006313664002e30fac8000e080019100a2748066058bb0002a08003e5003c7c81b6080188f12c3708256756e7c001a0810a750002908006080c091005bcc80401c97640038080040936c0a48022734c10006818ff80000a080006b19359c800cd2fd5c002a08000ef00f60080060c099c007a08178f1001900800a1da4d4003208001b708001c907fd79003c2008f00012080062300961c800a0813db3000498803c08016150034e08024080064d010d288008783b480006080029300791c802e08009ef0092a0815e859a5c00dc080015d2e4c04814a0800905602e6880bc0509e0009c080103d0200188046080079f08031c815e08059e9002e6083161982f40018,
  0x870d330000a880140800e9b00638080340808f83000228801e0e6d6c00446bef6400104676640072080022d871e30839808006f7005620801204f114004e0804a890035608138041b9001260800c070079ac80880809e2d000ec4805a1d3ee000680790f0002210f494003e0aea10009441f4780018080a52b003bb8800618681c005a1a578800fc080007f063240808442886801520801ddb0a3a0c80b2080a5850001b0803808d5a6d0000408046080022d027474803c3d635c006e08059570008e0801e0800bb90433c4823808002f9883c1481ca0802e3700776080460802a13009b64802008019990436c4801e98a8a80046032e8c0042080c6b9001a2880b0080575f0018f882f40801d390017c0801808005091be050806a8bb5dc0014089f6850000dc809a08004c7004e60803c08006794f8f48801a080319f00229c8028080580f00030c800c080146f00174c8012080ced700025880b4,
  0x8007c9021e6480260800095080024b027e490064080136d003cf080300e0cd000322073c4003608001d3010c408114080035906531880d808002cf009e7880040378600024039678008604cffc002820f394007a08011390025a880220a937400364e22380002042d4c0202080187d03f690802c2a1a6800100e0d78002c080010d027940807e0802593001e1c801208029230053e0837809f830017408bd011000098800a08055d9006eac802447e0ec00500800407022e14802a05ab18026a0803bd100af7c80fa0800ed51f5ff0804208014a1088e0c8026080aa47000260802810000114bff30800c04bb8800249f6a5000300802cb701e030803e0804297045d6c81666c3df80060c41658003224f58c00188153b400040845b510001bc8024109d4c007e0809a4b003108826a119a24018ec6e008008a77532400160800071083b088048,
  0x24d9400908229dc000c080ab05004a9c800c0802fcf001abc802a0824e95000080801e0839b7700059c8040040cec00681a70a4002409393400425b30a8004008001190118088024080667d000720802c6d829800280800a61003b58800202f4f400540800a8503e0fc83a60800419008640805c08001af2aaf588054749da0007e08000670577c480404913c400860806f9b013e0880040ad1f0002429cc5800385a47f800180804945000c288054085597b000040808a05fec40064080397901efb48014078a6400128adeb800d2080074f06718c801808032e9000afc8012208d20003a03d10400361afc40000c4383a80030080011b42ea48827e25b19c00a006a0a4010e08022bd00681080ae02badc054c080026902bfd4804808001f31a6b14801a080051b012b7880420507a4000408040df001014801a0800419015208803a,
  0x80a32b0001bc804419c72c000c091c30b00001c8004080002f08000895a10bd00c259785000a81e866000dc0800133014988803604f89c00d8021e94007a080687101c298806008028bd018a788048096641b0000288076095311300002481b2321e9804121bb58c00140283f4001c027dd40074084e6af00004c802891e4ec006008032770018848008080bcf30091ac81560802221000d40802408002ab080049d00a6b9001808005d10f97e880d65b374c0056080e143003590803c1e53c80132080046315db14805208011d707c110800c080110b07d688804a080040900a73c8046082f3ab0000a8809008eb7e700001880140800f4d030f50800a0b97fc000c642f0c005a905bb0001808018c704f32081cecbaad4008c080046925637c81060838dad00006080740795080028080032900754880d8080010f07498881202fb0c8008a08ca32700003c84622f98e0000c08022850100f88032,
  0x254d48001208005bf005b8c80661016b800180a7778007a08000251bdc6cc142040d7001a0091aacf00001080a60d3ca4002437cecc00c838ce6c001c0804a0f0042248042c6555000aad9863401a424d4740010080029301c85480c60848f6d000318816a0803ca7019c1c80a8080206900338c801608004450bb878803c03d86000a408065a100036880780805227001778800a080034709714c80560ddc48004608004eb03d4dc8008024d1c00a204e188006c0917f0004c0800eef010b48803c080009d080024b1082a100240803ba5000708800ccb88c000f664dacc00cc080489b0004d4846a0800d2d008ca880ee08b254000c0a7901700000c81040805aa301ccfc80289d122c015c0800709a426bc807808574bb0000b4800e8e33780010080014b07f3c8800e1c1b9c00064fc270001e081929b0000dc80280803f59002094803e0813b890033c88016,
  0x2375280032113abc006a143d900044504ea80034080011b6d9980800c0800a7b275e3880261b6d54005402626c00a60800c89034878804408004c70cb860807245d40c012c020a3400eebe372800321979cc007c08013691b4a948068a8c854020213d53803bc083497900076080480808c1d000410800a0800283080080f00641500020784a80016080652f004ddc80240806485001644802c0800db700164c80300800071080009d3ab47d0030080728f000e9c80b2080a76f004a2880f0081500b00010881e01e50580036113de4005c08028970e28dc800604cf18007833c68800160815a0f00132c802408003f114c5ec801a03f560001e088937b00001c803a261db0014a0833dc300008481a601b950008a9b9c5c0334084c87f0002ac80620223d0001c11af48003808b286b000058801e08026c90011cc803c8a339400060803b810004888040,
  0x1f82480016083940f00032480420811b810009d8801208057070024fc80420cdd1000380a49c0007008004cf03c8a0838a9290f400ce023390004c0802467000ca880140811fed00343080521fa3ac0008080085900431c80b208001fd0263288020080070903ad1880a201bd84001c2cc1e402c608026dd01f090803c080055122d3c8800c300d000064a245d8002408c61ff000030801e08002bd08003050061750072500d30006c01fd8800c608002f5014a6c8002087a6ab000028802801d53800260a6b3400060800cbb00a7c0802406abf8001615594c012c0ce6dc007a281200004208008bf4c1cec800c08001390b2d2480c4036b1c01ee070400001c08001516f7bd88104080bd4f000140802889dc3000180408c0006e0315bc0010080b087001194803208000130e70e0822e01d4dc037008001b70156cc805a7ad0300024,
  0x259e84003e080010702b8e0830a02397c01bc0814f5d001bfc80600800f4f015444802004937c0016098aa87000018801a08035410067048016080120d0017e88030080e7dd0001088014ac4200000a0800b1b149acc80140b53fc00220800ab5004f8080560c457c500000483f406bbd400ea0800a2101f66880ec0800a7b00154080160800277037be4800806b594000c08006531dbff4801c1182e40066080185501ea38802006d898002402dfa0001e080079f160f9480482de20c001c08190a30000b4802003f25c006a080003b099078806808045310006e88258295828019802d1b8009a080125f037464800e03d3a80028080101f0043c88006080049304533c8006d6f1a00048686c10007804d5e0009806251000ea0803eef001afc838468f0d4003c08063f500047c80107b7dc4005608017e108e4908078087ff510000a080040347e80008,
  0x80065b009dec8018082ed1d0008c4800202fda0001c08002cf531c48804228c32c0032080a41d000200800669d55c005808149b100377480380886cc0012079190012c0800b1b4edfa88030080061704049880347850d0004e08012c1069384800e147088000a0c82a40080376e5c00849bb1b4006a0801e25111f4880329dda64000408025d9045b04801a0801a110e2e2880480a445f10000088066187b0402b8080134500d71485b8082462900009480060808957001900804010000650e1480803008008a50ada60806cd8c318004e08318dd00045c800c08abe6500003c801e080abd7003d6880120801efd000bdc802a0781e000080800dfd0502f0806004a8f0000a080494500339c8014b36d1400060801c73062d68800408028d509fcc0801ed528bc00f608004e1002e6880025bbdac004e07faf8001c08023b10057c0801a08001cd013354801008c914300003c80a8,
  0x800f47001b44801c5aac1400321b41480040029cb8006e0a546c00f0080023901619c82820800301027208807e01ca84000408012b300fe1c8050049c94001008011fb0356c4805421f6fc00300814c75000204802a025f3800140802c0f01c67080280803ec50008a081220d2f7400041dcdfc003c0800a57052df48098080028301b10c82a63ac360014408000df022b3880a0043e780024114a50006607c86c0020498efc00100802b9706ccfc803c080020b2a1f148096080035500900080361000013c523ec802a24c540002c080480b001c88804605ac54002a0822283000168805408000df03ca208054072af8000c08000c58a4620801409097b10000288018d2bee800280cf01800ae0800bc3003e6480240800b1105372480260804d9b0004e88064080222b00534083e60801a170033a48232081516d002a90808408901f70000d880065757240054,
  0x80078d3b8cf0804e080d2fd00016c801e0540280010080010d08002d701f5d900aa021704001803e0b40028cc72e4000608005e700457880740a5e90004c045768003c0801da7003840801808033eb0224108054080b2a90068e8802008000f13e046880526ba7bc000608016f7006fd881140802b13009870801a0812c1d000f14805208038d700b17882ee4ab1ac00e4cfb64c01b008082cf0001bc81f20800aab008f7080cc08001070100988026081c98d000094803c08356c001e082545f0003388048790c18004e0c274ef00000480a25a8a6800240800a85b138c08030287e6000280859e4500003081100807b1900091080300824d0d000110800a0313140014080131902e2748010027354007868a714004a537430043c6e59080066080156b03ab6c802c08219a10002a480540801fa500455c8048080220900098c800a0800233080024b016309000654ba3c000e088a4790000208006,
  0x5360c001244e508001814ac3801140800d0114384082e20a2eb4048408022b708b4f480440250fc001008000d30ae2c480021000b8000a0801d3900495c8048122c7c008a18a830001208054490095dc802415d55400240d53cc006e230780003c08000290bd35880308d30680054081717700010080a00800acf019bc0801e092b2a500000c801a08005db0091908042265654022e0a71157000010815403f2e803620800d8117f48c825e09cf937000008804e04958c0010028a04001e03bd900066081bd7900092480300a6d3e900000c801408c461f00002c808815342c003603c48000241203d800240801b7f006f90804808004b100a260801a0801e1700b7a480480800829006e3c80160801cb500711080b60802e5700061c8030508a8c0064051b4c004e9d38c00036080038f01349480ba080002b05ffa0805436f7f80014,
  0x80064d00315c804e080044f0442c8808a0264240432080016700a08081880460300018197fc00036079b34002a08001150800139031a810072080020b02341c80401c206c00060824a4300081080560811d67000764801c2d15e4001e336c90000c08005a7003768805002df38004606294c003c4864a4001808001bb45e4fc8018080a7590018b4806202fad000584a106001a00800e710183e0801808022e50009d0800c08008ef00cb98812608024d700487c824408157c3000684838008075bb01c64c80ee0804e17002478802a084a48300003c803c073f8c00840800e8f008a9c8020023b4c0076047418001a08023330150c4803408003fd73cf44802a080016f012fa88012021bc4001e0800167047ce880080913a8001e647b540024cfeca4003608096650109a8818a0801eef0b0d3c80140837991000044804c066b040060083476b0001bc80362c1588000e,
  0x8006497373a0803c08008210255a8800808872d100003880040800329004a70808c080970f0015588028091db4b00001880120800e5d00111c8054080033d012c2480300800d210324cc801e8e72800042080015d035ed48048080040f005ba4803008013ed0011dc802c02c73400282a9fe400606c330c00180802593003054802008028bd051c4c804e080eea30001e8802e6b6694003cdd784c00364292b800200b8168005e01b0840074046114006a22b5a003ec0804a4500b8a882e20cfd8400d899a3dc0004ba62dc01520801837003f9880960a576c000a0823c95000078804a080004f080010109443d002e0800ab53776e88014080363b0005f080b801c1a0002c0800b8d002db880100800a6395ef38801a080013708002ab00e86d000c257174006a1d58d800ba7f31dc00240800049a288d4800202ec780028080031d1900388014081c217000290808208556f3000054803c,
  0x217950001808017f30471c08066080443f012b9480061f60f8000c026df0003809dfa0002208054e900054c801e0ca9200132080722f011bec80420803edb0006a8800e0803aeb035a6482aa98f8c801e008007550220388354c63420004408026c9067408803c1e82a0003c08004eb004a38801e0802a89025724805204a0e8002402cb8000381929100018080c2930010a0803c4c9468004808005db3eda7880120d0a6c00960802fcf0078b8802a477cdc002208007d300c87080680be16000280e0bb000aa036cec0088024ef400800513f402f407a41c00fc080008b0dc8ac80fa0803127004b7880720806929001f7480504f81dc0004097bb4009055ffec009808213c500007c814a0817a8f001418817a082068d0002a480b40e2fdc0034080836f0004a4800608223a5000078800e04e17c00040800cbb198bf4802a,
  0x802eeb003318801e0a37dc002008034d30028ac805a08045bb0009f880102e62a800020800a810122b480180806467004bd48096c31138003c5b279000580819783000120803207ba7c000608049e10008f08004ba4e7800300800e8f31c6088002084be6300019c80b422b95c038a0f347802089ef568000c24036000c6080019900cdbc800e084b0c700003880120800c2f00dda4801c080051705c7e4805002adac005e3aad0000c008055b101b1808014080c6a10008a88060080040f0c3578810e53f804015408000d3080051503c295002a6bd180004e030da400080800313080047f00f77d002a08074b9000c8080900800557002c2080120818ebf00016c850a0d37c80016396dd40072031ed80002080317300c454800a080006705dc0080080a2f7000c0601670003008004ff15ce90805408028d5038a38804c080008b050e50804a12f4f4007e356a400028,
  0x80010f1c60b0814c59c82800be198984004406cd7c0004080552700057c800608000c5131a0080121a832c001e080002b08001df72f961009ca7a6d8036008001e700a0f882e4640360000601d56c000a084da310000c0807e023c1c004a0a1470006a08004cd03bc7c800253c4c800164a105400180800c6d005c0480e601a3f0001e38644c003408016f915fb94804a08017c90378c8809c0801feb00e740800408000adb64b28808cbc7d6000400e0ee0005008084130014808034088681b000078800c08047a5003600805a089ce7100002480260d0700000431b0d8001e080c18b00a41c803c0800c5f001e9c8074080b7c10079cc80300803373006364807c080002908003130973d50294083087100018c80a22d78a800368149ec055a0801a4d1b1aa8802a113ce4001e034828001c080242900315080a2080008b0df7dc802c5b001c00280d7e140006,
  0x41b6400707f200c011c0800fad00121480ae34b4900198299d200030023d80000605ea5c000408008db00420c800c080c9170001a480660e9c5800080800239080050300b1f90064,
]

theorem S0 : RSFrame.seg 52999857000000 52999857997382 0x410400000110500114000114100041454410015450115504011410110045451005545010514404000015510401400414410550404500110551514540154501011514510014415155554014544515114510105515415555514450555514554510545514510514540104515414540154555114515114014555514410514510415555555555554515555555515555555415555555555455555554515554515555555555555555554555555514555555554555555515515515514555555555555550555555515515555555555555555555555555554551555555555555555555555554555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999856991808 0x0 D0 7656 = true := by decide +kernel

theorem F : RSFrame.finOK 52999857000000 52999858000000 52999857997382 0x410400000110500114000114100041454410015450115504011410110045451005545010514404000015510401400414410550404500110551514540154501011514510014415155554014544515114510105515415555514450555514554510545514510514540104515414540154555114515114014555514410514510415555555555554515555555515555555415555555555455555554515554515555555555555555554555555514555555554555555515515515514555555555555550555555515515555555555555555555555555554551555555555555555555555554555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999857 * 1000000 ≤ n → n < 52999858 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999857000000 52999856991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999857 <= b) (hhi : b < 52999858) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999857 52999858 RSData.cov b hb hlo hhi
