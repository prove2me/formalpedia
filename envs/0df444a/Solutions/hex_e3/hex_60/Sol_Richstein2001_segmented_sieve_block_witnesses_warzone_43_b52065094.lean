-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065094
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:06.514194+00:00
-- url     : https://prove2.me/submissions/c79b5d6e-ceda-4d2c-a643-5ff08c693c35

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065094. Every even n in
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
  0xa73ac005424098400384ad41c00100801bbf00108c800606e910002a32db1c008a0800053080011b113e39004414882000820de054005c0800c9104d7748072080022d05b700800a089471d0000248038a93bac00408329ec001416e544000408002690c4efc809c4653b40134081f64f000124847208211a5000168801408027c507b16080360800bcfa5f6748112047910000c0805345004a88802a02198400020833a8d0003a080220800a3102c6348078080246709428481ce9440d001080912c0001801a250002c019b0800b20800bb979be04801209075000140ae5ddf000008800401c50000260801b59008c14801242bb90004608031f7010a94800e080127900af5880e4080035902116080120808a410060d4801802252c005835c7e4005c44158c001e0801b9d1a37e8800c0800469023470802e08022f7061ddc80320801ff300edd0962c,
  0x8d7b80010264a08002008047290007b880581000029a1c4a8803c08001d308001eb00bb810096080092f005a3c800e0800557358808809c080358f004100803408037f7003e2880d4080035b080043f006dd1001c0800755192e5881461b4304001808121cd00197c80b4080026b08004c7011055002e1139e800360802d890017f480060e37c000140357080022083c205000504805608002f9028108820a0801615004754816208000c508001df11575100040803e57001578800c040830005408026ad0c5778804a0e130400160800b9303ce8880620800805008c5480044cd304016a0802ce300303885880800191016418802809f498001208214450006fc802a2a2d30005a066e04001e0800f95376c20802c0b54c6b00000880280449e8003c223140001a45ac7c0048080f6eb000874819863f22c00a20807d33000968804c086e1fd00009080140802b3d0a61488082080111521dd9480380804a23001d8c800401bdbc003c,
  0x8003fb172180807e0803c8503469c8016745248009e538684002808000df012ce4800e08015911e2510806c18f448000403e190004ab3c7dc03c60802ddf021970808807206000180800ae5037a70806c394ed8001408006850125b08024080015d08001bb015869005e0800d013c35f4807e0801bd900b9d081589f3340001c0e0bc800144e1a600004080016100a5d8800e453de40016080152502e590816a1ad79c009c06bc14031208c13df00002080e4080111500365880280800a750a64b880300800ed11b72188066d47b94006c080933d00038480c00a48a1100000c81a00800d8100af6c802e081e9230004088026381a340024080083303ad44800a0800061029a008006080014bd8564c8006080e1f700025880a41f4fe0014e080413b00f39c8032500ce0000c086e3db000028800a0459fc001e080003b13a358802048e66800460a4316100000c82100801b65000d5c82a2,
  0x800c9501ecf881181d47c803140800125080038b03acc1009a0804e2b001dac8002080bd41004258809a23682c002448903c00380801ead00616c8012080aceb0005d8809c080023305f9c081f016d460030c080ce51005f28801426dc200004bea3b8000e0847dcb00005c809c041734000408016190044dc800c022254000e04e068001e1187cc00123f03e8000cc40c30005a081cce70000d4806c0867faf00002c8060097dd4000a0800089189810800208005090190b4803c080098f03e594801c352c5c003804b9bc004608013871c2900804e08000e5106704835c24fac4003003c6f4001c3f983400b604a3a8000417e3e000621358a4002e058f8000201d2040005e080068502badc83bc4ab30c002212ece8006c0801b2f0018908014080172701913880280cc7c8005cb740c0011e08038a700102c8002,
  0x295440002a0804ccd001fec80780801bf7001aac806804af3c006465c2ec016a080081590457082d40801b37006ee88006080008b021264800e0801a350146c080760804285002b74808c08e641700002c804c0e427c009202c780001c1b817800020cc6c63000004801c0c3624002a0800133036408807e1460f4014408002570be74c82d8084854d00032c810c08375530000b48012083fd0300004880060d7934002c08255e3000364800c08000ef023d348012a403480078082baf30000b8822608001f30071dc81e001e774007a1596b800300805ea50018288066080a8050002e4805408001cd0177d4800a698790001a0a4c54002a081fd3b000598801c185b50000e08030fb0099c4800602d398001c04deb0000e0828d950001948048cad284002408002e7112eac80160800e59005fd0800c1aed5800606fb5f800020820603000f74800680a5380048,
  0x1ab0fc000c080039753e274806408000ef0e1b04800e080312103f620802ec9479400180800e710016a4806203b170000a989db4007e36c600007e07df4c00966d051804a0080319102dc288042316ad4006c090dc7b00004c804e51e9600048030410001208002f51a5d9c800a080011901b0a8801803c3d80032080e7f1001b8c81622dbc8000700801ac9194e2080200805f990093e080100800f4d005ac0809c0824e710000d8807e080229d0a017c80300800dab004cd4801e06b7f000560823ccf000d0480280410f400c809b39c016e021598009a080fae7001a34811475149400e608010bb025ee081a408ee680168351e48006c01afb0004608009fd002ebc81080a3f5b500000c800807a224003408015c507a73c802a135f4800360802c4101427480060809c2b00c750800e08009073404ec800a0835e1b0002a0805096ecc00040,
  0x801693023d0c8044d5a574003cce5a8c00a6099a80038a0800101176c7c826a08004811e655880240238b000140fafa800040801e010035a080ba0c110400320800a61194dc880300814dcd001dc88012afc68400f42055240014299af4003608007d30c8918807e080e6c5003a54804e08003c70057b081d8028b00002654b624001016ac7c000e081352b0009f880160800c6100f3e4801a0809e17000a78805e080009702b7f480384c94ec0102066a78003c09ceccb000010804608c0ac00320802f4d00788080160a781400360800a67004158813a08037f700184481da0801f911310c08084026068006c080102b008620808202a714003cd255d4001e080064102fef88138282858007e0800dfd02baac801208000df0abfd8801a0800649072bcc801031eda4007808017950092048030178c7403540802d4907191c80b60fe9600042,
  0x809ea1002c48806a2093ac006c08000d304acc4801a08001df119998802e08002a10187d48036bb1e2000200800e17089c60800a080d8a100387c808038c194002802e38c000c0800481033c8480488e9b9c000c90afbc0068081f0bb000af4800c08012fd002c24800a08000a3080015d40ce01005408033c102d288803606c6e4011a080c18100034882640be0b0003c08000c508002230170290020082179f0009b880466afbcc002c0cbaf7f0000048052080025945f150808608004cf014c5c80d20802bfd000b0080e208010030256d481b208044830059088018080017fbba4388024820c6001c6080a42300153c814408053ff000bac8008097ae5f000014802a0440080012baf8ec004e080229f09f9c880d2080187d1b77fc802a03d450007c08aeb1d000048801a42b65c008e0811fab0001c880321c58d4007608008f501321882580828dff0009d88014080064d0319c08052080091d00adc480988e6edc0010,
  0x53e37400720814905000318800e078ac40088226164002408042550006fc80087a6ca4007002c1cc003c0801f9700090c80260809eb3001490804899ec0000a603f444009809f34c0166083012500070880a4081a101000430808844142002d20800c9d002be4822c04d73c009818220c01f6081b15b000e58803ea77a840042084cf3f00011880280e1258000e0269fc00640a86e40012080092f5814908038080039703128080180800fbb001730803408415030000d8804a0800c61554174800a08003473261c0812608001bb2ba484803c084aa40060080ebd50002c480240ea39c00380800265010b1c8082080001f5244008104d287280426080e983004dec8082081a165002388801a0802239038bac8034080118d035d54800c0800649007584804418129402163185c0007e0801b2518a2f48288306cdc00406077c40032046b100024,
  0x83988007e083ba4900008480a4080a9c100923c8124080049d0ca0bc802c7b575c001804e254001608be480030081df99000108801420b7e000607c0c60030c0800c9100891882340800ed5037120800c58e7880004080159100a74080561415a40028083555500012c8018083175f00015c803008799f7000114801e0851eb3000048806e210ed401ea0f29e8021e080076d0d21348022096931b0000188084081205f0003c0801e0800a7b3e8e24800c70a8ec00240801b2f00a7c4801408005c90181048006080758b005e908028041d600038080254306d5b0805e08005e700504c803805646400a0046e24008c08f40c700001481ea08000df0800833011239015e0803a13013754813e08001b708002cf01412102b260d39c01da08075a70003c880a20c8b7ad000004801c0801915015654802409a3ec001a08065e3000250803a0800a3d007c2c804808056890009b48032080101f007b28803c081762d000130800a,
  0x8954e900004080c00803dab05f140801c0806943008b08805a08012bf0fa3ec80205e2d2400160846db90002e8800208052c90093ac80128e82c000241fd93800720872b7500002c80480805abb016cfc80100f5ba40120498dbc01ce08001993eaaf880720a7192100000c81b2080821f0070c080b808060e90042f0808a08006df0141cc83d4081f979000e74801cb4d8840014329aac005e0a2ca8003815fae8000a666864002008335110003d4806c085cecd00002c8066080011b029b30801c44f718000208003a1202114c01608001c90573488002082eb310003c48030022e7c001e080decd000c3880c00800bc307b5a88024080072700b2c08106030c8401b61024f800e40801ff300b28081560827b33000a14804a2e40c0001208010850046c480060803b2d0242b0802e355e9c00180800139016dc480a40800ddb32b0e480a8085c7a900017c80900808f150002ec80960801231002720825c,
  0x6440ec000c080035b11810c803a043710001808001cf0323408026033064003408033670089ac800805d4dc002a0800773486ec880120819171001f3c812481815400962624d0035002483001ba08001d3080021d032635001208024df0032588258202068010e08001cf0df07481160801b2f004f608036080d603000394804025acdc0014c1eca400160479a0004e3b1b64001e2abc88004a17513c0012089f30002aa342b4002a0809103000268807204bbb400fc51edac003a08007f70043c8803e08281f50000648064080281b001194801208000ad1512f08126080103d003e3480080800aed05cf6c801608161690000d880260800b0300bedc802a080038f4e5b2880c4080007108001c91d9d01002a2123ac001e15789000a808027a7001b608024081ecf7000cd8813e0805b1f0273fc8408080038f41de4c8044a7b5f400060800419416188802408000df012d708018,
  0x437e8000222a53c002408007e1004c0480d003c894001a08008dd33fda88072295cc4039a548670044c10c228001c0f8a00002408004fd0b7e2880142441b00018048ca000ba0821ca300073c801c080038f547f8c802a080025700a6208050428fc0006008006c5012200812608035d5013f848036b8e65800040802309000fc080d2080327504d4b4800c0b0214008a080001114f4908014064c18000a08017e100399c803e0800b99002a288046082dcf500006c80322bd40800720800397003d94806001b994004c0800c9d00a01480540813447000eac80686753ac005e3f83280060080bde3008388800c0805db9000780802a23754c05a606d0e00290967840001c08001b7080026b009439004e08bf90900003c804402c9b40006027778000a0800035080010d07b835001208031610211e080aa0800df31b3b6c801c08142db002ae4802c47c33c0060,
  0xa719400160800bb9005550803c083b875000078805010000474b075880304d6ba8007808058df003de8802803583805c0080016f02b8b8803686549c001008000b30156e4806e08294dd000370801e080108700445c8012080c2ff0001f0804608100f100080480980800ae50977fc807c11091c002c0448e4003c089eac005e082af2500045081ac1280680018360fc800466e1fb400060379b00008021c40002e0804d830003e48012313d40009c08061ff00a15880025023b4000c2653c4002e080084101f1108036080bdcd0002dc80080808803000244805a0801bd100e92080cc08076c3000e08833c08024f5010610843608022b702432480b606a378001074548800a40806ffd000f7080580800a9f04b1e0806e0e6e24000a0801f990548d0802a1926b4005c0e635400461564f8005a080232905a5f4800e0802b3100e3d8802e0409ec0012,
  0x54ee400180803b89006d0481969d7d7800c20c5554011892415c050c080012500cb0c80220804dfb0276d8801408001cf0800293010cf1001c32a6a8006e04c67c000c5555ec0006021a48006c6336a0002a080017b15442480521e01f8002482482000320805c1d01619c800c3615dc00042babbc00387b77440094ceec8c0018080a2910008948020a20b14002e08001d30b85d8803c08003c704074080480808bdb004110812c0441a8016a02b98400eed5b1480462171a8c001208009711d4b408002cad914007e0802af1028dc0801e082294500085c813e0800b291789d88018080281f0039b8807e086fcc017e083b3230005a080540805411000588804a080006d207a1c805e08078d3000c18800c44f130002c080f8d7000a888004080010f017550801475bd88001e08006651d0974806c03c1cc0030081101d0017ec803c,
  0x623b8000e0594c4005a0806f1f003628802809937800621501040048083a8370003a480061d72480028080009d030048805003a31800183b3848000aa905cc003c096eda5000024803647a0f0002c08a8a8002a37c7a400428a5980001208056ad0008bc806608468b3000050800c0800463007018800c39392000780800cb500ee30804008010a31a5290814086a9d0043008001af011c1080121a9ed4004a08001cd08002410092a900300801093112948806408083dd0082508036676dac0072080035b01d2208074080044f0045b880940806f4d008a30814c0800bfb00a0e8805808009a3005b98802a2ab3c4000e4119b8002e080258d0548dc801a0800dbd0130d8803608072e3006544801205c8b800ac059fa0000e044794006008005bf02d1b480820204c000b4080059900481880081e99280046b906940002083ddf30002d8805a,
  0x8001a502c718803c081b2c50012c0803e021cbc0046350b98007403c430000654cd04009a080cf0b0002108072215a2400f89356fc0180080772d0010fc800a0801ca5003c1880560801a9307303c80ae080bac100112081c619982400560800a937e3368805a080467b000af483d01db5b400aa0206c000409dd34000244ee8c8002a231834001201e000002aa2345c001e0809949002790803c0800e5d00f648801a08039830383d4805a030fd0019ed69d240046265e18000608003df01e1bc80320b7ed800603dc25800760b5a4c000608001fd00a920807208107a50001748014083f2cb0000f480fa0802abb010da0808c0805597003088802a08021f501da0480b2139d100006080008308002b3034c2d007a08156d7000f508034080ede3001de8802a0801f5100d2848012080044f5df630808a18f72c00c60625b0019208004a901037482b2,
  0x804205000978802c080110b03a0f0802a080011900f974802808000ad01e21c803e0a62cd3000010804c459708002a0801d7500b694807208000df06ee2082584b56d0001a08040df005b54802a088d0800a83771980160080333500b958808c08007570cce8082ce0803fe9021e94800c069f9c002a01e828000e11cd5c006a036c48002c08034d30011f0808408013af046d988022080457702a56480600421bc0020080214900349c8030590344000a0848df30000f080b408047ed017958801421b0600018430e7002880265a0011408009050ca02880780802d71025e8880542186600082205e24001e0805d05000420802607bb9c008e2ddcf8001a080066500290c80ac5bf02c0278025cdc015007ae4c015a080094f9c0a98801a080011b15d89480280802065000924801290a4400018075570001e93fd5c003c29e3bc0012,
  0x34f00002a0800d1f127d6c80d6aa4300002408003d100ae1881b208039410014cc8040080bc5d00081c835c08022b70ca43c839678c2b000169347dc00660800617172f088008049148006608032cf0019c4804008002d79d1664802a08234b9000258802a0805cbf0080dc802a0815557000c60808c21d898003c080481d0014908022080199900d044814c069974000408001c900ca8c80320803b3900a678802e08009231a304c800e0ee790000a5af60c002c0803cc70003a480a6080dd690070388068292bf80024080d08100038080220802cdb0013a48162080023b08fb0884bc08000977047008014341ba8003c0801d21025220801e08001a315ebe48018080181d2023648064121cbc00380c917c01301c134c00020803b210044988004080148d002130802c08c098005a05fe6400ae0d566800525b84740012089315d00006080922bbf2c0024083f8ad0000ec8046,
  0x800359014d5c81da044cd80112080015176869c803e0723f8003c080c0f1000460803408005c90122e8807a7a977c00580803daf02a00c800224cad0023e0801c8b02510482340801d7b003bf4800c106074008a08008f501b7808056193a44001808fbe4008e0812a630004088008023d88001c080002908000a336f24100440829e090000e8814205a30c0260086c991000124823e5c7eb80026080093528e9ac801808554c5000074804e02a52000160802cb3007b5480b00803611001b1c8082682ef00278d50920003091dc00000408055a9000dc880920196cc000408009894aa7d48038081dcc50001f4802a08ecb800345e76a0000e080420701139c802408009ad0021948022081a9ab000138801406bd7000400807e7d00e610800c080a0bd0001c8809608106730016a4808a0800d3f27fbb8806008127150035b8807e08019cf0023048062153f580012080074f07c3e4802a,
  0x30cb3c004c57675c00080c4ef57000004801608000a7061c50801a02c5c40040ace2c40012080065b01b438805c4e586000120800b9909ee3480300655f4000427cbdc0032080b345005f308042088173300008c807608000c1147f00804a0800b5100db94804ca24bfc001e080098f012798805408529ff000210801a08000df01e3dc803608d8e8900007080600802c690339b08016080630500029480a408014b70015ec80b40804d29000d0480b2085bde9000270806c0801bbf01579882d00ad7780162081fccd0000cc81860800607003d0882ac225750005a084968100006c803e080031d00848080220800dcd01308c800e049360000a09321c0020027a9c003625cca00006072754009a080ad0500462080260800ed5018ea480427ca9f0002e0801945025efc8062107db0000c3855f80096080c37f0033d4801808c3ec005a0de48800700809c2f00cfa8815e,
  0x8001f7121db88044341c500004ad4e2800b0080d2c70069c88016080201d043cbc802a08bd217000018805a0a60c9300000c800808006ad0a05ac804e75d208003608159950010b4801e0800089080043f03500100240802c870006b88040080124700439880e0080820900065885ec08071050004e0807208012970190bc800e0800829004d2080a88309f000220a03140008080222b04af0c801208007f7004cb880900804ee902a8f8803008009ad13bba880460801d1b00a43480060800dab001d4080206c188000820800265c8d26480260806cc700823081440818e630002788016081893d00009c805408014b1011bec801e3385f8009c0836c35000060801808049d3027cf0801a08001cf26f7748046030e70000608002b300a2e48020080258d00187c8012080050902d5008046807744001e080496d001e788014080055d016df0800c081b90500038882740808bd5000690802a080038f01fb9c836e0800c5f003ca083be080328d010164800c08000610787bc8044,
  0x730940000c08013930074c8810c08007b5dc17f0817008018d9050f50818408004490a0e48800e0287ec002e080574d0062108024080069d6b6b08807408002876d600084c6082c5870000cc80da08008a5003ac0802a0800b8d00157480940e1dd4000808095f90071a4800c06276400acbc04b4009e38cc78000a4fb21c002c0800b150057c48030081ceb900023c807808026c30034b4803462f2ec002c036e3c002807644c0006aa97f00006080078d14d78c8002111ee0000c0816c6300080880040ae48000b608000fb080018d01ec95007008008710029dc80a808076210007bc86d408165b500016c802208000530a29d8805a4b9f6c00300806fd70005dc8002080092501ade0802a829ae4000a053658003203484c005808010a5037b848138080b3110012e4802609cfe8000a0801e25038ba480a2080049d0050d08014988ad80018086428002a080004908000e90f562d0016,
  0x800d0f01f8548042801f48002403b1f0008c082ca670003e8807c17256000f820db500010080014b00c390800c0c6c78000e08121430006948010080006d080009d083f7d003c08b085500003c80361ae3f8008002076800be0802531000f9c803822afe4025e0806ff7006830813e2ca6c4008a08b81e90000a08270080092301d84080720800ac1016c34804c03eeec001208a40b100006080120800065032424800c08ce7f1000024801a1000047757a90800408000e5365058c012046f14004e3393d8001408097eb00a340805a08052ff022ae4821c01b2b400ca08053950003c080aa0814e8700085c80d0ca4bec003c08046c9010ca480420580b00162080303b03b3ac82d6bd8e2000320800883016d848006a8a75001302161b000262aaab4001c08018fd260afc802608045770004c080be080001f0aa46c802c1c19140060083871d0004b4800c0927d4002a,
  0x76ec14026a0282e8001e0803b4500e11c801608002a50539a08012080003b03f4ec804809447c0026087160001008fb80002a082b64b0008348036080e6e300114080381346b00072080004703cd1c80580f8c0400629e0bd80028080023b00dea8800e8c306c0046080007123f70080c86543b0014a08019b1005a74803008008a50055e481740801ec503f52486400813ea100048c802608000e90125c8801e08002b332a50c80460800313087c00800c0277f800381a26d8009a587acc001217a1e0000620528400240800029080035b2946b500082b21640052080235903b0b88006534ef4001214f148003808038dd01eef880060814f4d00105480b408004270cfecc813009df14012208048f70401e0814e080003d10b66c8002080c54700884080460218f4000c08612d70000fc806c080006708002dd042aa5008008051d300038c80521cc6e0000808011a5014530800a,
  0x1d46c001e08077ef007c8080020800fa1006ecc809c2ce44401200d34a40006114878000a0800dfd00b0648012131c4000980550300082af7d54002c0592c400780800709028dbc81ae0824d07000c1880020801f9900b6bc8166080032b01a868803c27c2a0001808004ff0060f0805c58a78800060810e1f00017c8004040f44009e022b68003474ee0001700802851000b6080d0080003511238081564b3abc001a091e9df0000208034080033d005a78804a2dcdcc030c08094a50114dc801067b2f400262166e000160800251058fd480360801a35000af880560801b830036ec80840800fa743dd44802e0801163000f18805a03ed2400200a634c0004080007108000c71a46e5003c084cb400081e914c00480802c77001c54809a093e7001763749a403580889f390000cc812e90bbb80082d9dab40020a2f9dc000c,
  0x800f070484b0802408001d3080065b007d590030080085100b358803805ad58000410611000240c4758001e089da0f00008480ea151158001e08009a3235ddc80066ff0f0001e0800dcd0027cc801a2a5fc00042080283f0ae0c48028298a4c00020801337002608800a22fb6c0048856f14004e084b95f00010880120800d8b2f86a480a821b034035605ff180070094c08006e45fadc0028080018d14fd9c81fa0801ac910aab880c69e0ca4007e1e5a80002e0326f400120802b3f00180080320802dc506f9ac801009ff8400140caf47900000482200800e4b002d848078946884003808278830004948022080359b03f090800614d4d4001a08001df08dc7080640ae58801044ec6e000f4080035f02a318801808129b50036a880840459c0051808031db000a9080ae0811c3b0046f4805208010c101c890801805d960000822d750000a,
  0x35d80000060825eb500020c8010080127901a61c802a08030d101b480801e0802e57001014800608007c300388881140ac470003285f6cc0042033ce8003401b9c0002a080a4e10004a480180801b65003924805608003c704a4b08036084f6430001ac8282080006b0d322085500800bcf0cdc8080a20800a6301da3c8210080073704ddb4803608018371ba11080260823ea30001e480162db7a80026082a3b50004b48060536bc4001608000fb080030509e70100085b3db000100808acb000ab08018c0d9e0000e080da1d004c4c8006357958005e0800ad9003f54802a0801633000dc880500800dc900e758801208001251280ec80301be64400580800665024d5c8072080058f08d5108080080094f6d80d0806602d1e4061e27da9802340419c0002a8d4cac00402873f400540800f950012b4801208120d700492080863e22dc001e0866115000038806c0ba3800058080dc610062708030,
  0x80086905baac801a081be170003e8800a40c644001e080062f0044e8802008007b50266a8809c0f7ea0003628885c00ca28746000500800167399800813c0803277055ed8801408278a5000320816602ba94007e08000fb066d388026189b2c000601db4000400fc840051c036a380134081662b0026608024080cbd70027e8803c081000f0000e0801e0801f9103d6048010080010f189ad4803e111b080016085000900018c8042080002f092a18806c0800955008100802a081723d000384801e80a570003e08019970649f480c6a2d16800040808ce90119a080cc70a5c8003808f991d00005881b408002ab016ad0803008001af028170802026287000523a9cd40002080655700b5a8801805e5f80006080d68500103c803602110000fa2b818c042808001c9081ee480462b5e7000980800fd301df00803c0804dcf005df8812040ad28000a4ce3b4001a,
  0x478834007811728c009008004270598f48064081d37700011480120800dcd0161708014080096b2cc2e88004080af570073208012080023908006a300afd5004208015d70940c880920800f5b07260480460800745282f18803008003b900fa98808a05b82401e8081de81000d04800a94d9100056080060d0fb0fc809c0802aeb04720c80223e64180032049f1c0004032274002a08003d10055c880da08002d702194c80f40800c610011f4814008024790068bc825008072cb00113480ae1b225001442189b800629951c4001802f804001002b23c004e0921223000048801a04f6cc004e080321d000ba880060800d4f1243248048080152b000e9c801c01a19c0020034bac010c0818a9d0007ec8174081449d00146480ea080009708000c1033e41011cd45978002e08020fb06803484d62c8100008802d93000de01c85400120d6d70000223a9c4007808081190037648040,
  0x8004191784d0802608049ab00a7e4800c080021d06352c802a0803f3700abe88028292f08003232f354001842f364000615fe080004080048b028d40805008ad221000020800a0800d2b00b2a4803808004c700bc6c810c10ae2c031e08015bb0018d882ee0800251030264800ca232c4005a080037716a9a08044080029305f168800c080064d408380800608001cf0627948024080ea430004048004080395b015e04800208043b50060e0801855b430005a094f3c00460805e31000570804a04c7bc00ea0804fdb0034d880b20800f0b0014dc808608e9d800a801a76800104063380072080045d8b24ec80260804919000848806c04b2600036080a3090011ec802a02066000aeb2578401e003083c03e2058440017c8c286800520812fc10010bc8014d9006400760803fad003030803c762e5800120ce7fc003208034ff02e9f08076080047f005b14808c,
  0x806caf00519080120248dc0002080ad450002f8802205ec5c00384ee47c00dc08113890001a4801e07e90000320803c1f00ec548016080013d08003a9010a1100f08b2ab0003c08d86f70000188024036270000c62b308002a22c8b4003802488400ac080330703a764812ea610c0013808006c500d310856a0807211001aa4803008002a10257fc804c05b74c00240800557013434802a0b9b3800480808c8f00ca68808c08024290037c080c4251fe8003c0855c000200800443019b80800a03cd4400121f5978002a08028bb079c44802603cfc8002a17a4cc000c0ed3a4003a01bf1800f6109fd40018363264002a83ffe8005a26565c022a080061f06161081d8080011508001fd012a2100f805ee1001ea09ecf40024080024b16a73c8024080118300189c802008018df002624808474ff0c01720337e00198,
  0x34438c00e808032b70073ec80321a5280005a0d990c000a080023301e64880362efbcc000222de180004160ec000140801ca30046b8804208018c1004de4802805ace402caad1a500540167a3000180801b7311790080020800b29865dd4802e081f1410001e0804a08010a337c60480129d9f4800122cc2fc007c0a9b2401e80803ea100affc800a0918d80024080107b005520802c080017f00c938801c080183501455080325986fc00460800097080032909ff61002a08001af00858c80020fe908004208735c00040800f310363b4800e06b0e00028a845900042081a4a70001d480740807d45001e14801e3225f8001208046d5043174806a01dc700044080ccd1000bc881b0085bca300012880cc07b4700126c464ec034e0801d2303d31882707ae5f8004c08005b399d710800e080991f00518c803a0807dcb0030c08036168fcc0042,
  0x100001752566c803008a159700003c802a0800f4d001320806608049450089dc80060812815003c788062080052f0069bc80820800233abcd80812e0800a93003a84801808007cf0083448040080013d916a34803808c61b100004480f404721400420806cf50005b8806c194f40022e0803b8901019481260800f07016458830260853c00ae080385f006b9880400801003006468800c3e9a600090080007f08000ad027301002c082db05000058800608028db09e5c4807e0232600012080132711a4dc819208dfe8003a0296c4001a3e9c50003403595800662d7efc001e0801511046ec080607f3680003c0806dc3001c388048082959d000078809e08053ff0169c4800c08005e7015d24806c08009c707f714801e021f1002a408000e9045f1882900483c8001cb03eb0002a080234500639c8048080014b080033506c66d017a080009d08002bd0c055900500d1df80028080019108003f102ce99003031afe80032b5198c0018,
  0x80011513dec480760805cc30005a0807803c2d00018080008908006fd023701002c1b3958001602475c00782e85c40200039ed401960f38a005cc0cf928006008036610026a8805e074eec001a0804d1b000ae88034080011b01f950801808001a5080025700ee81000611e734004803c33c00443bd0bc003c08258f100006480ac0bb884003002fa6c00203367fc000c026164001e07e4180060080420704c658800a07ea2c00362c203800380804eaf000398801e080058f0a8d04800a080010f3bf5388020084cacb0002d8801208f4940070080135d0dd514800808024b50008d4820821b0c400fe08005950056a8806a080018d2a9aa4806847f47400dc85c19404a008119a7000cac800442342c0032081d591001a50803008003df0d6790801235560c00549db07400600817497001a3c8048080078d56c584800c0ba04650000048064,
  0x800be100aba8800e59561c002408000c710b394803408072d700030c807a05f4f800c008005110a38f88036c27f8c0034080359906041481221789f0006c0c6f28046c08000df015540815608023e3014afc81b80800ad91a227480e208014e322dfa080360809793003e3480080807f4b013484801608000437dbc68801a0800a7b0ba614804808001370310c480287249bc0008083679d0000448006ac358800061bdfdc00305b685c00184800c400060d3760004808045f5022970800408187c9000fd88030050a480006121884001e080023905b02080320801723021ab4806002d304024408002590f0c3c82c0080060d99135482c2080019100a3b08014082438f0010288118080085d039798809c086430f0001e0800e08047170045dc8004069b1c002402868c001e08001df00eec8806244de740006080253d034c78807e08db0e3000034801208d868000c08003a105f8308012,
  0x2a8d0005a081406f00011485420e8a08001c080217d005e8080060872233000114800e0b06059000008800408013ff00243080260c2524002a1f5370041808001252122808018080118d1352d080300c4d7000200802cb30297d0804c080076d0085988012119c9400b049481c00220800a850b175080680800c891ab480801c67e468000e108b44009a0800821006258800208006f1068254801208565910000d0803604706c0012085622d000140800cc6eb180024080090702fae080d208020b10074e4804608002950079b082f42824f8000e13a11c04c008005270ef3ac80ce0888d4b0000508018080478300aba08082080dcd5001974801a080074b10f1a8808a08268c10006d4801eb7f5c800520857c3700003c800c43adfc0006061950003e0800cbb030a84802a097840000621bc8c005a0800d130027808042495bbc005e080b9f90054c0801e152094001e,
  0x54674000c0de0f4029412b1ec01262ab210000c0639e8008e0880eeb000054802a0800101021978803c08028510295b0801a03d7fc014e290be002f6083e0830000ec804e080080f02ca8880401ea8a800500383480004035790000c190fc8004e080044958086c8048080008b08009fd01b4a500120805d3d010ff8800e74fbc4004e98a2b00046080013907b71480cc08018f50092dc801acff50801b6080df5b00069482a0081758500100480a20807bb30022588066296e640024080028703820c8058080059583523c801e0822dc50006a8809208024bb0055c4801008013d90070bc80f20814e8b000220838e080009d0392f4800c056e44004447053400101b24b4001a08001a502da7080104b5730002a4363d40002492b380064664830001e080050b0063fc804e08004c708004ff002e990044314570001208003295bd0d4801e080018d011e308010,
  0x8e0219000010856a080005926ee7c805eb943c0001a026764000a0800071080009d0c6b89006831dca800420957f400582f9b2c00384986d4001c01de44004e0803ee100069080360800bfb01793480120256e00066080808f0005c4804a933f4001560800b8d0353a4800a0800db733cc00806808006cd0079108046080012500e1e480601084d40048083f23f0000848006080133721f648802a08005bf02d834803216d69000961ad31c00720800fad00328081cc08004c1003a68800608008f500585c8008080ae8b00bce48028080ab890055bc804808035e7005064805a0805ad302401880300800af11c3878800608ed34006008005150655a481700800cf70085dc817804857c002c072d7c0034064f8c014a0802beb0434b8800201ea0c004e772dd80054080c2b3001d20809a08029210097d4807a0800139044b8880460801fff02f3dc802a02e2a8001a0800a61092c9c8054,
  0x8077710003f8805402b090039aaa8b84010a2498980016080425500054c800805053c003a0ec4a8001a0804f75003a6480040801241060f3c802009a2de3000014811828d4e400a801bc0c026608024c5018490804c2a007800480801159016698803617ab64004a282898007c1b0090000816f6c000363e7ddc00180801d87004cac800c08001fd21ddec804e08003b985ab7080be0c7314020c7b8344037622cad0002a0800b6500648c80020d41b800060da44c00160e7720004808041f9006cf080b6085936b0000c480220e74e001ce08082df004c2c806c081714f000d8c802c0cf41c00ee08000b30f35e88050080370100615880b20800623004f448054081162900450c80380800c110243dc801608002e7006630805ccde6b8017e0821b7500015c80c2080f0d90006c88048632608000c02c99000460302c4007a,
  0x938fef000010806ad3df4c008c14990c01b60802969042b48817e0894c1b0000b4804446280c00049d428c015e0804a4100ac1080b249401c000eaa5e5001a2047f6400260802a6d00e920804640b834005a481b600020441020010209c079f000014801c800a6c018208005fb029560805a765b140004db3e3400420553e000900806899009a80804208000b38e023c83927bea98002808001c900d2a8800c0269d0003c1c6d58005c0809dc30005c08042080292304297c8016026250006e08d53f700001481ec051494014893d6a4004a0802861052a4880e4080033b006c10816e54583c002a2edec0004608000e901971c80264377c800400803b810414a8802408000c52f81a0801e080ef4d006bc4804a532a30001c0798d8004e0802cb3000594807208002951fde0880421e7c14009c0801ae3001c8c80c2,
  0x807187002f04803291a93000220800853a536e480389ba92c002ab2e2d8000c1ff570001608005cb3faa1c800801a8ac003c0802add01763c80be08084f100a0e082180804e8b000cb0819c080de7d0002588102082168900080480f60845d6f00010880e00df7a801722c157c010e0554b800d4080115f0123e0804608016e516a094800e08458e100009880060b6fe40004054444008a27963000380800859085760802a08000711385bc801e08002690085708012bb3c3c00a008001750361a4815e69559000660804fff00b84c812608001750e15a880fa09bb8c0116080050b0c8d28816808230f90008a8800a080c81d000324802a08010c102394081be06037401301896540014da0c5c007808c753b00003480a00abf3c008a21958800300800d81335928803e0800175080017f045d050006d94350000a0800d13008acc802a080348b003e58801e4a4ad4000e,
  0xce4014006c8512ac0168291de4006605ec90061001ebd0006e08001cd041ccc800a0801b37000ae08020093d23f000020801004d5800014080ca250002088004080bc7700093080aa7388b400360800955002ed0802a0804b65031ccc807008004273d34f480600802903014acc801a70e98800401c1958000699e55c0024080163304a66480724cd6d0007808001cd02a5408012080233312239480020805fc5001d988036080044500f5248016080016709ba00801eb2488c001e2ad0c800d401c72000ee08000e3080026907e23501ca023150023e08571c015645f9180024080001308000172ffd010096080077906903c8026c5d3b8000c08001f30494308018080a6cd0001c0809008006d91958e08054481fb801963c4c14016408052db0004048012ca58e0000a080bee5001d1c801208008510044e8802c125bf00004701e98000e0817c57000c34804c,
  0x8000ad09b0288072080280702bc74802c0800e1703aa548004080365900066c8006897888004808003f581eb38804a08006df109abc803c9ab23c004c08077d500047480800982be500001c80ac080bff3001374808c080253d005ce48028084aab90003fc808c080c98f0005b4801615039006a208482a70001a480720803b1b0009488018285288009c022f20003c20a1c800149d8e8000720803eb9000a2480de0819ee5001220802a181c340012080684d00bf6880180801931004a1880402ce00800562e8a8400220800c4100eb688038080202901ed2880a0080c3bf001008801a0a9e5c005808012df01fac4802418cf84001a0f8318001c08038c500fa80809c08030c7013cf88014d9cde0005a8c524c003c08006a300fa548012080fff10007908012041f3c003a08010e70045488036129c5400320802db501c58880301518c800481b8c9800300800aab20b3b8805a,
  0x1a225c001208002c508199880fc080079d039a00811405a2380034024450001e08d5040062493010028203dacc016201ffa8031008021dd0026b8806655c0bc0072089c2e700001880060801727006b9480080ab13c00163bdb70004a096d64003008067370007248058081279f0001a4800c415854002a5e1b8000300812a0005a10329c007eb96df0000205d64c009a12a21800140805e9f022df0817a08041110060c4802ac0ada80040094711500001880201509c8017a3d422400e802010c00120b4f6000420986dc003207d5d8005a081e6b90013ac801c0802fed00365480324637f8004c3604b0000662330400086a3624003ad3a7c0004ec1187402de08060650004b8817e080ce470001bc824813c0ac0004037914003208009ad06b0b0801c,
  0x800dcd077a9c801e08011c303c5a080625d7b440024083522b0000ec807208000f101fab082d6080013704599483a20e4a0000820864a290000cc80320800b29004d388006976544003c0805e13013754805e4383d8003008055b70032e880840809f61006210806c080030500a218802a08012310072848056080509f000a7880cc7e2c8000300807195000260802e2e4d2400140a71ec002e08676270000c0802c0800511081c38804010d65800240827ccb0000608020100d6000a04cd2e0000c15e8f800125703b400e006ead4035208001251db20081d40800da30026588132123b04000e08663df0000f8801c01bc60000e95e66c00240804091011224803cb0921c00b80803437002b4480060587280096080009502e464804404bff4000a09108000500800cbb0151a0803c142a48004608004eb1238f4808c5a43fc00280355bc002c,
  0x80264b0320c48060426ffc020004bf8c00fc4c231402da4a5f200132531474005608003b926f770801008001f7017250805ca52db8003c46c78000585fd39000260802479002194804619792800180800b031b00d880020807e41006bcc804c0805f33003714802a080015d997b48802a038154006e6c92f800180ad334100000880660800d81002bfc804e0801ee3007790806a047ae4003208001bb00ad188672050344001008046cf01541480320e2e50000c08013491586a8803a0801ef7001dc48032080013d049480802a088478b00001c801c08011811bbe44803e34f53800420804285028f4c800a0800d790025e0800c03fa9800fcba35d0001208009050025bc80980800f0d61ede481b4082d2a50000fc800208019ab004150801c09aa87500001880186a02a8002a080061f0bc58c804a1b1640000c0802903000578800c0dbd9000240800233080035f006a490016,
  0xbb0000016080059f12eb4480240803dcf01188c801e3c393000c80824055000640812c081187f003db883ea020074007003992400069d94280002039d6c006022a6ec00040306e4009c048144002c0b9b2401aa080258d008c0880ae080055d015574806a03c318001a0822dcf000314800408034af004c748002218e780034080008b08000c10beb6100120801df5010f2c800c0803c110006e4805a08277000840800c83007b188092bf746c02d008bc8f300001480820ab720000e0800065031054800a0821ae50014d0803008011d10cdbf0807e080206500438c83120803b2d01a190801401f508001232bf3c0012029cc000a80453b00022028d94003208005091bd468809c0801b41004370800602ac8c002e021228002c349d900010080044510c2f0803c0800d03522498800e08701dd00004c80d6080454901a2b081640815ad9000da880ee,
  0x80063d006444805cdadc5c005a080094f0e49f88018080006b08007c9027b990076080085d52032c80486d385400320fe87800100800257302f28808c2f8550017418ac780166080208908be0c80140800445003c148018080132d00bddc80220b466000600801b8301c4a080c69e8f7402060806a8d00282881ea08019330094d4804a08001fd06a7e0803a128724002a0800c5b0090a88018159798000208000c10d7a648058080146b000ef4805a080016108001f7105c01004a35b7bc0024b63914002a0802c0f05d070804008d7f6f000030807208003a1067164803c02c87404702d0ff4003a08011a70fb2e08092083ec4005208013af02bbd8801ea5425401100800be100772c827408117130033548086080c635001808800a0809bbd003e04809c07245c002a0871f8004408020c50038e0805a08010790136b4806608006a30060a0803084b9800012022294002286de88008c,
  0x800199061e54805a08003c71a94608026cd47ec007208023d5000850810e080019103e5f480e208001bb023130812c0cf798000e08070a5016ec4802408005e7004624804c08ba89500006c80f0911c04003603c570064210dd6c00026d2ea8000608004630098b48016d04a3000141cf95800523d7514003c619e54001a07f858004808828b3000118809072c98800420800f4d08e4a480d2053660000abe38cc0002563f7800300800a2151317881081f5278003608967c700001c809602de00004608000c702372480566cbd9800303584380052242e8c003607f1b8004208018e5000d4480960807c670103988248180000b8160988124b3ee30003c0eecc8014c080049d4a7dc0822c0806ddb0002e880185e7808007e15d53c01f40800f7f002ffc803c0804e19001f0c8052090df8002a01e1440060,
  0x8cecbd00005080340800101409a2880200800eb1056818821a5e209c03900800d3d03c954809202d550010c0801ca30257e880140802ae3010b10800c080276b002d28821c080035f01400080702d4da0003002ea400008361ed00088080032b5ffca0801a050dd4002a08003c7007e5880642e6f50000647849400321ab4600070080e311006900803c08039e500052880264b367c00b408727e700003481fe081fd0300009882e808008c30349e880ac08002cf080030103801100420887cf700003c80780804bdf01953c800c080090500528c804408006a10800805002b85004608033830357f08012080006505853c804808275d100012c80983814e400060800a6100242080a6080040fd08b7c808a081834d0009c080f2db24d4012a08002a1035418807408010910d2620800c2ce5e8000c08030d7024230801015f3f000205b1ad0000a0801d410021fc800c0800dab0287dc804e0a5bb8004e0800407007af4800c,
  0x8012fd124f94805a1cf048000408a96b7000030815c080380b009f7881f40957fe7000010802a5efd5400064a9390001209164f70000448036029620000a080115900bdfc809208009254214f8800a080ce51000114801a19a8a0003a01974c00120801297077e98804a07a7dc003cb3cadc00b20801a1103e658805c0800617043060807807fb100004080b983001e48812641622c0048080116f01fb84830008000e50127ec825a67a198006a1d01b400e401c08c032a361278000603d05c0008080722f000bbc8006080074534fe808042080722500190c80066a4870002a0800c8901a23c801c12276c00620802f2901c1e0802e0e532c002602a47800fa08f4fc0042080031d00738080140802b4f0055b880040804c0f0008d08110365b7000d202dd6400f603fca000049940980026c7f9e400160877dd90000608038,
  0x80013908436c805604a720001c02ba2801a408019fd0f70e0826c0910580012080cb5900035c801c4557fc004208013270022f88060080064101e34880840a602000b00e56c003167d9cc400740cb2f4005823250c006208007bb002918804e080061f461e3480280889a23000024800e17bb10001005d2d0005401fe1800480801da5013a58800631f59c00260800595032b00806603b8940018080b53f0014d48036223688043c02676001100820a41000b008046089cdc0038080689f000794802a0495b00238843b40013e03abe4001a08198e900103080180a1de00024080685d01edd880402e0ff8012808003050daed8804c0815d37000c3080320803ed70003d4801e0824ab100019080344d8428001208388bb0000b4806627bef8002a080410902d894800e0476780022b905440048088612f0000548164,
  0x807f150036a0801e03b5340034572e5c0008026cfc009a08006df7ebe3880482dfbe8002408000e90100e0802008004491aea60812c05d7a802080309180062052864014e1838b800541e66f0001e838824003207cbb000a0097fb0001408000654e8818806a0800c9d00c234802c08289190000bc82a0097f7c00b208001cd08ff58803c2552a001740810e53002418800219196c002a0800049c5f920801c16d1a8001a080065305f68c805e080368f02dd68801e0801499055824805611b090007e095d7d700001c800a0807fb50105c08012080034701823480a803258c014008047fb024e8c80c6100004f07a9c081d80800eb101149080c8080007f202100803c08612800e808000df080046903f3a900240800c8302595080c208002950057ec806c0800281006bbc82202b9ca400866aca38005408007ed2729208028080bc41001350803801e9a0000a,
  0x81560100012c805a08001af00ee2080362cc9c4000e14ea98001660ab6c00180992d3d00000c8018480000365491480861e20c0003008636b50000a0803c080051b004d0880280aa7a80044c24370008208009890178ec80a4d36d0c0010915cb400140319540006182e7000c6080403100113c80342d0804007e4b0f00001e080004922617c800c0804bd900063c803c080132d0068f481d601a398012a08008e90069b4801802985c00860825c3900006880403a6368003c080001d08000c1a4f4010050080ecc3001b2080300800175080028300cd010076a9b81c006008046d5000b1c80da087cc0d000020804215db4c00220608b800120aaab4001808001f701d30480740894add0000dc808467c4d400600809da900349c81ce954d1800f00801807002eb88142080443f00033c8012093d5000362871cc005008049df0004b4804c080084135daa48116,
  0x8f3e27000030820a72d1f4004a0be85800d216bb5c00040a36afd00000c800208009556d6868801e0816a0b0000c4801c08000e30f6a5c80122d8ca000628e34cc00340800dff0b4294800e08461cb0003b8803c08000df0800139029e610186412f7c00c60802ce10161a881c8103d3800c4080002f04bed08006089cc1700003c80840938a8b000024802612c2300034081190b00055882f6051fa4004607215000026e63bc0016080074b7c1d008074081e980022080004928cefc80180801a23043f7482d2299000012c067d180036080050900333480220804fdb004fc88024bec2f00060080011b01a31080e051f2500018ccb6000046080161903ad1c800c08004cd039e7c8032080535d00df488036080b07b0001ac805404dd94001e080b08d000628800a0c4b0c006e0835e80040218a78002a08f3a0900002482540857e470002bc84e40812a5b00204c8030,
  0x8000291474e080840800a81006c788062d30bbc001c0800443003a2c80180800b29006594805616d5c0005e080159b05bb0c80140311540006080085f1ff670807c0800e7d22b22880d4080062306ecb081780800493014dc0829c02d0b8004001a9e8008006fba8001c080069d008670800e4de424003a0802ba3009240800209d11400280e5cd4001e4b99f000060819a8900009c8002081560006601d9e400c608006d30ab0688244080357100294081e2023f840010080020918fe4c803608027d101cef0810430fe1800060808eaf008b34800603d5d0000a080c2bd0007ec804e080142f06cc60800609304e100000c80140801d7b00098c80f40800869100c1481c808fc4c003e08003f500d048803408072cb0050108048a00680009e07526c0070080102100170480b0569104000a58a610009e080a907004f84809a0800061033d80807406878801e4,
  0x21588008a08001b70888cc803c08084e30005c4814602c00000a208001af01ecbc81ce07a720009c21d3780046291234000c080812f0004ec80500c7d6c0022083e9d7000060808a6a7c4c008c0812a5100013481180810d27001b3c80425f148002cccffed801f0023b68002c07ded00006083486700067c80160807087018168800603d1040002257948001e036f4c00820800a1331468880b6080033703211c849c17742c002403a02c0014d8ac7c002a08001332ca4c080040802db50011b880140805c4b001010804cc23c88015c0807dad0009c0802418dcc800b01972d8003a0804c55017d9c807a03bfb00130b9df3001a40803d7500f5e8806e05056c00060801fbb038ae080760800d2d002f34801ebd81d80038628f880018080184d0f2cc8805a3fe18c00a6080010708001990ccfa9028a09da9c01d2,
  0x2b12f00006080153d00ee84806c9b0d8c00a208068d1001d38807c080606501ef30805a68541c00260801da7001150804c0596b800720804705011154808a080008906ae00803c279d68010e08be84001409b80c005208000e3ca66208008265ed000540a022a300000880060921d11000014806608c69b500007080c00800edb001e708006083270b00026c8052092820009671049c004225623004329043d4024e08004fd7d50708034082abd50005e88018097c3800200813d150007a880ae17faa400a608081b30002d080080629200048d09b7000043bce98029008009c70017488036099094002ed1ef20001850f310001e0569f40008080011901c84c801208002dd9d9180801208002cf010dcc809a0800617004908808cb54950011a080850d001d2c81961b43b0006e0964903000014800c062c44000a6631980048,
  0x627e0003c034e08002408014330170e08016080279d00fa8c800c910e54001e224a60004e080007f6f8b14801203396000320bc7313000004802208037c902227880de034c14001e08000a3bdca808042080b4e3001f2c80fc08001af026e74801422e47c0016080b6830003f0800edacd740034159294058208000ad08000c7016f0902f008a442b000058801e02c98c000a04d658004422c270009408e3195000048806814432800240ec330002e08000c7080016f07c2fd00260802ba500230880240801369001dc0805e0836ac000809ff4c00401acb5c009c02fe2c000e08096fd00896080102800003911b80806e4dfa94000c0804c0d013324808e0800de511ce5080120535bc003864f9e400960800d0f007d90800c044bd8000c08003f101ef80802a08229810009ac81180809ac700f42c8050292d9c031c08aa67b0000b480da0800e090035508060,
  0x80085d37f8c8851a02574c019405dfbc005801af94003c05acb400061ed00800242470e0004a08226610001348010080aae9003324809c080c4cf00012c80d408003b3052eec8012080046300a3e8802a1486fc001ca9b294004808006a3005364801e080090500ce1080b6081fcff0000c48018080431f002294803c09a211700001c803c739bc400b841882404580802f750075ac8216d8e278001e0249d400100f55d40030080576100da04801208009072a0dc8803e89a9140058080010f080019104ecb50050080873500d994800a08001bb009678806e7bcadc001eb03ba00034089c4a30000188020025b2800040801d690007b080f6080030500e4b4805a55329000ce08003c705745481ce038078001c0373200078080ba41003930803009081000722b19f4000c873c84014002497c00ee080019902f89880561ab3fc0036,
  0x7469e0001608e2cd3000024806208000e508be70805e080008909e5448026ace3580070080139101a6b8802408006d31020c08008023330001604cfa4000208009d9b60000801c04657800a4083163300008080a8080052f9fab70807e1cb6ec02ca24e4a0004e080109100a0b480dc080002b1634c48096080085102742080480811813004950805c059428000a0806fcb00072c801a886b7000460800a3d014334811a17ca3000c806c1c0027c082e8710002988004ccc840007a07c70c001e8677d00028ce85c0000e08011a1033ca48004080055700b01c80500384f4002e0f65a0000206a054003a08005bf0490f88014080010f0800233053301001608000bf08000c102630500120800c61909e1080061b899400605c826c000c117c240066b5b900003c8f14c8003c080012500ee5080920ab52c005e08002770c285080540800cb522ac588128,
  0x801acf019ad0804a0801a87014ddc80fc3b4cc4002808009e30186fc8090080163d006ad4801401b6f4003c0238c400040803eb90029dc803c06dee400380ee5a400180806e8900057481f6081462900079883c8080efc5003ce8803408013d5075930804208005173fa76480085669840040cd833c004808003471dff7c80541dd4ec000e1fe78800a6080eb5b004dc4815608026cb000870827670dd8400326c3680001203a75c0022085de80084080061100f150801e0417540036026898001a08015f71414f480042fcbbc006e04c21000420eebd40046082d2a7000240800e0801d89000d94802a080bd5f005d70801ea3d11c0070080064d0047dc809808047390171a48076b3005803e40c6f900290080580f00ce3080420801c5501093c8160080042d0236dc8062434068016c0803e2f055710801a039a940004bcff7c001a,
  0x89d7930000c8821440e2d000260899a4000c089654000c02285c001c080020951597c823c082f50100041c8054030d84005a08007792759d88286081aec90003b48006080f35f0040b08066080628d01ebdc804808ac9910000cc8008080312702543c80422635c0002801a9d0023c0808785001978815408003fd00e0108026076c6c00420818f95000580801e023b0c003c1a38cc001c07947c00060800943002b68804a080006713afe4801c08003d7013fec83aa0b2ad8005e043efc003c080002f08000430683dd001e0801763001788805c0800805250dc0806a08dfd7b00003c800c058ddc014a08001d3080022d0402c1006614ffac000e931ca8001008005153646f880180805b010013f88056907ef4001890a9c4003c08035dd00158c806009189e100002c800608000e90275d882ac0d7ad0000a230d5400620e55c800ee080021d0245f480c2080026906f5788004,
  0x8da1c700006c8024080010708003010546b5001e082a5e30000f0801e0806241003cb4803e092f9800ba181574002a0800751199e708084080856d00105880823618e40038083ea4d00054480900c74b4001003680400980226dc00040806ca900044480260800737004310803098b430001608001bb080022300cf85003206e740000a10b71400ba08990e900001880501fe3f80180080164f0049d882648b4210057608005fb002cbc80062924d80034080004708000ad039211001e08016a903422480140823c57000064801832902c0088080860f0003fc8018068514001e0aa7600018080044f0065d0800e03324400765a07f800120483e4005c081bb8300166c801c179334005a080227f00306080200800059080061103aa2100be08065a500666c817c0800c5f063bb480ee2fabd000180f6de0000c7c522800a8032d18007e08004cd44241c81aa09311790000188038,
  0x800511301998800808b2e01000038801e08015cd019afc805208019ab0093a880440801f850140c080540804e0b01d7888076122f64003008006f73c015c823a0f5c880032670f54005a0809ef5000d408108090169b00001080280801e130034e08080c0d46000dc08000bf434dd8815e080082700eefc800a09409800502fbd680018082e2800240801b4f00244080220800083251b5c805077ff8400720805dd30279b8800c08003a1008b60806608001330800185074435001c1b5c4c002a0801c8105ef988020ce7a780046097d1bb00000c805066596c0144080f79100068c81440803fdd001304801c08064f700452480120e65b0000205c314000417f94c0038a0abcc00640ba7d407380251f4002408003df00fd2c801a082db29000280805ac8b3c400540800d6901897480040819b1700015c8054083596f000114801408171e50005548066080b303002380801e08833ff00002c8028,
  0x8001af5dec1c80320800ed1013558800a0ba63c007eca89d800b60824f7f0000bc80ba035158000403ba30008008000c10cd73080460800e2f00731480120248a0002007f76000780801d9500271081bc25763800d0080033500f5e882ea08072190004f48016622578005a0800065148674800c0297cc020408002b32528f480740805c2f013fdc801039d53c001408005f308b31c803c080020901a7d4808e2eecc0013e080383500198c803c09a3440098c8b64c0012080a6df0005c8800a080027701a25c803e0520180082199cbc008c08003f500a5c4807852ce940088045fe401c42aa06c0028ca23e4017602aa18018a080033708003d1010a1d01800802abb053ed4804e084dfd1000348802c080244d02780080280aa8b000560802c350065a4801e026d68006408009c7010e0080142cb9d8004617a96c008607a8c000c4,
  0x13108800de3ef904026a12efb8003c0801499011700805008002e301e220807e89ac04004c0801b83000a148018571d940086039d70006491a50800b0d610d8020e0802e030004ec803e03b3500060021170001608023a7004b3c80e60ddab800b81803d800e00800359021508804c08007c327b0d08012080843b0004d4809e08005bf610a30800c046978000a08fec21000054801a30419000280802d4d0015c080482447d0005c02f09802a4244bf002160fd95c0014080235301aa5c8010082acbb000084801423e7440006034898003a0800b8d04dba48030247764007208031c700a6b084dc080244100a408803c08016c3018be0800c080107912d888803a0819cc30011c48036096e5800bc031970000cc78278006c100015d01acc0801e080023b086614800a20283000621be50c009c03dae40064,
  0x81189d001f00803c08024df003248805a0836cbb00004c80e208000df080033d05c5b100b42a9a0800480800c5f01ed988458d447b80058080745d000348811c293c800148085469500021081aa0ac5eef00000c803c080138115c18c80741f420c000608002d702f5d0803c080045d4fcb08803608145f3000f0480288eafc40044021bfc001c08001371362e4805408afb4001408311b30000ac8006083ea0006601d314003a05d6600104030868013642bbd400202a2674000a147588010a027b5c003c08133e7003f4c802853fea400500856abf0001fc806467682403080805e7501141c815c082a68300034480240197cc0072080eeab0020608006030734004008000c701d8d4805a08007cd04cce0803c56da08003006817800500804603000a2880720800eb1000f348064080518f0007a481341d0e64001608017b9015258802c08014e30013d08064,
  0x2a200005e0d001401dc0676ac0126058c400024080187d00e8788054080061108bc30825ecc69d400940800c77003d7480060800097064f2080021a642c004e031b400034154488007208c7463000024801e0809f53000378804208006d30033cc802a7037a0003c01bca800381a9188003c0817053000800807008008f5006360803c08004ff027fd8802608047b100103c8078040054009c29f8fc00060808fc900039880c6080019101f93480883409bc04040805b7901af24806008003f10614bc802a080007f3a8a9081d40800517003d5883cc2e0a90004608015f703c3fc8054080ca7f00048c801210ad480008080059934f418800a0800d69004e84803c0801fb5000924801e08000251eff00801204b63c001a027638000a06c7d40012080e1bb000150801e0841b550004bc801a0800f5b0062008070080049d10752080366ab7a4001a0800047359f8080c0,
  0x1a6d80001c0802c8001e0800761001e3c80200806a870068cc806c0814ca700242c803408012310338ac801203e328001808005172bd9888012084d8330001448012080079d01b3f0808a166b6c001e0359a0004208002e7004c1480240800059080009d32c97d00800611cc020e9c5688000808001b7321d78800c0800b51004d90804612390c00b40834ecb00008480aa1f145804ea092eec002a08335b70001208030080224b095040800208247a9001114801e06d480000609757c000c080254f001ffc804c080501b00071480720800a57091560802a09413400da442598003c7aa56000120800067213ff480c036e7c4001008017b30f7e6c80480800eb101476c803e080033b7fa27080e208057b5000e1c80140800a1f0b422c80ba080011b012350800408198670001f880b60807c730002bc80040822b89000e94808a0800cb9171120808a0800355a8771c80440802d7109d7b4800407869c03fe,
  0x8493510000508030080058f00719082e80460400240081339100374081da0803b23000b24800a87fd680042093c2df00000c804208001eb091e3080860c5f2c01c2ae89600036080144d0d998480640815ee90026c4803c7fbd8c000608008f9660a388048040998000e05e73c00640813bb3000864805408022e502ebb4802a01e348004a77e814004c0801c2b003174800208001c909ef68c01e08005bf04e6ac802e0228f0007e04c04400121e303000241ef8b8002c38c870011808000df05a4808042080a85f0025ec803208004271808d880420faf3400544abc24005e029f1000f0080ae9b0007b086e608264f1000094801608003a9066558802c033880002808001cf02b65080260680840010080410b00aca480b6113438000c080041b0ee640807008049e10016e0801408006d91333488078080631700029880120803be100bb24802a01f5d000a8,
  0xbc81a00192084be1100021c81b2234658006c076dc001b008003d70431e0804c0823a9d000ac8800808006850fa298805e080904100045c8008080a6730019b48012aae468002a0532dc00940800b8d00528c802a170d1800623f413c00220811fb3000d50802401a2f80014131e00006a0802fdb00a04480e63ce0200072082b8710000f481001a28fc0104080fa7b00019c82920801837005bb081e60820dd10000fc80de0540d8015e1370cc002808003e50dcd3480080803f7d00df64800a0847a5b0001f8802c2159c0000a08012bf00261c80200edaac007c08001eb03219c80200803bd704a8e480342aebec0030080085d02306480a4084067b00014c804245f6a0001e0a6c34001e818cd8001c50bcb000960956037000024800608002a1008718801808000a347dca8805401d5e0002051cce0009c03bee80022019bfc001a,
  0x222cf00012080353307f83c802608020e700a580808e080023b01c1c482643d8c3c03e0426a0c0028096e3c5000024801e0814243003630801408012bf03dad8802808000d3080028d044029001808482b1000108801a08030b90037c48022080050300f63081a0080356501f2108012037994000c6d591c0046080103f080e98809201a734008a098f401000010800c2aab9800040801b3107fef0811c081563d001e88803408024d90595b0800828c5e0005e6528e40050c02cbc012a6f94b0003008001370145b080240803cb5063dc8801e56613c000813bdb4002860d5fc002a08003f51396c8806c4305000212029da401fe11462000640800e6b089448804e05e074032048135400be080052f272f40802c3b25080046082513f000204800e0866c4d000040803c03aac800660802ab907bafc8004080003d6534cc804a0fd96000820801087001584801e,
  0x8008a5188d6880300544e800360800a9700afc480300800b990017cc8078080085d1c41f4804808054fd00154c800a08028db000e5880447c049000820803d1f002a5480420819c25000138801808010e700634880320800049080044f0921ad0028087603100006c800812ecec0022080b8b7000270803c0803bff00e4d8801e0807e290052148018084cc550000548054081522d002124807408003e50a6d0c8034080acf1000834807aa3540001d80ae3f0015c0830e090002888198080007f08000d38d8359004e0800043c01a6483300a73f5900000c80240c46bc000208022e5003560801008554db000300804a295fdc001208008bd00f5c8801208006c503327480180b1be4004e08031f7006838800c01ec4000700804d33004b6080f608011690029f480140ab8240078082756300080c809033cac400901921f4002464428400061cef0800b408010c9001720813e1e989c0232080485b003480802008052c30153408028,
  0x4e7000246040364002a4187200036703e7c001e082d8330001a880f637657400e2080121d03568880320eeb4c000a0807211002c10800e71c824000463384c00182e794c0026020990001611c2ec01040800c5f003f7480ee082f4dd0005a0817a06e61c00c0080153d005a3c82dc0806d250032f482cc080680300c9d48006080330700d79080100800dd536c81080020800a210065848010080015d0980048054080188f0884ac8092570dc00022239c94002008004c7007c6480180aeff40018029f0c000c080443f0008ec8004336b64001e228180008c0ffae8002a056e64001808088ed005bac80a608002232cfad881b608005ab005f7c8048080010f15fdec824e080164f00640084ba08b1bef0000b48020081268f0000c4802a080006d061ee8801c036cc0002a033dd4001e4b6e7000360801fe700ec948128032eb4004e,
  0xa9ba8002408157c3001e3080380805ced02c920803408fedd9000018815208dec7f00006480e85f552400f28ffc60009c08003a908006230060b90154080020904a1008090d987e00018080b9a1001f50802c0814bf30000f88060080048b098ed88040022ae800425fe104008608021af000ce88118080042706df6880600801e010042a880980f372800180207c8000a55365c00360801fb5002bf880b60800eb701f34c823a080c9cb0023c8817e20e6a400b40800821002754802a2161e00056080aaab0054c4800c0815e45000404804c10b0cc005c0832647000154801c0fbd54003c053b4400360803c6503495080620800eef00204480220280980026081595b002e34801c08011d105f60480180802e0109c12c806208004090a30f081560333ac029e059ec80194080232900c860804c06400800122935d400481764cc00c608002330e9aa8803808001cd0910b8800c,
  0x80035500d41c8086080dfc30004e8804c0297c0002c0812943001318821a080348b057e94809208041bd006490805a56d0a4002a73e538047408258310000a080ea0802b99062a94807c28000036e1f1cc0140800aed26998c80520800565005f2880960800a8b0068c4803c748e0c003c0801511008a0c802a381a9800320c3bec001e0811abf0002d8801c0800c1107134080482b9410001e08000f1d1181c803802d2fc0028080074b004f2c803608023e30c3858802a0800f5b0021cc802c0800c8350c0cc802e080095f01bcc0801a083a47500006480ea19b9e800fa3c4c5c002c8e3f6c015408030c705378480fc080006d08000715252c5003e3f3a10002e01e15c00c01240bc04ee0801f9901a548813c081258d000ae0805408008050710b8800601bc6c00020800397013c188072088311100002c801847e0e4002408001d305741c801c080085f4c0d7c8032080648501a710803a0800709012d2c8012,
  0x8020890cf5048126080368f0007e0823c95f858001e08039950003d4808206e028000e0ec894002406b65c012002f5cc004c0800f0d0078e482367356400072155444001808006f11ec5248016080006105e3808020451e4000120f58ac000a26842800300e476800c008001f703bf888012097074002a08003131347f0801201d2bc00ea0bf71800f203db640078d4f8c400c606e5a802d6229d8c00360802cb301d140819808006f700f5508016080da5d000f8480240ad13c005401b96c017a0bf40000360800ffb00c39c802408000e527d83c80360800c9100cba0801ec8ebcc00ec080111500d96c804023a894003010000ef3b90648048080026b1cf1f4800e080096b017e4080de0800b930184ac803a08008f5001c5080722f1114000c080374505843480b02fc95c000a41b0e0001808000350557708006,
  0x804e37006fac801e1de76800640803f370009f0813a0800a6701f2748054085ac9100013c801e08001c9130558806408032e903e6d0802008221470006d0806008017e9004d3080462910e400f20800fa7103cc083d2095df1b00001481a418856c006c059b1c00040cee2c0050c04a84003408252f70003b48030cc2f94004e08073f3009e708062165be4000409570c0062180000708000ef2779a100523b61240006c02af0001e0800509b42ff48042080b48b00b970807808044a1001c80816408021c7022588800a08014e3011d3c800e08007cf053758808275ee44020608001df4031c880340327f0033c0800af10026b88006c8d6cc003e08005570491b08012b0ec3c000a080c7730005b88072080038f049464805028a73400422d545000067b763c0010080002908002510d0aad000208004e100e720802e080012504d994801a0804555013cd0814808006410076808138062af000d2,
  0x2b9a8004e0c280401380803e0f000fdc805e06a14000260a5e8c00ac01dc4c00ae0800e0906d2c0803c0b05c802de08052db00064c80100804f3f008e148014189f1c000c0800581005a8c80520800d3f02c1a88056218f9c03c4a387bc0008082557f00076c800aa93cb00018184c800044080046900d5b880fa6eaf9c0102080010708001bb074401016a558d1c003402dfcc00080800e2709f9c4800608094130005f88006080006b02ab74801002a6fc0032535c2800c6989b3c00541263ec022c080009d0193bc80360800713079b6080127f731c008c08001c904d59480460800ad9007968806e08065e300d6c48004080025f39c294829a469ec001ce080f6df00062480fc02d7a4000807ab7c00060801a1100b1b0805e080221b007d1c802006c81400ae08011c53bb798809c17f800006408032990053b88018165b88001a,
  0x802923020688801e08119ed0008dc801e5521e0006201c53400040801597002c7c80123a5bd0001408024290009f880700f51a8000e380714000a84f528009008029e30012d880200a4788005408001df08003a9007c71008808051cb00036082ee6e14ec010214664003e608107db0016e4801c08024a1007b548050a28f440016081d387001b30800822fd200034628d88002c08004a90321a0807c07432800207dba18003a0a7c6b300000c80320808b570004d08036081dfcb0000d480580519b400aa08007c91271e0808408029a1021968800a0a65d2900000c805c09147d300001c80f0161edc020e08000e5af9dd0801e08003e5c30a8c803e049898000662ce8400182d51d4000a4f74a8007e0841ff90003b480781482cc010a08582110000b8819608008832015ac811a23e93800f208077d5000704800a08695570001b0804471f8d80030,
  0x800bdd9a49008174080009508001df027e4900229e373c008c89935400b8083264b00018c800e0801675003470809408001750331088012192f840002257560000a0eb79400780ab0cc0012087cd800603406380006815c7c000808027730085e4802e1ec78000444d8e68001c080005903cb40803602f28c00380801a030a373c80160208f800140803ca702abb0802893aec0004e08002c509432c81da0faad001e6080015101c23c810e0340f80090080217302cdd8802616ab9c002e08001850372c0805ad10fac005408044ad01bf54829040fcdc000608001750800277029669003608009ad003f1c801e08000c702b010800a080075505b4ac801a51aee80024080059901b0808096081edbd00008c81480802897006294818210afc001960800de5049854800e17af88003c08074e1001d008018046070000c086830b00002880300283280040,
  0x39cd800a202dc0c00a80800d130fe31c80f00815f6700021c8036080005912d968804a234154000a03678000380803bb70034f0808a0800d2d0276ec803c2a2af40012392560000a080cb87000564806603fd80004e051edc01800802c2f00d4ac81e6385608000808000b50800185033f990006080b755000ae4801e63a7c0007209d4fc00422f1c0800360800577002e0c80060800b7b0144e080280801993000d50801a08090e9000f8c806c20d31c023e0ac3680354054120002c037a0800040800265015f008002ca210c003608003771168108036080029536eeac802e08000df04c66880ae08019fd1a192480b008004eb4cdfa48048029b6c002a0804b1f003b788016080010d01e00c800608001f7080023905e651005004759000340db738016a77adfc034808007e100574c801208010a300ae208082080024100af2c808a08001070101588032ce04dc01f2,
  0x2ba6c034c08005cf03fa2c800631de38000e08053450002fc80400811e3d00135c805a08071c9003e88800601977c000c01f64400cc2ac2dc0008080031d08003f501c8c5000608001c10105508018080017f012ec080a81fe5f0001201cd8c000c0813bd1000e748004080178d002fac8012020808021c4e8bb0009c0a2e88003e08001670150f480360800f0d003df080be01f95c039c5fccdc01d00805957002804801c90a43400080800da3003d94802a0800071087140802208088fd00f68480d2114be8000e01b46c00060d8250002214cb8c005603664000ba01b2ec007002201400c80804dc003c02f4ac00a60fd4e8000c080254b0ef88080621d723c000c08002a118437c80b81c215c001808ed5ef000024821e08004b1080092f0036390022080007f347cdc830809bcc35000014807c0800335007b9c808c08031db002dbc802e,
  0xc26e1c00040ae0cc0096569c400006bc715c001818f66c003e080474b0078c8813e02f2cc00c0098b0c001808110b100013c801c6e046c002a080227300477080740b53d8004601a784008048fa84031001cecc00381806ac002a0806fe9002dc8808e2465c4003e033a60004c829998001e080015d00b9648084bc7da400b435f40c016e08006530054c081b82218d000240801c4b091c7880960d367c01200803f410010dc803c08093dd000524801cb90334002a115cc800302cf628002604055c00100800cc700feac8042080a65100034880264f39dc004c0cb244005608010e701dfd880285120e800440454a00066096db37000014848c080003d086d6480220808159003768805a080062f066474804208010790ece80801893c030001e0da90400de0800a57013f38800e,
  0x257b80046a08001c10358e4802e082411b000b108008080422300524080120801139071ad48040080137b003a4480b057a8dc00360803c97000490802208014bd23882480840800e5d004ac48008080388f062b3c8010080022365a3b4801a08013930069a0805a080010f01a39c810e0801a4d009dd08004087100f00013880240801241011d00800c4f546800620c8b5400c66c0178001e0a8d6c00240316e40046082c0230000a8800e08139eb00016c8064048a2c00d208000651e3f0080180800d8b02397083180ea2a000c2080006518ccf480343b7414001e080174100e808800208170e90003dc836608090af0064a880fa27651c0152080017f08002ab009a1100fa080b467003a5c802c08011150018ac8018020d94000c0804c33000c94803a08000f10225a8801a081fc1f00016c804c08041e7016ecc80325536d80054088326d000070807c080bfe300844880a202a864001803bc1c001a08005db0138d0828e,
  0x8006b905ed008018080189b03bcf08024132548000a08071ad000f248044547ea4001e081285d000430802a0806b41002c6c80763d87b00032080bbed00013c800608002cf00a600807e0250c4000608015c115e438800a08000fb0a97f4800202c320000c19538800d00804fbb004878803c61e330000c080078b2f66b8801216767c001a06f8c0000a081e4db00015c81560802c9f00528083a429561800fa0800f4d0018e4804208001c103654081500413a0018c08001251eb74881ca0577cc001808046250019ac804848cc64003a11eec000442d06b8001808009ef6bb538800408006d3002280800208092ad0003ac800c080939500128c801c0800161162dbc802602cae00018103e10009c0800e21002368803657085c002a47f708002219022400180801319034a04805c189f14008886ab64025a08118cf0001e8817e080059935c1248126,
  0x81a04006c1c7884000a024c48003c080008ba28dc0800e08299990000f48094080005907067480740800b93107bf48018080f96100047c801e083aeaf0004e8802a081eb510000ec802e10c458002a0a854c0030080050b013f7481040800dcd00508c8004080532300033c804e5abd18000c08155fb000d80805008000fb67ada0812c080188f00acd8803a08081b30076bc87b001fe3c002606b58800dc6ebd70000c0802ed303b9e88014080017500efb0802a01f4ec00340801ce103ca2c800e2879c8002e032c7c000808013df065c6c80280800511015c9c803c106e6c00e4080003508002650e8f450084316944002608010030d5bd880f0080383507a4b880040800371080042d00d261002608052c900040c800a0800a39057000802412b478003e08004810f84bc80d60804021017df0801492a2780012080973900133c810008006adcf639c8132080007f02b5608596096339f00001c805801a2bc0002,
  0x25204400280896f400240816a9f0001d480240800d3f0544bc8006080122b006d38805077a308004e92a82c00fa0800f0b01b16880140801741004b8081500818f730001a081860801d89000e6c80e202d2d0012208128d7000a64856206d0c8000c0802ab900a230801808100150005408026080009d94ea24804e0867e4d0000288018080eac5002b18803a0800b1b0f7f8c8024082d9eb0000848024035bbc0024100000d0800089782f95001ecd6fe0002ca7ab68004e3ad044006a04948800a4021550003008626bd000050803408020ed001398802a08023ef00203480860808e8d0007e8804cbe12b0012608005d10d8ad48002080540d000500811a036a0c000c0804c5703eb1c8196da1df8001808009717134a8836e0c98a4b0000048256080006703cc30800c06d7e800f008004bd00508880b60809c67000584800a081a9c9000558801a0800d8d05a79480960655b8001208054410362248018,
  0x8008c30a0738802e07ef6c00062074b0000e08016e10031dc80180c66ac007e0828b970000b8807e0801a930035e4806a0802fa500340880cc08002b3198e40802c080047f05a83880be08000c702e1f4801a08010bb01b99880580800b2300edd88140080112741c798814208008150f3dbc82723594e0001c080075500736880cc080094f5af390812c047a48017a29bc74007a064cf0001c0800335774b88800808005a7834ce880060bc35c000a080022d0504a8807208029110545f4805c08018c103901c80049201fc00aa0821a670000b0804208003374382e480b415627400480801a2f08777c8142039570017c080ce0b000bd8802e0800cf100a1f4800c080099b006bc482b80800de70016a483620827fe30008f080ba08000530dc564804e319600002a0808663003f348022080152b001ea8801ea087bc00060800107080021d099a21007213f91400440801a69017bcc8012080100f04dcb0803cb9d958002a,
  0x80094f006068805e7391040036081103b0002a0800c0800101080060d016e1901ce2ea13c012c0a2c94500000c81d608000651d84a88070111be8002c08048f70060b0802a08001bb0d82fc801208104bf000388800a0802d61004c7480720975c0001a1483dc000636cd00000a08002dd0311f480f0080be8b0002c480ae026010013a40688c01f208145bd000b1880f008001b108002dd069cf90012080028d080037101c8750024080ab890002cc813c7e921c00440805afb004ef48028080026b0b1bdc8006080127d00231080e4097278010e9920c4009608001750238e0806248173c00225e91e800d2083e9510000848026080148d057658808408005db97cb20804008031a90092a0811a0800a936eaf3c817005cf5c026468978c00d00816f9f0013d4800e0722a80156517f94005a054a580010074928000808012bf003658800603952c0010080009508000c129a325001408029a10062848066,
  0x8146030001008004a96518005402af9000b40805149000738801a027ee4007e01d968009401c6500170055550005a0a6784000c080002508000892f0ee5004c080472300aa1c8038080d37500275c800420c97c00b60801655085598801608000f1080015109279d02d00800f0d608db4838a080099b625d5880249099c00054080b16500757880d4068150000408030b90846d8800ed6deac001801de24001e05e5a0003408000fb16e4f8801408005290117d080060d6bdc007c0511ec003c21cc5400aa2aa700002e05dda400da08008cb0026f0800a0836c6700015c800e74924000481749b0001e080004708000e30a1f6d0006a074b8009657cd6c002a04bcc8004808004a901497880b80813483003fd881b250d3ec012c07e8d4001c0805215000474802c080007108004fd04b41d00c6180001f1af3508024130328001047203800b0,
  0x7ec624000808c3e9f00001c800a08018a7011af0807a85e5bc002808062fb023a3c80a8080128f071c04803e0803143042f40801cd90068001e0821c0b0001448324080089fd570ec83540800359101c64800803a72c007e080064701d050801e0f430c002a4ab640002a3fac84000ca3838c002208013570189f08036080357100b57480121c458002480a23b000b808003f501fc8080900800e35003ba080209072a000820806b8700bc0480420801d4b0a057880140d09d0002808044a500c4e0802a0800a814461cc800208176f30029d8801c1c3b90000802dc8000120800745001f9c815602f030001205c0b400228bd118002a080b54b0001bc826608001e70179c881500800823012a28849c080e0950001b080d808021410010e0802c07f138004c2f7150005ab674d400500803a5b001e64800c0afda400345225dc0050ace92c001e,
  0xe5db40016080001130462080300800287016d408038033710003001b1d0009c08a538b0000b8802e0c0c84001a389f7800220e1a440012080014b00f0c0802a080470f00b3348054ceef44000e08009c700fb7880300801f67039d78801e0800b5700689c80640802a2f06ee74812c080363b0169a4857008016af002f4c8032025088034648687c0008086b4df00007480281ad9b4000e0478a000100801ee304e600801a080401b0012dc8042165f08000c080146b006af0802408002dd0c9d18800c080e1ad0005f08040080011b01a73080322ebebc001808000d30769fc80281c46dc000e08057610141b080ac0907980036080018d10256480980800a7500bc848004aabf1400627b9730001e0801d9f0a52cc8084be02f4006c0bedbc00340804be501f74c8056506ea0005a0948a4004608438170001e0803e08001990d5724802a0537d0002e,
  0x800407ac85408144080013db1ac088066080138115a64484d0031a440232019ab800b0080078d22e278800408004bd01d7008080061400000c0805d3d011458802213bf9c005a0879223000090807a080134919b964804043b90c00140cdf4c000603b948001e199aec004e080046300b21080368cf8b40064080928700039c8014a17b84002e081f55b000318800e08013af0134e480426c5ca800040801f0d001a108032080a7450051dc802424343c009a91209000d208000a70800199127a1d010401f7bc0024080ae7100610480060801e6d0008f080360892f21000094804c080b79100ab3c80180805123001d648066081df1d00177086da28f22c001e0803c65000d40803c0804df900051880240801bef05ac8080280800871023370803c080021d2071c8808a0813913000e1c801a0fd3d00022081b3530000e480360800283080045501704100261c58cc00de0a81a8004c2732a000aa,
  0x8000b302aa44801866b40c0006332b38006608143450017648026493db001020800f950028e48196080046307a520810a08003352036cc811808001cd08db94832c0b9984024a080051105e7d0801ab2d294000616e590000a0800b5d18ff24803211be08004808011c502d638804c08004eb1ab2f0802a093d50900003c800c087b2cf000024801e0801b73007338805683735c002408001e720e4748046081ba190000a88042021b4c01a63629a8004c036f00006008164e7000240804a08097d300066484021fcc8801d40800cc7003e0080480800107254cb080286ec22000240800bb93438488062251d8c00640a3bcc00240b2224001a08003b30068b0801808005d50198a080a67826ac0008080011500f70c80d60800727aa96588006277f1400d208010c101a9588002082004d000334801608363010005588006aae2b40048080049d04518c8020058324008e,
  0x83bd40002040b380556080015172e304803e0800abd2b3d8081fe54c13c000c201c7c006a48be0800140800313048fd080900802b6d00dc7080d62093dc0024080135d001cec801802aec4004803afd40032034b98001ed2454c00fa080018d037cf8800e1194a400180806d4f0003bc8028080036d08003a900750d002a0800f6b27a0388062355e14001e099148003408054f7003cf08018080002f08aa808036a3ae74003e08000591e48f880540806b05001190803c168f580082a8a3ec00060800133080052700f3490036080040f029c64801278fd3803aa0ef3e402e2080134f045040804608023c50006e4801a02890000f408011d7002688805608069b5000344800a1264c80078044e380078080049d348c4880181dbd28004a08589c90000a4806c0800fb3037334803008002bd275c248036084a2bb000110801008007bb00f450801408000ad0800265025e090052,
  0x3e05b000b0080228500f730806c0801a510058888010658d2800300940cdb000018800c0800445017b208072058104000e080017f01aba0804c0802ff504ebe8802a0800c0ba0341c8012058050000e0812c2f00016c801c112b3c003e0805a2f00338080300802fdb003ca080b40879f970000c88058086b66f0001f8802008919800dc080005309ebb0803c0803b1b035c28815801cbb800d2352f7c06c008396c0028089ebe500008480080da58400c6080207d00173880103ca4e800382f3078000a087c6c000242f6b0002802e26000300801e1709d08080122f15c400508c10ac0004067f7400080804d8d00094c802274dde0003621918c00060299e800680b4d887000008800a1c5c0c0066083074f000078800c044be00012288b4c0044080040f080059500727d008806d9ec00fe151d18000a0800233127bfc8054,
  0x800b47007fc482ca0800cfb00286080100800a8b493b008018080009508001fd0410d1001e32cb2c0042080058f00bc108038139de000300919c00034080112d1c84c8801208000fb1fed2c801808037070213e4804834bb1c0018080048b4a9a6c802c08006fd004b9480101a2d1c0096d9e660001e6de9b4000608036b90010f8801a08008db005c44801808004ff16421c801c0800b1100303c80260801d2102887080461337c400507d206c05b6a05a98003c11202000127092fc00b40ad03400bc0b6d1c011408023dd0039ec823a01e340005e06348c00060841387000048802608048e503c5e4801c0801ac90015548014065554001c168ef40036080d9eb0002e880060804e35035e1480067e5bb0001817c6a0000260c4e4000c0802ddf000bbc801e0800d2d0fda0882149c6720002c04fa08059208004a3005994800608005bf76d0b88054,
  0x8004190039e08348027c70003a894c8400c80800bb907c6b48028080195b05c2ec8030607bcc0018038484000808052ff001a2c801e08000a308000d31ceda1001c6a6f3800065eb6840006744c30003287a03c00280800f4f0059c4803c0800373004e0c801208008c329a480807866ab90000c3d9a2800481000025817db880c608058030017ac800817252c002a0381f802200800ad902908883508dc028001c0801a7d0010e0800e2c7f1c00240801b3b08337480960d04300078088d0b90000a0827027c88001c6082b1710002c4800e08032150055a8807008003b30b92c88006d51d940014080038f006cac80120800f590040a0800a06996c002a08000a70241f88008083d64b000068800a06b4e4002a0de6c00026080bb3d00034c800a060d2000b4080026b006d6880061db94400b00872c9700006480300800407018b0c85400646dc00fc,
  0x81d030024c2f5598028282c1fc00ccc4a40400b25c39b8000c02b800003608265cd0006fc8002081dbbd000b90800a2e6e54001e44fac0001e02a774001e080020b01f068805c87b57000c4dba968000208155f50000dc8018646fb40064080022308003fd01c1dd002c0802f5700074c80100800b6f00282c80442b3594009408011a702358c804e080526d0009a8812208a5acf00001c821607277804bc0801f510042a0803a09e1b4002008010b10110d481f80824e33000dcc8040022a64000208253490000988036080db1100092c804031467c001a17343800700800a490091c8801808006fb00538880600804243000e88802a08019ed002f34803008000e502dfb4801e2820a80018080067fc781f8805408002b3023700800214c7c4002808002330b91548012080bea9007518802c1d7d9003a81719e000ca20574c00021910f800b4,
  0x80a5d90005288014081028300014082a0080153718910080a20801d3f00208c8088080563900b70c80260391a0002e01c2fc000e0808cf3003478800a30768c007219f53000480f4020015c08012370039188006080658d021e04805c071944000a08002ab1990b080a8080972b001c80807229e074000873bf04002208fc641000048802c08014b7008ab081d8083057d0003c08278080042d00d730806a0801a7b12c84c814c08cfd6100001480c61154d800340800083080015103c4b100fe02cfbc00580e523c003e0800f6b1b05d8808a061d84019001e7a4003839cff400060b2fae9000008805405d6d000b8972000000c214c9800184786680024024d50002c08004d507eda8827a03453c00d208003fb5d0a80802009c740000476fe78001e2cc3dc00662f607000a40802d7100b2d8806a087fa4d00003c8012064fb00020,
  0x806f9d00d91480180800b2300f36c801a0a31a8000408000df02ca0080e608091db0003048016124908005407452000060804e17004cd4800608046d5000ca8800e08005770054d480d0080032910aed482cc081244f0002cc802a0803b59012ca08004080033d007488801808027a70564a8802408007c33457e080c808027af00463080300809c0100cd908034b19e58042c080295d0c2bb08138080a9930006008068092a5af000010801622aed400bc02ffcc001e0800e870044b0800aa43acc0014081e149000af48024080a76f003d1c8064083a38d0000e4800808019fd00e144804c1171a4001e08000252150a080f003fcc002c0080050311d1c0801208005b300f5b480302bfaa4000a297d38002407c260000608012af12393c800e08035a1000ae880240800049086470c02a366b8c0016882d5000600b7930019e2f69f4022a0800f7f15b36080c008008a50082a080840887b5f0000588058,
  0x800b93001504808a1c9178004c080a8e5001140803008001af188d60803809c264d000010807008003a100591080d4080023b058d38803a0800a1f036f24800227e1d0006c080013776c2f8805a0800449034d8c854a0800a7f0043b0809c019de8001e0800c7771dd7480660800af1002af080aa0cdb32d00000480e40800bcb001ff480b8080010108001a301e27d004ea60c3800028c3774002208431dd00006080740862b4300021880eecfe6c400d808a0cc003601e840001437dc98001208ebac006c4f274c004c3093fc002c116ca400960eed00009612059c00060801d7b000908801c08000e3011a9080240803af300cf78804a080002b08001af4e7055005a080d2a30002008046032bbc004214cd30008c08053630003888180050be80462083a0690005e4801c0805dc10002ac80780802ea5019fbc8044080411500085c80d0080a5850044c480e603a448003651e1d40010,
  0x8bff83000018802c40f570001008010730072308002080036d13a54cc06c0beb3400fa08005db937c2082540801f4b043f7880a6068c040170080007108006a1047025000a08001192a20e8801847e2d80030082915900007881940800191505180816c0800409017658802a08016ed07fb0c815e0800c9d00f758807c0803c010470a080301adfc0008c3a43a800125a6f04000a0984900026080085f17c74c8016080006d1dca1880020224b4000c6da82400060e17d000480f674000a8023b9001120ac2c3d00000c806e09a667b000010802408002f500723882ee0717dc00d608d4e99000060802401ebb8000208a5a0d00007480167fad48002601f904006a089fe8005a080153d0042248090080059900af74808a12a3e000fe235d3c00782e350400d208007372dc050818a0ab39f900000c803608053ff001e30806e77818c00c402fe5c0020,
  0x8022a3002004805408018ad0bab0480721cf6200326359324004038febc005a99b3a0001408001a50335088052085f53f00015c8062080f269000e90801c08001070142f8802c082e4000ba08026d5000adc82080801b590112ec81ac0333f400ae381e380064080c03b0002408020080016104dd80802e080006b94cdac80180801b6b0019a4802490be74000808305210000ac80900800d032e919c803c08019a9076ae480660800815008e4880460800067c50304804230b6280090681f48001e0802c0f001c2c814007ac8c00780800b1103917c81720800377080074b0046f9006226fecc0016081546f002298804e03b454004805dbdc00681ad92c01960801499014b208014080164f000aa880b808018370011b881e608001af011a3c804e08000c50d8d20801a0802f4b00946480de0802ff500cfd0802a080011b0120a4803a0801fb50043f88002047bfc00e237a9a0001820ff700024,
  0x5e7940014dacfec003a041118002a02226c002085c15c006408137cf00045c804a3ed628002a0807939001874801e0688a800220800125010884805608005d100a898808408027ef0f21e080280800f7f0086d081320e06ac009608065f300c00082a0100001745204080480d0830003e08007eb17f52480301bfacc003c19621400480800ab509703c8018080af1300100c805a080013903678880725934d4008a0311f001d405a458027c4855f000280800ae771a780804a080d7b10008bc8034080052903152480120800607016860806899fd7000120809ac7002a1c808208007c315556880a210e2040128080103d0045ac8006142c28000a100008318d7ac80122f4b700042570d5c03b608000c505a2e080540501380010111bb80024080045591c4108096135c9c00140801f97003de4800649f610001602cd84000c,
  0xaf84c019c9a518c016208675f500009080d20851857000084814a080994100031881440800f670018308128080010109d1e080360772fc002e0800ed5001f388008081c8370005388010094939b00001880cc08010a30aaf10807a0803e1d0169ac810c0557ac006c0800eb94c8d44804a0805d0b00c6888042080003511c7a48064c7ad6c003208049b50138f88012420a6c009c04122400600dc154005a086fd490000c882bc2000005c104a080860800e95003464800608041bd01385882440ed6c000442d0278001008160f7000ee88038275b780028085bd800720808bf700054c802c0a53ec01360809b590024f0801e080005308000ada203850032093612f000010804003a8f0002a0802333000aa480185a1c4400320379580066080051b6703f4800c08024d7001b8c80fa080553d0038d08080080510d0070d0810208023e300809c807c87200400ba080022302f5e082700800be1078c008186,
  0x80eb390045b0808a042ee40034080386f0698ac802a08000470408c08074080a18d0006c880d621d76401ce0524d00068084fa0300004083ea0813b6b001c3480dc08018c1133b848020080510b0048dc804c1034c4005a0800b5721b9b8802c08000fb080059501c011000c08057a9016ef8803a366324003244306000240802821012e488052038e14006802daac00229463e00056577cb4004c080188f00594c80b60801d3f00f25080460553a400e408266050001a48014061e2c0018083c9e30002cc803c02e5c400404d91cc033608003fb22ede081980850297000210807808000d303e2808006080d217007794802c0622f4009c06ce5400f601b9b800340800d2d004f508242030bec00be031290000e03f07400286c012c00080800eb121074c8016080101f002658802608004b10166dc80600806661012e5c80460ab150000208000df459bec8030,
  0x8004c700ca8480060df730005e02e344005408248b900039c801e08209dd00057080480cdf80009608016eb00900c8054274614003c4ccd4c000e0a45479000008803a30f354003c9421a4001401bf44009a08005a7469c5080443018c8003c08001a300c3d0801c0806ebd0005288036045a5c006c83c25c0060080020b0271d4804a4800002b899c4c1d2081ed1500027c800208b9e07000028805e087041b00002480420804c55000618804a0852bcd0002ec808a05a0b00028022fe001980802f6f02cb5084f81000053548400803e0800b5100179c80780800049041a04804e047828003c0803623000580803c1076a8004610000135f949c8026080042d289c9080160281dc004e0800f9505548880c8080de970027388036664dbc003637b7000016080bcf300210c80120800107b492d0803c422bc8002a0800fd3005064806208000a328bee0800608016d30025548042,
  0x27ec88000826f818006608024df0310ac8034027b94010803cf6c006e080047f026558806428e270002008004a9016c108064080276b0877f8805a08025190247d48008100924004c080026b09e04c80080c502400240808ad100072480c4080029307df7c806e19e310016608013f300b7e4802a0201f00008080109104c5a080c613a6b4043c0800607195714828808002bd0296ac8032643fd8000a0802da900ff9c803c05559c001a127fa800160800371005dfc80323b3dc8006408008f50040b0811008001d3012490801008013ff0185d0802008000bf08001b1057671005242933c00660802c77002be080146ddd98006008009fdb839b88054080753d002cf080123a88b4007e03a45000885d0420008c01ab480196063ccc01340809cbb00068c839008017ff0012ac8228080129703d174800a6093900006080ac4f00243c800c08012fd00f5648008,
  0x70a540000608015c10053fc8048088a8cb000034800c084e22700013c803008005e701990c80120416180054080141b003ee0804603fcfc006e08002dd0ad968801008000a30c5c88802603cae400406486e400ba0800737d2e65885f4080310300b790803e08003e502a55480c605ace8002e080122903ae24819e9e93d00030126c90001e077fc40098022cc4001c08004c15c178c800ed6ee50002408003d1012ea880b80955980024080007f080032b0941110044ccb338001e01bbbc0036080011b046f40803c0806ae700e7e8804202f8240006081979b0019a882520736ac0004090ae51000054808c0800ec30123ec801c0800b5700227480801439cc005208001cf3bebd880720800425067164802408198d3001fa4806c20667c01fe039168035608404d700056c80ba0815e1b000248805e0802f75001f44807801edbc001208000656d8a0880500804739000de88070,
  0x8001eb6ad334803c04c10400a868d84c005a080010102673080060802e570009b4801e08009850494b8809c05eb30002401a38800120800fb3008784805495edc4007403ce2c00245dcfc4006a08027ef002238805a07380c015203800000a01527c0005a091b240104080022300fd5482ac0802ed3000e14839635f48000d20809f8900a7bc80300a4b7c0034080002f07fddc8014080cbc3000ab4800401cd1c000e0212980034080002919bea0800c08177b3000eb88048020748005a0bb2fc00320800977079c60801c082e480014080004903acc0802a080021dc9f36480820f0dc8019e080028d01161c80060800ef9022020804e08013d50318248048080560b00165c8678080075100605480447ea384003c09548c00186d5cd400460d0ba800440800053080017b0e45c1007c080aa6b0028388074080007104042080460800a490228e4804a,
  0x24ac8005606c52c0078ccaf0c015a08560930002b882b8080022315d30880300800f7f0020b8805608010f30064f4801e04bdf0001c080592100e328809608000c108002ef051775001407348c005208005fb003ea083000800329010e60819808006df011c1080180800089062d00808004fa00000c6cd6b8003a3b1c24008008c8a970000148012080b23f0044308070080095985ad90806827b0e00022080302900f8f48014080709101b344802a08040430021208066334784001e06b6a800126383b4040608001610651a880181800013d32b28807408034f100d4308046080076d00989480f0080004f0cddac8036515628008c053120016239d46c000a08194a70000a8801408148fd000ce0802884b490020c043b680174019b10000608b9ac003a0382500006080191500255c806e08072f5000418805eb13d2c002008949630001048004026eec003c,
  0x859101000188805a22ceec002a07d2a00028080164509f27080189f4620000c08086090007088032080291107c31c80ac71688c00140800a63001f94803a284d300098ae70c0037222700c00360801d41000cb08018525c40001022e960002020f120000a080609d002a6c80480f498c009601a79000261308bc0090250d9c000a0921df500003080360285cc007a0800097021c50809a582cb403bc08007bb00710c810c0800af30055ec8066879f60005a084cd9900003c800c080862f003b64805a080035f00a3e0803c01f9380002080061700bbc4800408216af00006c804845ad9402c6760e80003601efd40078080130702aa3c81120fea0000a4080642b0011d880304f076800120801183052dcc80061f0f78000608009c70173a4803408030a900acec8042080034717ded0802a100006575608480840800377007374801e,
  0x800815011a8480543afa04003c08006078423348098982504001c08005170966848038117b5c00543ec14c003a08047e1000ca8802c095e1dd000020801c080005308001a302b0c9006e38cecc006aa2a6c8001e0befd4000608001519ea870804e08ccbc5000054802a080015b5fff408042367b6c00261520f00516080239500346c82ac08057a1003e8c80420800337005668801c026a30000601d49c00065c677800d20800647cfc2f4801424b5e401605f34b4005019ddd4001c5763540012254370000c19453800620bec4c00242bdffc0006082dfc70006e0802a08000d31f4c5c800a02a498003e0802f27008314804027b454001ecf69c0012602cdfc02d20447d0065208022090acc2c800601ab20002008000e9016b2080040804ed70006d88006080051b04a0c480e4058f140002064f00000c,
  0x80325900057083b40800d0f023a78848805f618003408000c7069510803e08000ad080011b112e2d009c6eb4b400280800469005ab48020080230b0008ec802a080040f2e1758801008014cb015018801e05c5bc0020a2139c006a21ff780032b947c40078080094916ce2c80b408018d700261480100800133025e248042080307106b9b8800c0479d000122a2c7c0008080ae8f008a8c80f408017b9065c0480c0080009d01f1c480bc0804879001abc812024a8ec00700800e9b00ebec801e08000c101aca0802408069bb000ee8801408172f1000710809a0803bad000a5c8098c67aec025808038a700089c82d00800641069ecc80240800649057a9480a0085437d00003c809608092470003488080080a4e10082d88010086958009604a034006008005f30051cc803cb2578c002a08000ad027690801a08020ff004504803408002dd0066e4804808052450009e480309f566400140b057c00122e07680046,
  0x57114000c0804135023ebc80385ec70c001c04ea8c0020080067900305c802a130580002a49459c001c08006fb0424a4805a2db340000608018f50119ac80380b7d1c00640ad7fc00060651300014080214100e0d880480958b8002e6f22a400f008002a514c3c48014084766b0000948046057348005008002ef0053c880520a47cc01b80800727004a248534049594000608037f3046d60807008000fb0945c0809808007b50064d080ba05a13c003408005570030fc8018985efc000608002e308003d10070f9012c0800407080065b003de1002604a7dc000a0846a750000c08018080032b07bb7080420804a5d0005f4801a7065b80010080029300acf8800e6ff62c000a995748004a08e7da900004c801e08a15750000588078b85b38001e2246d4006608004cf00514080160801b9d000f2481fe080c27d00a0f8805c3616a0002408015c50024688034,
  0x80132d00283c8064080179b001644801e080004308000ef105ae10018099ff000320480d4003ad1ad98003c08001fd01ede080060a5ef400020603b000e8068640000608007512594c481320800c6d0012f0812608003730c7b6c801a0800095019c90805a08040a900f67480f601cd9003228c77d401be0dea10003403e5f8004a08007e10127f480401c1a84000e13a0180024080484700d3d080240800f0d00a0a880460804d6502214c8060080bd9b0031ec811008002ef07f3f48024080395b00b42c80102a8a6c001208000710c7ef0801e01f17c0080299b54004008016e128c6a4804a2e1f00000608004cf1f2b44802422789c00dc0800067080017b2e334501ee0806859003ce8806c0683c00156080167505e74482e2080085f14b1508300080006b0538908022c810e4001217fad8001e08003970fe01c800c08007730380ac80502d49f4007c6b559c0054,
  0x8014cb0029f0806a08011a5000ccc801a03c0c803540800119016c40801c0803bcb00052884e63a82640006080028718cf90802a436164003c080526d0045e4800c0802f29001d7c803603a9e000780aa850003e080363505fa14801c08003d7194034801e08000170800295503581000c080020b08003730354a9000e08075e500023c803002627c000a08009a9003828800ca5c240000608256e70007448048093fd5100000c80020211a00012044cec008822ee4c005c6b515c0082080049317ab1080ae080108500f4a48032037c9000540866f550000988064080079d11340080b608015050022c480aebcf43800540f3eb0063c080031d03eed880f608025010006a4802808003f10326f4801472860c004e0800035a3dcf880cc08a69c700008080307973e000280800dfd625110802a1a943c007e080083302a180800c0c3078005a1294a400300800b9b0046ec801a082952b0006a0807e,
  0x806a91001a4880180802eb700fab8800a81bfac0080080198100094c803c02d8d400180800b9b049eac81c623c0a0006608096a7000744804a080006b0840408010080286101b4e080123d434c006808052bb001604808408026c901a71c801c08001370eddbc809608000132f25c08002082043d001204803a2b55b800020802b4f004aa480181a70c4007e91a128001217af1c00a808012bf099e6c8066201c880024080078b004ff0801608274d500012c808a1ca5500002080b54b0001cc82980824d0d00006c814401ade4005008097a500097c8010083bd5b000084809c0b02d4004e08005d5b04900818808005297f1b10825c080d4f90002e8806c09fea0001a08000a3230ecc802e193ad0002c4950280016265d7c00020839ccd0000f88024080037325510080f6080008b13d8cc8082080023b104df080180800709017760807407dc680042080079d9da7ec80fa0800a3d1a56808008,
  0x36f81001321d6a9c00320805ba300572880840800335025580807008008e902eaa0805c020b180012121d5c0060080120d00406c802224bdc0004408000a30d2a78830c03e120043c080013711b2a88008036f28001c08022f7007620801208047bf0197648002035138001805e648001008038c5005118808a35204400a2080013301db50802a25251c007a9e2d3800120801a11130da4803a0801a3f013650801e0800223080029502538d0020080127100fe5c8088c1a76c005a0800f5300c4b08060080064d0104d08032080122b053404803c087c64004608003cb5037a8802c78cd100016080ae7100515480b40802851046c44810e0810edd001a4080680a6d011000010803c242b18006c0800295080033d02bba10024080035b04983880b80803cf100397880d408159e300274080b808003370050d080f20802c8101447480040bb4c4001225f74000de0800d5500171c841a1a7ab0011c,
  0x8002a113867080340803dc9019e78806c08244b70000f08098080018500c34080167dc8440006085fa0d000078801408005170218e0801208061c7001474800a0809509000eb88038080042d223718814a11e084042a08c730003208000a316b05c8034c97b54003c080dc6f0006e480481d33c4004e04f32000061ef4440018024a44005a080009d071df080140ee748000a7b0dbc003008008531c8f54802c0822bbf00119c801c08013372387f48026080f88d0002f880160803059000b4c80e60815dfd000400817e29f13c0132023be00020080955f000a60802a054e7400240804ec100e7f4802a092a657000010802e080009508003ad03efad007a0800067080010d0825a100540805897002588801c0a164000263af28c00e404785403940805e210004bc8186080047f01d68880aa08001e701c77480100600cc0026086d880036080555b000fac80165702a00018080012500cb108090,
  0xffccc001a0801fff060c20805e04427401d60b5398d00000880220a55e8f00000c8024071d24006001acac00020818a3f0005f880ee08001eb017f34809e0807a5f005ad080160800025364ee483e008041f302027c80940872c7300003c80fe08084f1011d80806008000e90b2fc080300800fd1013460804602b02c01bc05c0c4005c4475e40018081b65f00124c804207f4b0002e080509300cbac80b60803d0d017128806a0aac04d00000c80240804db3028fd4800601ef0000265dd54c00180b6804008808001bb040194803c08001b707fcbc809c0804c2d005e1480720804483002d60809205a764003608003f51f30f0802a08001c1063d9480042b43340030081d4ad00009c80a802b05c00c00800b470c918c836228fd0001180800bf53cf990802c08005d1015c88822c082308d0004e0800c08005cf01f6f8803e080bdb300073c801608014e702676081a02669200054407e580024,
  0x800167023888817a08002b30166348058952ca4003e0800061080036d04d00903d808005cf0066288096023a5c00820e4018009e08051070053ec803a0c5aa8000c0801b6b002100802a1d91fc001880da14001833c3e4003c0805b67009a8c8038080760f0011d480100f93240018097c57b00000c80b0045b54000408001d308008db00942d002a318be80030028b4800fc100000d080003d604501011c082c69f0001d880d2a45b1c01260e96f800c408002870aa9d080cc09ec58002a0801c4f031efc802c08239ef0003dc80542de8dc01147b460400d8080021d00bfa48016080d9730035a0801a09c03403cc08008bf182374800a080003b087780806608006490066cc80240833cc100006c802a0808a5b0061f88084b097f0001a080097103a70c800cc132ac00520802011000ae080aa01c0cc004c69951c0006080acf9004ab88012080d55f0023c480c00646140078,
  0x803c4f0005c081720804919004df4802cac5484004c0270540006080062b4dc220801408001f70b67e8804c0804f6700ae608030081b9110000c080549cf618000c21f600027c11a468003e0ec5c40094080151106a374800806d4cc008405873c006c0807591002234801e7cb6f8002408000490c9a70807208000e9080010d0135a500644b522c0438080476f003c6c801a080010f2bb4608024080ad810007588018081fa870016e8800608002e30814848016080078b085290805002cdb000ac0801069110f28803c080c685000480800e08001153eefc4808208007cd17b7a08036739d7c000c0e7bf4000e0abdc0001e0804d0f000f2c80220800125027cc0804e15705c000208004c1080074f005f61004207861c0078408a54000a0808771000b2880145ae4b0000c0466b8007008008236c1728804408000fb08001bb1d5791020a01b0a400de3ca8e0003a0800b2d55d9ac8032,
  0x25770004a213c04004608036e301c41080240800067025068800e2f43ac0064127584005008955390000d480ee081fbfb000258804a080013d080050300c91d0028bdfa1400084c024c006401f5b400140808f2d000b8c804208001f708002dd059aa10052574e3c001e0800047080006515ea01002a080095f03ac5c8218ada9ec02468fdef001bc123f0801aa3ce63c001808023c9009bfc80825c5dd0006e40a924007e081ab09000c08808208004d500bb4480aa080d15d001540800a08000e319fa64806c08000ef060e7c800608fe680018032d18004808001b700d458800c5058300042080909b0082bc8048d4583c001e04272000140887dc300002880309e5f78000c080007f08890080ae080475d00069480286a5f6c0072080083f98457081440803299017b9880060814e87000534858e074040000208003730adc9c8012ccbac800540801a350060108018,
  0x88c9710000f880040f6120003e4283ec009c2da5dc00a2024c5800061b0d9c005e0f44a00038023a10008408001f33d9d4881660d5a14000608086390001b080600808b910031b0801e080120d00837c804a08a1c0003c08010fd001ca880040243c00188080222509e930803a0801ea10ea3fc801a1369b800184a8bf8002e0800265007254801e080813b01254080682e0690004008009fd00369080b408549e90000d880441031000082be2bac0012bab088001808004e11cebb8805c080017b05335082b8080003593b4808072351d0c001c07305c003805f3540004925e6c001208000d308000e9774229006e4867dc02c4c9c0ec0312083fbd50001c080060af99c005e93f948003c0800b115f5e00803608023950043d480600800b51002de48080062d44003a080161b040560802008bda85000020802e08009eb0a4e74805a,
  0x805aa30009a880240800503036b70800e080039700ae0480b402baec0304019f140014080006d0331e4800a08031ff0055c8803630ccb4006208001b1080020902724900b2084c1b900003c805a080055d03f66082ba073b64002e0800aed9b40f0800e080a3db006944804203265000b256b41c002a02ed2800121114ec0110bb748c002e07e4c80030080102b007a88800c0802e3f0041a0802c08002f9055ec8800a080cb0300368480620803c430056f080c6081f34b001324800a4aca9000080b0fc00024553be8003a080245f002e4481aa087cb6700003081c81141e0006c080015d080028701abc9003e0a9274007208011810bfde880dc0800c4100a17083bc080003b0c26a8806a3d3ac40014429604008a1ca768000c04c270003c0800b5101be688016268ca4008c080030502cfa4802e0801bf7001f988002080002b080025909c785003a9018000006080031d7eb6f48086,
  0x801b9101a080800a080521500237c80bac99ac800620800419033a1c80180cf7e4000a09330d900003080120800a9905a12c803c02c66400022ebcd000600802681012e50803c159e78001608003cb00c954806208023bf007f288010ad5d880006591c6c0008080023b7bd834802e03d0b000c20808eb1005414802404b5cc0042080083300cbc08096080107303b6b4807205e070009619d7c4002e08009f7004f388188080202d01949880607853a8000a0800cb30024b48006109ae8006e0801ad5001abc80040b691c00180b190c03bc0805245000afc80cc0800e211a519c812c08064db003644813e733fc000281526100030498b10006ed83584000619299800402580d8000608240d7000b1c800e08012730f3f808046083911f00042c800608005cb008d78812016a688001e080090700275481ac099f14d00001480d608005954e08888018,
  0x800b290b16c4803c0800eb71841a48016080006508000975195a1002a038d5400c80800fa3014dec802a1e97780010031308004408000b56bf780800c0955f71000028800c13b430001608002e300c78c801a08062270139708066abfd34001608023ef001ed880061d4d2c003224cea8008208008ef007a1c80540523ec0054cbef2c00d2080541300cab0801408008a500fc9880ba0809631000e8c81e6080038b08003fb01524900cc169970001008015291f293080180800e7d01b540801e462ccc0050055a5c00b4080c39d00069480a008006cd0038948026372d9000ee17799c009e062cf802e00f44b8015c08001990241208020080279d083da08022781efc007408a96cf0000448006080010d04de18800a080118d0d4bd4806e6641a800582089c800140801a3f00782080240817fcb0002688004366cf0000e9a924c008408098f900064c80040800277080041b01896d0452,
  0x824b6f0002f482a00801a9302876480300c9f6c00b63f85d0005a08cba59000074800608138cd002f308022050ea40006080004344bec0803608654cb00005480f803e63c019008a131b00009c8198080206902eaf4828a080245f0ed08080ca0817b87001e54800603e16000060802a55002694800e1c3d98002a0cd604003c0801ae30d8ff4801218c878000a2b20fc000e104548007e0891e49000044805a080316d0005388064080a97f004c208038db7210002e119d9c00500712b4002a0810b830000e08064080a32b0039d8828208088f300270c86c00801567010c4480320805003002c30801e080e8ed0006c48096085869f0001e8803ca7d610002e094491d000024800c08003f504d2ec80187ef12c002c15e804000c0575440058bd5ab40036081d2fd000360801233bf9400320823783000118803008001afd28d28800c080015b0bd920800cb827280042,
  0x19288c001e370988000a0209040002026fe0002a2d592c00043df674001a08688330000b081000801d9f01c6b08270116d300056083132d00010480045a78cc000808006d90d27c4800a262788039041ed2801be0839c0500026c8004080060d1421dc80440958f4011e08002690a3b3080e008003fb00545080a808010af007b208064086fabb000078800806e278003608006a303bc14801c080b9d1000564806e08039bb035bd8802a0800065080007f127c4d003a08007eb010a408032057fbc004e08139670001c0800a081746b0007748054b060c40236522d78000c080006b080008b05320100540813b29000188801c0800eb90046e0802a0661bc003c3bb29c018008000e349d3948368089d8c00282ad2e4003c0800cb908dfcc80200800119054c348066080dcd300017080580800097088800802008001df0121c0800a027d8c0006080011b027060801408510910000c8808e,
  0x800b57378f98805208005c90029ac80560801a93007a98802808000a302b5a8800e081e7400465eb09000300800233013dd0806242c8d4002e74d810004208006fd016f44808408014d5247b0c804e08131e3000258804a08131630037f481180801003033c24803c080527301c134808a0c265800120801e2511b94480da08007d306f32081e40807bc7007db88278080046900762880240bc660006c0bceb8001e082278f0000ac8040a7649c001a080f5470065d8806408072710029d0802008016250b77f0807008003352e87b080323b677c03480f2a5c000a0445f8000601a3dc003e0800821002620802a080006708000710654bd00a644b5c000aa08014b10035a48006080b647005360807c5bdfb80024084a1890000608042716cf40066054e1004700800aa901e650801e08045610076e4802808163f70001bc8048080138b19628480622035900046080075503ef0480c008004cd003ad480c8,
  0x60f47400180800f17066a74806e94e22000a806b53000520803ba700a9d480020811a805ee24e1d402a61306000058080a8c1000330801e86ed4c00481b08dc005a08082850002d08078080102103d4a0800ed8a4ec00280a79b1d00000c8038023adc002802565c003c08016d3101b5c800e0800fa30903e0804c4c3b78001e08006a309dcec800c053cc40038bb0eec004c097e2050000248006042ae0001408006110050c88034080bbcf007950800208001af200da48010085f83100012c800c08066070080f480984a0a14001c02ef5c00600825c67000174803c020424004ab89720004e0805cd10008fc807002307c001e07aad8030e080c4c9000e5c80b8081565b00098481f40806dc1001684802e08003b309ca38801e036dd4001a3b77e801b00801d99087ff8804e0a4254001c080561700084c80688341ac01b6,
  0x800469008e2c8020092fcc027a08000e50800371025291012810000a30726a082e82960b0000a02a39c000e08002092ebbe0800401cf68002a031a040014955e940072147fe800480802e7f0139e880308b73f8004608017c900854480422ad9f80060912eb800260801c8d0020cc804c6cafec006e0809733010aa88064080015d075ed0801808008db006300810e08009d9001974828e08023530375d880b00804e95016cb8802803bce8001808005273b7d9880380c2f98001e080448f0154048064080ca010001d482120a36b79000010837c0802b13000f78803e27bcec00780805d95002614801208002950a7fa88054a0bbe00004028c38000cca8f00005008003970185608058080f6eb000ab08018080006d026b808038060d300006a5deac001cd4658c0030080017f04b74480aa021b38000a14b7ac002008008cb0800a4900197d00340892a40018,
  0x8026dd003148810c52725001b811c1800006080a079008b34802e54e1780050084fe0b00006880300805afd002608846c367440003c3a7aa8000808001154a3cc880b208485f500003c8032024ef00018134540005404172800060812e23003d6c809a0800eb7136458800603f81c00ec1688d4003021ce540028050f1c002a0800161018330801202cbbc00488bb21c002a559ea80006080243d000a74800c08001917a40cc80c608009552a9d6880680800b1b0125f8829abe2afc032408080cb00d48c819808041f9021d5480840c6c759000004801c08054530026ac800e0207e0003c0807a9f000bc880640802ea5039d20805406b3b8000611fe14009608002592e7c40811408001e725a9b8802c17a940001c0801b250011e880300d25280012080001d0e724c80720803ff1025fe0800808006857bd8b08022203094004e08022bd0015f081e6,
  0x8884a1000078805a19de44004e1a79d8012e08d70c016c08ef0db00002481f40813115002f3c803c173dd4021c4041ac01d20a390800620800b9b0127fc803601b848006c272180003a43bd14003c0205ec003e080074b1477d88034084ca35000030802608009c70270c48016796098003008005f3010608806e43c484000a194e98007a080390101e634800c080130d0a7b6c800a033cd8000658afac00c00803f790089f480425e6608021c03798003bc42cd78023e1a1fcc007e0800b23774330807889b260004228b39c001422f3e4004e0800cf1008768802208c386900009c8026100007f02ad7880b20802e97001f44801402410c0054080139d0224748060030d6c001e08006bb076a388006082f540006081534d00028080700800053080010108e1a1006e080016701536480060a4baa100000880ca08024af001284800e,
  0x80006108000a3243011002a0ed5d400128046e8007007bee8001a080f4db0025fc800a0803ad5005b508020080060776acf0804003cd50001401a788004e08394e700004480ba0800eed0535b8800c07d000001e08a59b900008c80480813129000af4800c081f29b00036480060807e05013c908102080075700211c80821cee5800320804fa90007cc80041f1604006651aa700050080052fd87b70801008005030480308020080151f00abb0803c02e8e8024c08006c53e8dc0867e05881c00160feaa80026081b1010012bc8006080028308fb4080160805b1f000a14803c08cfdc00303f4cbc00362610f000020a2b44004c02844c000e08024f700fc888036080b3e3000854802208039a1035dd8800c0cb85000060da0ac003c08003f10310ec800e080044301411080060b2d2c00180205c4001c080581501431c812e0a4d20004008006856eb620800c,
  0x8030bf004eec800a127a40001a080b73500304480d8080025f0475f480486953ec00341295c40032080179b01eb00801807fcd00088081165d0009c0821c080748900d4888104080c2e3001d80804008000b508000d319cb01003e01fa2c00841499a400660829cf300007080b2060e1c046209a59b10000188038080f21d00066880accac14000080803f5f00cc1080487dbd20002e08005c99def848018032e44003801fd540024356d5c00040895a40014080275f012b848028080004708000a70678b5004a0803c89002908802408001a39ce6808084027358002803e14800180800dfd08f23880620800137080017b0292f5004e080010f02c76880340aa3d000260800259080033d01219d003c051f04004e200cf000ae3e39cc024051324400c430054c038a080648d0016f883001a35c8001e0d82c4000607ce90005417d4380006023e2c0056,
  0xbdabb4000844bb4c000a0320700114080ac270025c8804404d0e0016e0807d5300aafc8174080010f080035f048ced0064080040f00f30c802001fec40016080164f0200e88012086090d00005480060873b49000048800604bdec00320801e2f0e1f38804608002570ed1ec80ea59d588000c08013c30220b0800e080017f09bbac804c080f3c1001644802a9a2dc800240800db71f2180800208018770012d480460800043236e5080980803bad040dc080640870a63000048804e10eb04001e50a96000022a4c04015a08167690011e881ce080918500102c805c08026290ed07c81660800ed101b28883843cb040000e080880300041c8010080a2af001af4805c08000e5080028d08ff3d00d208002950598b88012080a5df00823c801808457870000ec80400e538c000c4fead4000e0fd820000602024c0030436b5c005e1da228002408001a5009090800e0803e3305b3fc803008015bb000a3c8030,
  0x800fe901007c81180263f40048084e73d0000e48042080013d013cc8805401a4300044080b5ff002828830c66c8300126089ea8f00004c803c0809a91003a64802e080079d0bde7080720ea35401320800cc7018d08801e0817fa500279c8008407314004613c6b0001408040b701910880040800107080028303180101021de32c000c1c9a3400d20802a830807c0815e0a257402fa081564d0002b08036a6134400ac0800dc704f3bc8048063774003cc0e97c00080804d5900e3bc805208000831cd1f080241f66380068080149901b48880160800b7b0019a480080815cad0000a482be080006d08000a703284100600809c2f000c80803418d9080060080064905e008804808006d3013e48801465b4e0008a08003fd004c0c801008125c900084c80083698b400ca080030120c41880ec0800233065ef080a20806e81004f1c80160801931020e80813e08000e9036fcc80240801a35008d2480240811d3b0006b48060,
  0x854bab00003880040804c15008280807a082df83000364805808004d500392480322b8c68005208001b1342d8c804285f6b0025808002a5262aa081260804fb70135fc8312080094f00f4b0803c595d580020019fd800420803b7100b2248048067b4c0058080013700fffc804a0810b5b0011e0804c027378009008040eb02869880240800e4b00efa0808c0800a491a90688066080234500166c8030037504000c080243d019c94805a080033b5a1a908046080051100d1c48030080062f0287f4807a2d9a10000c080144d013018804208024d70076b48108215f4404121d23e0023008026350496008046080b599001584802602121800600800fa30cf218804608001a55a42fc8006024ed00024080035f009df8801e0802051002a6c8014080097700544c803c080353b000adc80580bb5cc003c03978c007208000e901d2208014080016f01f76880300800a7f051a188004099a500050019db000ba,
  0x8041b7012fb485ae080037100ae208010080388f000d80809c080007f0ac1e880080802683000a18800c3a606000640be0c8002c96f70000120806ffd00022c80062ae750001669ecf40048080010f00f8f4802008077cf001b5c80241c532c000a03379800180809b77001368804e0a7eb9d00000c80aa01cb680046219894001208003cb0083b880180800679a9afe880b0be8598003c0803e09003f20802208004c10130bc800651a1d0000e023c14014e080032b009108807e080386500098481a00997fd1000014822808003d708005110054d503e43e05540018080521500f89c801c08036af001be4804a64fad80046080092f00eba4807e08005d5010a40802a08000e57d3ea480081d734c0028023514001e081d1cb0004b0802c086467b00003880123247340030080348b0007e4800ad0ce6000cc080010d147048801e3c3144001a08000e50800445020e19000a08004e1006054809e,
  0x804bbb007888802208015171882a4802408001c10226ec8038080021d0800407006cd500ca08005a7002c28820403f270000202d014022608024670b8b00802a60270c005c05ee2c00a0045c8400b01fed34000a0801d21004ec0800e080fad9000a9c802808002a5005484803c07c944001808008f9006bc4802c080094329e844814250949000c22447fc01860800139013e40821c08004431417d8829a080df09000b8481c808016190125fc800ca5d204001e429d90000608007451181ec801608028d50e017880300801073003618803c025f20004208002ab00c3fc8012026118001208006bbaa2c74803211e6d000ca292254003002592c000c0804a39019e3c808008010e700265c80c6036668003c080079d035860801008024cb04fe00805408a4c800ec046180004c08039a70025f8829608060370087f480d008d4dcb00003c801e08009eb02ec208030080050b337f808042,
  0x80059917edcc800a080236b0112f880a40b2a50006a081bad300071480b608005ad004f10828e137a1402880800ae5728f248192080005303560082580803eb90319f0805a083f2b7000184801c05fb4400240821d79000144801e080ddcf0070e080480800ec3064230801e0802abb00b16c800c88cbfc000806b224003a080445900bfe8800e08007790030dc801c080051703078c804839111c000c080142f020d6c801e0564c0000e08002a504f7b4807207a740004e0742fc00225bcfe0004e59826c0024080abf1002bbc80a227292800909f3a6800780801997002088818c13b6900134080bd1900018880601c538802042797a0034008002c50800409010aa1002a0d6c14009c3852fc001e08001074ac0b8800e07404400040808cab00294c8032c1a81000180800043060da0802834f29000480804a2302370080120fa6d400020801ea100ace88078,
  0x7b7ce8004608000d33390e4806003012c001e04ad900008080351706bfe080a80803d21000550800c0c9178001e08165650006ec800c091c9c001e1249a800d6080bafd002d0c80560841d9700017080d80800419008b60803a4354ec008608004a30f95208084033fc801000b8b78003cba77a000a8080010d011790809008006d900bd9081ca2f10340208080213500b5a481ce080009508000e5022111001e2fd3b400260800287118118805808f1307000018801e080251303414c805c08076f10045748030082aa4006a0f2e5000360853c2900006c803c08138c700035480362523c00006263ed4002a1285e0003ea917c4001e0802c8700c208806008004eb00d9e880820980da500000c802006935c001cc8ec44002a08178bb001ba8803208001fda77ed4803a1ac9400002080e0b700134c800c08901f1000044801014697c002ccfbadc0060,
  0x80f36700097c80b205ded0011c081208b00033883dc08001c906d0e08002067924001c08006230561cc80200804945000dcc800a0800d2100a170801403b48800400800d13084ee8800e0b55d400340ac488900000c80240800017365c04800c7e9f9c00b027ca1c002e08002f908003b901f0c90060080337f00b38880da45f1fc02c20ea750001a0800557009f7480a001e99c003608003e50314d0807430ab88006c0800fb510633080540865627000038808a480ddc0292087dfd500003080b6286f540058080b62f00062480c8080528100302c80840d285c003608011ab0f173080301a6d70001603a86c000610e2580002a6d764006a2407800036079014001e0b0b6803009825d80002578bac006a09ff00004a0801b2500577c80060802905006ce082500802a5f000b408086091254300001c803a08004eb02874082c61dd98c007e,
  0x80019100ba30802601c714003a16e7b0004208012d102948481220802a890d3b98801c08013af320f108074080005308000e508fa69000c083f053000050808e24a56c002a23196000682a97f00016081e1ed0004ec817c08005cf0065a48274080038f03df44809c09b895700000c8134230534006008003b3347e24802e08ed1a3000018804232e0ec002c01a23c003608000a72de90083d80c707000960806d4f00258480460355c8009c050b20000209120bb00001480160333f0003c0800eed046e4880500801e8f001d488246085c0390000bc802e0800fe90735f0802a2794a40012d90968000c08038a70016e080240a0f380032046f6c000a02196001260f3ec400560aa5647000008811a08019db00a7e4809a080007f039180801a0802cef000f64801e08001df0217f0803a080985100170480720801dc5085d88804e14d5340230d7120c003c0800f3137b7348048,
  0x6f0568001e0d87ac013e05eb1002400803b11000ef083a8080044908006650064a1001c0800137080062f015c79002c08066890078b08028080017f666a808006080041b0203ac80240232140054080109d0503f4801a07ad7000c6277ebc0042415040004608002a506791480064dc68800249142e000ea081391900033c80680c6a64002a08008f900b15880469e523c002008723bf000034804e08000bf0800119689c01005e085266d00015c80060cb5980134229d30005237c1ac001e5ab130003c071b38005c080340f00764081aa08216c100077c82620559f8032001a81800f60804643003e24802208491890000488020080c28f0016a88066080ace700025c80160801b2500150080180807dcb003f9080420800d4f00284480064752c0010e36926400f20800c07011140802a134314004608038c5002d60801409f1ca7000008801e0800fa7008cfc803632f2700040,
  0x80150b002f6481f208001df062ac0844408028db05c5c880742776900090080089f0506b0808a4a0d94006608dee3f000010803a0805aa30008ac802a080066551fc18800c080099b1915b0800e039e0c000c460c94003a0823d590000d8800e4d269400120841b55000488801831d2b8002803b1a8003608037a30103d480b6d8f4f0002a05e6fc005808023a70e87c48032770f3800180800f0b0125388012080e4710005e480e810d3dc0284080230b00263c80caa395a804080800e95497fe880fc080004f08006470597010026041464006c01cd2c008e51a440001e080cd9f00027c808c03f58c000a0800e5d005268809802c55800540800ec3003280803c0814e67000968800c0805dd700073080360804dd700a13c800a0903cc3000030804408fd38004608006f728028480f608b7f3700009080d835694000241000061408738804a71dd64000a08001f329a3908074,
  0x80122901b96485880460dc0052424a5800240800c0b035040805608010c108fdd480240812f5b0003d4800a0800251007e18801e080214f10bd8c800c0800e2138324480482991fc006016c43400a20800e27005610800c6d42f80036080049d0030e4800204fda8004605c01c006e080c3130030208054080283d03fe3880300800d13012b68802408079b1002ed080ca0de1d400667f8c9001040383f8026a0a445c0096242bd80064080093523a5a0831a39b6b401aa01b508001c080fa5b00426080060818a870001bc803c0800223073e54804a08008716321c8804268d62c01000800ceb0078b48036080644f0006a88030030a68003c0826f41000540801e0815b3300036c805601a8e800060eb42c000606e14000120418b40022b80ed8001208019cf002364808a0ec1600056080472900055481840647ac001a080049300de98818a,
]

theorem S0 : RSFrame.seg 52065094000000 52065094998050 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410504500110510514105155514001455514554455554554001551554155551555555551555554455555551515455555554551555555555455555555555555555551555555414555555455511555555551555551555555555551555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555455455555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065093991808 0x0 D0 7497 = true := by decide +kernel

theorem F : RSFrame.finOK 52065094000000 52065095000000 52065094998050 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410504500110510514105155514001455514554455554554001551554155551555555551555554455555551515455555554551555555555455555555555555555551555555414555555455511555555551555551555555555551555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555455455555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065094 * 1000000 ≤ n → n < 52065095 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065094000000 52065093991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065094 <= b) (hhi : b < 52065095) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065094 52065095 RSData.cov b hb hlo hhi
