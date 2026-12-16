-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999862
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:38.305001+00:00
-- url     : https://prove2.me/submissions/a7e05dc1-f932-4ed9-854c-45bcecb8f26a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999862. Every even n in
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
  0x801a6b000bcc80280827c5b00012c812208074e100154080660e647c000a0800c5f4c1fa0800608004a90041ac8036080007f0218e8800c080398b023850805a080028102f55c8044432734006a67f8c0022a080006d06e7a48012080077907e568805a0826f51000064800a08024f511580080024e9c0400a826efe40018080a2950011a482fe325c8004940822dc30004e8802e08006b9dc0be4801808448c00560805341026da0802801c050001808a0405000060800c08008ddba8ec8801408002cf00e720801e08029050d77a4800a1d3010001208026530189b48008080041900b89c800c5944c400107b651c00060c48780018080166f074868801e080a88f0003e4800c0802b3d0b5644801803ed6c00183fc66c002a04362000260925ef700002c806608001eb00d8b8805e0804fbb000354807808001f70f57cc800e096380000a080181d00fad48068053cfc004e084391f0005009604,
  0x8001676a218c80480804e3d002a8480f608004a900834082100a61a0018c3f55f800ea0800049080008b17dda5000e081467b003928802408017e905c230800c2c59480036080017503083c80121ead3800c008461cb00018880880800107080025102131900c89bc738002a08079b100e5cc8030099068700001480e8082665f000d74803c12525c007a1657a8002e08033fd0038f480482a000c00445ceedc009a091c9b7000030801a09895f3000014826425f46c039608b7c0b000028803025d6980040044ad80030082f43d000078802a080c13700072c8020080249b007a3c80041e885c0024080c3ef0088d48012134880007e0f6b7c002c049f6c000a080254f006e888008079ec8003c0800d690545b0807008003e50385b08048476ca0003c080062f03244880068586e4008c0837831000064804609454801b012c5e800620800175059164809008018430009f48330,
  0xa69c0c00824fc3e0002008028750177a0803a0800d3d4b501c803672ef40002a02910c001808084a9015ec4801e02e380000205d91c00a024156c0018040674001aa5aa7800300832e3900017880344a1e1000620419cc0016cd2120000c0800071063b88808a1ac5d4001808007730224dc8062080224f03f10080d8080283f0191b080a6080089f00b604817004f1cc00702000007af1c1c80e408538bb00006c802608040bd023f50831e3794b4022008313e5000234804e0800b4701aa1880300dc128001a127f240030080132d3c22ac80c002ccd400100800cb9017e4480500801655007e04816c3834540086644e00000a080e31100791480920f6c2800180801459003e988064080006b08002570454b1012808006a300548080ee18d7f4002008025430008ec8010080080f004c2c80140803457000eec80460808edb000a508026032f9c0004,
  0x4e8d8c000608007cf853b68801e16918c00e2309dc80044062710003608004fd1367fc808e08000c70141788038053228000c081421f0002c08012084586f00008c8046366c30002610dd4c001808342df000094802e0800dd50057d880202f5a080052080309500122480303abeac005c97072c00122d633801f20802fcf003ac4806ad213e002400801273014460800c08000613c919880261053c400ea2d266800cc0801d390020f083de061f04002a08001af018100803a08205af00057c802401bda400a4084157f0003c4802207ba08000c083cedb00006080ae5ac534001a0807f43001570801e0ff59c00180801a2d000cac8010c37fec006c08004a90c983480500801d3f0d9f3c8016024960000602547c003c08008e10195b4805471df3c0012080010d0e253080140808365003ce8802808001c100850881d6080a53b00901c8204,
  0x80004714b760803c2148b801de0482c4003008016b5002e74800c080191502efa480020803599003470805808015c108bec080200800463056200807808042b5000a10807008045ef00849080502220d001b40806c05015798818e08003e500f694805439aeac000c08016e101be9c809acf0c7800c20f31b4007e080067f0f2408800408498bf0003308002080062b0d501c8028222e94027e077440004e080266f0011bc8022dcea200030080010108ee0080bc08062ff000a788138d0989800c408001993cca508014bf6228001608001c10384b4800c02f31c00ba1d3790000c080005309eef8836e73255c002208016150a22b880200b226800e49732b000340801ce100235880120636cc00260800a67002be8801208122350042748018075d1c004c080a5f700015c8024abe4e4019e08007ed02a1f880c0081a4f1002058831808f0c0100004880de080058100fd2c802c,
  0x5067b40032080215f002518800a024b34000c081ac5d0004ec800e0800dd501bf20801e08011a700118c809a33111000c00820cc50004b080300aac70001e08664c000608668cf00010880740894e001a232310c001801f6ec0020bcd29c00548cf74c0034080166f06f57c801e4d8e600012203f7c005608012bf00a31080a808002930478c081060800377080078b00732d017c174dac003608002c5080040900c1d10172028b9c02761122000098082f60900041080ca0801393001044804e0801d891357e0802608007cd023fa480060802ed30544d8802230ff9c000208003a135de0080520828ae300009c801e08425230002a0800c080a3a9002688807e08193ff0000b4803e0803f0d007ed0801e7a1f2c017209405001ac08d38800120813c7b001dcc8078386edc00ca080010f04ecf080c00439b001647f4128002a2a99640030080161b0bf59480ea,
  0x8012b500a0f0815c08000fb04b428813616a76c000c08007e1006fcc83fe080820900023880600ff058004208000d308000fb05f74d005422dee4002a0800d8d196798806403fb10002c0802d430052e8804c08000f10afc80805a4cfbe400300830efb00023480360800611089a0080084b23f0004e08002950af7cc804006843c00660800a9f006eb880e408005fb0d56c08066081473100219c81824ebe7000a008001cf019f50818e1fa1ac001008007c303be8c80140800529d9bf74800408003ad01b8ac808408007cd010914818808000e90f828481cc06fb040182080276d0016f080220e6304008a1052e8004403b170002a0801855011e04800c127a44004c080025fd19934803e08006ad09d0d0801c810dc800420807e29002154815e08003730045b8809020e348011e0a7659f00000c848ec6cdc000222ada94003c77d624000e08007c3006538811a4077340094,
  0x91f3d4007808001336c4cec80440800191080075700aa9d01e008018d700093481740800335015a54801608000df080010d0351c1000829b67000160800a570085748014bef664019608571000360331ec00241db164000c11dce4002616059800e801a92800e408001259a7e8081b8127ed00016080050902f88c807212e1000006783084009808019c7121ff4802a01f1b0014e08020fb014724800c02e914000e0992c1900002080b8918f30013a0d50bc014808002bd02bb9c80144a5844001e278c38008408ce40004e11ae5400041eafec008608004eb70dc5080c4b884c802540de62002203572a00024080b1b9000618805408018070108f0801a0deb5c001e0800727018ec0801c286008005a6008dc007404c5d400fa08001a3536c288008080283d0a941880be08006850f44f48050081333d0006c4804e,
  0x800853006080800408309ef0003188014496430002808098e3002a00807a0d7ffc00540804f850004348010080023b34d6ac8038296ecc002a0807d59002c80800c080041908a3288018080a59d000218802e08000e50386dc8024050424002c083786700007c803c14b3b4001c1ef5c404800800185014fac80060800277324d8080260801af301510c819ead343802ce080149f004d1c8096066030004a08013d500182c80040be464000270dd70002a0564d40016132b7000500804eb30024d0800608001850800373010b1d0004082737f0003e48014084e96d00005c806008000e3080039702077500640802717042cfc80440721f4009643a368009a0800c410107c4803e08038b7019fa880be0a2495700000c810a029798003602ec7c024c03211402a60efee80040274d28007e08003b300a104800c080223901f53c803208000d30197f080100808e8d004230801e4b9bc40084,
  0x25710002c08005c9054b4880060805a4d0107d4801e0801b25016d50803c04c1f800b20814f5d00024c802a295fe00030080095900c540802a83d6b40026024fa00018080031305dcd0807e08006a1058cf480361a13e80012080044580776c801e080398b0003e880340800641a0b0c0813408091c10030e881fe08001b708001c1027705000c11f824003a08005d50a8570805a080009703492c800e239f80004e08003d7080063d0048ed003a14d390006808045bb0131e0814810000e5628a108038080af2b006ce08072067eec0006034690007008064c90004b0800e02b5ec01862692180010814db8000208002510be1d4800602ddb8002808000a3040a588060085c8810000488300100015d00b5c881b00ae73802e879747802a08b2f18001402ef9000040802d71000918800e081a305000f4c800689542000360289cc000a3a5c60002a08001755a9bdc8026,
  0x8b1a4000be08006c505100c8014022ebc000a03cfa800180c42a8000208296dd00013c800a080acd9002f408092543a94000a080165501a2988066095dfc003861c4e4002e0890d130000908242080017f029954801c080006bbddecc80260800e9b004888801608003fb26288480500807381000a6481c00598ec03060801a0303a7108044080125f0190288078101cd8019808007270020d8802e0800aed05121c805008083330001e4806a056a18002008050930049a8804602eadc001402182400702c9cc400500e59b40040025ee400660811339000708802c081649300010080100f5460004404e87800789d6618004008008c300ac98817c31d6f0001021783000020870d6500010480223e830806de080023b05ced480080b37a4001e791a800012d4f2fc00220800f4d0032e8812c227dc0004e0800a7f013074805a,
  0x5e53c001402d59c001e0801471000c88802a0800a7b026474800622134800120f9e2c001e08004cf006e188022098eec0032500210002815d020001e08034190145bc821008089510001a482480802ea308de2c85b808000ad080014b0454dd004808005db7572f48016100000b080003d9ca2d9006c08025d907cdd080026c07e400160801cf3009480806c1ae5d800020814bb10001e4802808028bb07a91c8008c0f2b400120800209123c208096086bb4000408037c904ebac8042080008b080028301df89004a0804f490004b4802808008a520b62c807825076400080803e050016dc80a008002d700c3fc803013e4bc001e084dca500034880e4169020003608004fd015cb480387921f4002408063170080e4852e0bebe0042608ad15f00007480340d6e6c001ebbe690000e080396b000acc803401cfd400480814ce700135c803e080bfd5007520800a0801181002d0c804a0800b2300e078803c,
  0x800ceb004868804c043a4000080ee3f0003c02619805ee08010f30541b48180080c349001f3c808a080673700948880a003ac38000c0853797000030800608142b5000384800208091270042a0801e081b6d3000284808e74b1b8003604b684004208016c30529388014080029308003290256d100100800e71002670801408003e515e25880303d8458000a080906d001cbc801e04bd6800ea08030cb000b34807a080060d00b0f080780800dc74d08c080760800eb121b1fc80260801549003188803419ede001aa33fe040174080b8f7004ac484740469ec022e109b60002012976000360ca12a70000048006090ea3f000028803c319ed00046082a137000b7c80960801ac905fd48806606722400140807fcd01783480667f3568000408000e308003a906f511002a0800347a67dcc800218cf880024080009d6f34f080040a8f18005646b94c004208000c7013ef8802413957000ca,
  0x800527b44074812e080110504301881aa082cdf50001fc80404988dc010a08042890018808282024a7c014a9b83b800520851a550002ac800c081a9c90002c480180803e33001074806001c1ac00060800fef038a90800802056000164b57e4016a08006d901c8a081140805e9f00657880040801e2b03423080200800905179c30804008005d11c3e90803c0800eb7484bd8801e094323300000c8038031234000440b8c40024080070909ee2c80500b24d4005a080137b000bd881fe0974d400100800089080024101edd501b80802719003f3482ac0800b990024bc8028080683f0230ac804208178430004b0800c08012df002478804e29697c000c08100f1001f44800c0968c4009205f258009a08020e305d84c800e239618002208333c50008f4800c081f09300072c807237e6a80084080134f0e3850819408008292ad4c8802408002c530cbe08012080e46d003d248022b66328002408005b362a330808c,
  0x1bfbe0005408026690068f880281c972800020808c39009f2c803605c458005a08053630042ec802e22b858003201ee84006a01c2f000140800fa10068d880300801df90012c8805ac52174002ab68d20005201be94018e3f8360003c080465d0005c880580801b73002fe880500800dd300a01881123b88e40042080023b03cc9080023e4734001c0800c61001efc809023c07c016a17a880009608165ef00013483a6028d5800840819d87000f0080801b8800002408008510c2558802e049f5c005c653b4c0066cb3288000a0800bb7551b5c806805aff4002408041bf00cd6c80721c9118001e08010b10078a4809c089d95b00007c8040080398b00ba3c80d4080110b009a4c8138080120d005044801652cc50001e02409c003208045af000350801c1f6368003808002b300e248807c080a7290025508038080032b1957a0808e,
  0x80002f08004550b85d9003eccbad4004e08005bf04ac90820a088c7190000a480240801f9d00178c804c034b24003808009ef003ebc800a02794800540b6d90001808019ab00228080201dc540001c0800071141d98800202ef04002a27fe90010c0be48802d0269c8800c0080082900e598814a025f5c001a027850007eab28e4017209e730022244082c00de080521f0014708062160634007c090c3c001e1cf7e80018081ee77001638801a0fd99c0006097fc35000028800c080762d0031708012080276d00625c805a0800f0701745880400809feb001128802667df5c006602b120006c23a21800280801139005da88206080c9370036ec800c0801ba70447348048080f2a700013c801208031c701cf6080100800c250032408014080317f00d8f881180802659009af880ae080044326b47c84c20800b2d00b0b8807829fbf8000e02671c00ae,
  0x80227f0270ec801603a428007a081ec0b0000f481aa0958d002e841602002e202ba8c000609b5d000828945ac001802fa0c0078083b52d0004d480020984080010080a0b70003488072784c74004208000b3021de080cc034e48003605b0bc00d40806e3300b644805a0805ad30002808028080089f0564f08008338660004c62d76800320803865001384807e0c573800dcd8bdf000303aaa9000360806e170011f480560800449080074b006b9900600802d610033f880f43019b002944a746800ae08600c5000174802a2003b80008275b88000612c044001808002dd01fa848010080357b023afc801a080019908001eb00a7c9001808041cb0007e8802e080061f01db74801408564f700002c81260263080070081caff0007f884144f1010013e04c77c0074080062f00553480280800e7103a3ec804a782e5800c40800727059700800c,
  0x10509c0012087c9f90000788020080075100216880be08d8967000054802a08008ad2ffef8803603f65400860800049083380812a020a6c00087b9f5c00a2045308005808035bd04123880ccd8933000480803b59004e00803c387768003203b0840096352dd800820803dc103f1bc805007c414002e0807c67012c78809e08041b7007b44803c0800859058bdc80fc08012d1037a3c81f28299a8019e080094f002804803408006f7006bdc80b008030b9054c04800a0805cf90004b0803c086cd33000078801e083f07100003c802a03cd080002080cc89000e5480a67780f800a8081553f00010884a0230d280006cd0094002808010a518cfb4802a0838d61000168802c506ba0005404ddf8001008000df01159880120e7f84008a28bea000200802dc50239e0805808012bf0026708084083d10b00058880020801f9902866c8006076fe800040c83d00056,
  0x800a490170e080460800a3100960c802005b7d4000a08153a70003c080b6070d9c0066019e980078173b28027c08001af0802a081bc2149a8000a24e8ec00cc0c0fcc002a080f69b000f788018020688002c01fde0003402b458008a0802173156b0480060802a97005598801a08051a30007e480465496d800540804ded0017d08326083eec300017c803408009d900e3348012080004308002ab0605b900780800841344a18803e44d6ec002a4bb0480010041b6800200800071090c38815a095a68100000c800202cd8000040800de71cb8b8800608002330bf2d48096080002ba026c080120805a13000fcc80020816ff90010b8801208003b901e02c800465c25c0014080184d016f3c80100801ac9008cc48006360e2800440230b000a2c346cc00764d50e0005a082e79f00015c80e60953b3b000020837208001c9773bf482f40db3bc0028080014b0800161039ef5000c,
  0x4d2c800240271500032082991b00062c8036080074b2168008010080472901932080360b0f940036080240b000b28804ac24fbc000a08052a50007e080923b150c00fa087169b0000d880c210c30c00b20800f53010c20815c68d5b8000e3e07a400061c2380002e03b304007408004454e8cd480cc08272570000d48420429d84019e082cfcf0000f880242305a000120800833026b048016080401b00393080540803805006228801267e6cc003cc2d90c001a0804e3502d298802e08011a70018b48086100002f90f6108052073974000808001750cbc9c804c080429700717c81c8081cfdf0006cc809e080f8ff005138804005d19800a8051a6800800800c0700c92880183a58a801cc052b00003c1ac62800060801c7301da84802408005d5031adc803811d9c400fa08000ad0379b08018284d6000cc117fa8015e37367c0096,
  0x8b96a700003c80f808072fd0061ac800608006c506434080063cac6c005808000bf023d54803c235074001808017d500360c80600801ee300a65c809803e42c0016081e4a3000cc08038051890000c080247f08e9b880fa061fbc00320226a0001c080202715ec8880500cc2a8006a080006508004090537cd009040515c00a2080069d067e30805a08062dd004ca480080801c4f001ad480067ce280001e515ddc001239a8e000660302fc002218a35000320817a1d00028483a801af8c001c0800e35005f1c8012080033721fc00804a0803e09000cc4800402415c00420800eb7086220806008008ef001fe0809602dd5c012c081370f0008ac82420802921001e88803c0800259011aa0801809baa81000010806a07f434001e0811f63000a208020540e2000a0080017b34e720800e3f8e7c00c6056fc801cc06b5e0005c9368a803a00800373c643088048,
  0x418740038080300d01264c8018080acf700032c8004080051500939c800c09612c0012080132d027f48803e0827d6d000104803a08205130000a8800608b674003008013ed0010d48038081650100022c8022080022d08004a300ea79004e080c4bb001734801e639de0006c080417b00310880420807fcf00aca4805403c954003808002e7128c74807803c8bc001c080073700b8bc800c08c124003008001a57af19c800c08095bd000864800eb18ee8001601aa54003025113c00f60800641003ae0800605d0840078080023b1adccc8014080055102c5c4803c080bcff0075bc807009e07c00260801f0100386880704f6f9801ce9493a4015e08001b702e96080601f27a000644fa088002c08008f93ea140808a08e4fa300002c8034085dd4b0001148080080093503415480a8080146f00687483a60800b3f01f0f8805008059ff00549880120801ea1002ce4803008005d50ea524805eb584c80006,
  0x231a800200805387002b1880f4029490012201da14001008014590c6cfc801805352c0020080277f018c048028083f6ef00003c8020611cbc00a60811f7d000720802c0ed1b80006024c7400e208001b7015498806008006f108da688686082739d000e9c8108048b6c0004080e04500033c800e0827c9b00023880280801915002f88800825e658004685e864002a081097f00019880260e5cf400221846f8003c08225e50001b0806e02f37400124084700070084a6e30002108072080184d000aec8038080928d001e5c800a08aeea1000018803806c098006667d32c000638a7a0003c672ce8002e08f8ec00e4080009503a9d48002d41040001008001390389a0801e3c891c0032080003d08001a3049c010018080b3270004f0800a0d07ac0086080472300169083121101ec01e00800dd503fadc84e0081e14900007c80640271ec000c,
  0x805c750003c880525ca33c007a117c20007808017f3000ad0801e01dd6400660b5028004c081d4ef0004b0800208046d302945c816e08008cb102730802a0238ac007c93e5ec000e3cfbc8080206522c018019a3dc001ab98bd000220806c97008904800c08009f51d868c800608005d500b65880020804bbb001514801c0800377494cc480081c0324002a0273f800f40837f75000420801a08db44003aa1b818000263c914001808008bf003bfc80120a9ea0001c0272b8001e08ab8950000b480c2042b480018a897e8002a494b84001eb1a64800b402468006364827a4004e0800c77625d4880040800dab03b070800208052ab00077c808a08011ef001178804e080dac9002fbc800a080558500f708800c01d5500032080003d08001b108788d001c086aa5f00003c800c0800b2d00507c80323984c80028a2b4180078,
  0xa0163c00400a33e8b00000c80b4080049d171444808075ecd4003c0802e250009ec80400807f8d002f7c835a08001eb5d373885b40b58d0001c0803ff1000e8880322b69340022080319101b5708024103218002008003b9078878800c08069b30003108010080015b080092300c5d10086025ab4004212eda00028dc8cf0002a0802383000864801e0800025080008b06030100980800515021eb0800a0800011c9cb04801a6b8c580030029878002879096800480330180026385fb4000608015c500397080900844fe700011080b8080007108005cf052c21005a080031d2f5b6c80962c4180007a171b240012080644f002798824a457ecc02d60802ba30ca608855e080028d70854c8024083c3f500008480320802b3d03d240800a0802197001c7480080828bc10000bc804207b478000c080d5f5000a00803a08026b3023f3480360804a57003f60801e080085d002514801e08000f1080013902d1f90008be3d180030,
  0x800241020be08030080ea35005700804e08080950048e48018080b5a300069c801a0c0800001c08002831324388038080c293009418800a0d5fe40026080704f00404880a208001750135a4804c02a9540008080d28b00091480060801639003b008024d87b38005a080175d15719c800c080460301966c800608075eb0111a080a0080079d0043e080de08000d30ca1ac800e08007370b01b8801230321400301449340012080082176b7608054080703300f5388012084bf530001cc81180807ce50003fc8098086575900007c8174080a03900055484fe17da30002a08021c1000fa4802e0802d650009608026364fdc005a0616a0002e0800d8b00561c8026481a7800240801da504c510802e07194c0006080031d006018805a0800fd3005b2c802a484b00007e08617750000cc800c31fb3c00020540b8009c080011905d2b080169184bc0012d58ca0003c0805fa1002778802a0f012c0044,
  0x8000fb00f3d8832602b814027a0e641801264081a40008080a03f003034801e08002951a81f080360801393002674801214b4c0002a08003b3693d948006088003b0000a080280802a1d001d10802608006fb003bd4800601cb08007603c0240078085e8eb00006c801260a4280050427fe8000a0800af30bfd2480320803cdd05cc6080120803eb90539fc80700f03fc00980248b4033a08049df003ca881fa080043f08005ad0039350072080153d000ce082ee0432f400fc0804bb303415c800a1b3258006e0800bdd0cd7e4800a10000352e0068802c08010b10012b0803a5ac9b40044080927d00053c802a080004908002692c4761004e080037700620c803408003b90b12f4803c08017e9001bfc8042682da0003607ca1c008401a2ec000624d560000e0be3dc000ad73e50007e08d91e100003c802c1d7eec001c09b0f4005a01d07004d408002230b56688114,
  0xab518005a08030010069dc806408032d1082e24801231e678003c08006cd00b280801e080b7130088bc800208009551c28c0802a0be64c000608000fb08005a7010f61004008115a900042080ce9ff73401f60801459359e688062635944002801c4c400660821c95000348807a086cbc005a088df0001c112e480008bb76f80010061c98001e080183b0029ac80140800335019fcc801209adc3500002082460801f75003454846e08019db016e5880100376c800324df7f400100808eb10005dc800cd978a4003c08007d3034974801a08e794700001080280809b770024c08014d08ed8000c080013d02ad00800a0823fdb0001a4802a11ae28003e049c54004c0aa424000c08004a30f7d048012080010d08001370237a90044080139d0338c08016188454002a08149cf0000c08084080094f003e2880d20a26f3100000c835a035d60006e068414002808011ab0032048006,
  0x80016f00fd1c8024911914005a08004cd0dd810804892b420003c1f84d8001608030ef00141c80240809b4500021c8048080042764c26c802aa72350005008048790003d0806c0801afb006868801602b29c0024155c34005a42eaf0001408538730001b880a2080035900de7c8052088b60009602577c00d825a5bc016808003a96e2ddc810e08006c5005e3886240800373004cb080740f51f800060802773001384804e080006d3eba0080280801393007a708008082c2930000a0801208078bf00898c801e063bc0000408002d7006348802a34e1a400560818c89000938802a08248c000c089dc2d000074809a053aa8003c0805c290022e080c205d7f4006c9bc47c000c0801ead0ff98c804e0800593082cd0c0be08002ab03258c8030080654d0036b480424f10d00074080c013005528805a0804a8f03410c80d208003fb08005d50055f1029e0ef1b40242723310000c,
  0x54cbc000c08444b30000bc802808000710f1f8c80446d47f400168d3f30008c57c3680076082341900093c8006bbd1c001940805245000548807e08001af0183dc829e07746000481e5910002a0803db500168c806c0c18540030a1817c00d8081090300162c801260d7d0006c8c3d18033cb7f960003ebbd564009a080555b000570803661497c002c51f59c00240802197000df48078080d2170002d48004081459d00333c800208001af36d5b8801261b2fc001e083674900012880d2085f2bb0000a480060800f4d00186880160801f3901cd7c80082edd4c0082080bb91001278804204841400568a3a180520080059344404880840800773aa12a0806e0f524c000408001910f6f3c805a03a1b8003c0801795005fd081a0081779d002090800408009a3002178800c08000f108001e701c6b1005c080349d0007488012080047f01d434803c729fac0018,
  0x55984002e04d7c0002aa3d5a40032169018003a0c573c00500804a450004f4800608008ef02a5d8805a66831400104b4d94000808006cd8f9c84802808001b7034cd480143dec5c00a0c2dccc003c080a80b0005c4808c080521500442c8028080003b2be924801e0446d0006e08182510006d480060854dd90001a8804208230f90003ac8084081889f0000ac81de0804f190106808198080048b00471082640800067023b68804408002f910d500803408008831019b880120c5e7400140802dd304a87c801e080e02d001e70802a08008cb054ca4804e080f31900056080241e98d8000a065c9400c221e2c0000a081ad17000354801e1025d0001e0800cf1114b6480e61c61f800de08007b50274ac802205b3c8002609e3fc0078080d591000214800608041bf0008e0805208001b106587480020814c5f001fd880880d0f3800240434a000ae08001a3127bfc802c,
  0xc3073400be0812eb3000270803283961400044364c400140809f7300e08480160813dc9002fd080c088cad0002a081adc10008dc800e080366d058600800c08025b1005e88807808023f300188880666e145400f0068f0c0028380e2c00140803b2100050c801c08000d3808dc480320812f4f0003e8803c08000a708000b50ba7c1002a912f7c02e202efb800940800e7d14748081be0c5c7e500000481860802acd0357888276080080f0a08048196080202d000d20801808196d50001b0802c896d08000c0800be1001cc080160800115a99914803e0802e1f0318388082080501d008acc80180800e3b02535c8002d6f7e0001c080003d080061705cf89005408640b1000180800639a704000207e130002246fd64001a0801c9901227880c6ad599c00d6b9cdc00426102bf4001406e6e403e808000bf1d7aec806e080025f0283a08022080335b003e4c80781ec8f400200800305020fbc8048,
  0x59d30000c08d57f700001880661f74cc0162aaf2c800381cecf800940daf10021e0a375c020e824bc801440ce07000060bc0ac001408004810053d4800c0b1d3402a0879d3400ea69977000540a252e10000088006080025f0d42fc80220800a7f00a6c88002080016f012e3c802801d69400320800cf7002f0080a6084f13b0002948012024b10002a0800cb9001eb4805a0803fbf000d9880020a7dec00ba04255000280803dbb0042c0803c041bc8008640f6cc00523e2758003c024a20001e080ede30001ec86b40801a2d06426c822e0800be90e03a08020037820000c0800aa98e8178803024f568002a05140c006007324c001802e9ac001c08001f708002510340bd000e4017700010080b0cb0006908002080076d017284801204d0f8005a080172700116c80280807bc700030c80120800b15080220801a,
  0x806493000258806208045410047e48040040944002a1102e00056080392900049c8004070ee40006026160000c21f91800200800a67009d48800446b78000a40800d0f002e28802e27cd14000624a830004a08073c9001b048034080df37000924803e083f743000098800c08000fb080061f00efc1005e080b0690099548014062b6c000a081106b0000d8813a342e2c027608156a9000748810c0800059583d1080261a635c000c08001cd2d1b44806c0ae964000408007450034d4802608003d1925cc08004068a18010a4eb6b405160801fbb175e2880280800df3008628802008024fb0015f8801c0809b8d0016b0804208627a900018c801e0a44f0003608046df00c9b48006080109100e9b8802a08044db0383c4801808017a52a207c80060ea3a800680801efd058f1880223eeb8400247b4014000e048b300052080009d04fd9480f802cb04000c47368c000a,
  0x8112cf003b9c823e021eb8003c5d03f0002c080013708001d30169a90052cd3aac00300365ac001486582c00180801b6510ef4480300801e950024f4802a0805db9007df8807008001c900fa98801804a86800140802fe708597080960f316c00900800ae525636c802e3c586800c00800e3b00205881920fb04c0708080411500168c8002080549d0010d0801008002090ce4f0800208047e1005e7c80d208039dd00b678801c0357f000080cece0002e01aed4000608082150017e88036089354b000024800e080d7db000110800a0800e5700174c80c00805df10007bc8026590210003c63f68800340800b29002c1080180cb400002c080269f001588801826cf68002809ebc8003e03c4f4004e09cad000b45238880012100002f93e39c826a0802a6d00d2b080720835621000254800a08000b336f40881100cff3800dc386be004b82561f0001c,
  0x8483a30001cc809033a844009608019a9236ec0802405ead8003408006ad01c05080020802ec3012e2c80600fec2c00165caea002000266e0004c0801d39003b88808a0801a69071a6c800208000a30789b0805a1020d4000402037c00380800053080017502b3cd0084082385d000a7c80060805f11004c30801623634c0084447504007e0801f4908c4008068112f700030080078d00ec9082d0080c4d30077b0835a082538d0007ac80220806c8300c9d8802a0371940014080018521d12c80280825a9b000174808a080051507c668800602fc1c002a030228001208193fd0007148096080020900c9a88042068e8c006008000c716c86c8176081ad49001a9880241c47b0002808005ad87e6a0802c210248001e1ed0940006021ac00058028a10000c0801ae3011d7880120804fb700374481d029fca4001c091ac9500003c801402c6b4007c080244100addc83bc,
  0x48840006608008ad067d7c802c0803c35000964800a0a9c98007e0800175029cac800201fdc80016436b84002408039410578648020082154b000484801c0892b3d00003c802002053c00660800f4d512c308022087ac6300018c80500800293168824808803ae9c00ba08001a323bd888282081d3dd0005c4833c0805245000a8c82580816fc7000f3c80540808321000fe48078081c7fb00066c801e0fc3480036080064700be5c803c9dac7c00024c70c000220289bc00082367ec00060803c710005e0803c08005930d4728803c051f5000a22268d4001e080025903c050804808c8e09000020801e5362dc00c00800b5d00147480880801f9d00936c80200cb134002807e7ec001208006bb0104a0807a21211400a808005c9002bfc808208060ad0077888096080348b0005dc805a03955802d80218c80174c675a0008e082f5bb00005480ba08109e7000d508002,
  0x6939000e00cd03000540802e0305240881c0725cb8020008002bd01a4388042080931f008e5480461c08a80024080064d012e10803605667c006608000170b94d88036080337f01fb2480ce080021d080025f00ea110030099df00024086980b000038826a7755ac0010045cb400b64c22780018080112d001bc880ee02b4ac0060080014b07ebf48020080094d0025e48004081dee50001d480260806f4d000a88800c0800fa122e9b0803608df8c001ed458e8001e06ecec00400801aa7006594801e4e03f00012085e56d00003c801202cec80050081c6bb0000e880240800ab5011a40803a1cb33c009c0800af3655bcc819a0f7a60074e0800e090d0a7c80020350c0000c0dc228002408001cf022520802e01e63c00722efb600032817fb4003608000f108003f500fdf100060800dcd002734801809df84001208de601000050803a0802c2f063a2c801e,
  0x3c6c080030080023b07e6f8800a504bdc001e08193df0008e88002080082902bd2480282dc78c00140808b5d0069ac802e25ec9000024536ac004e1660100066164cd400120801609004e8080060830e230002fc809008000fb08003590796650070080049d20448c8030084248b00006c80780804eaf00078c802c02674c001c080013902583c8048097f74016a18a25000244717d8029203a80c01ce063ee8005c0800337134c908046080615b00072c8014036e8c002a08087dd0021c8801e2dbfec003008bb11500007c800649f9c0006a05937c0116080ba070020c081c297aec4007808070270003c480120907f0b0000288082c6c99c0020355c04001c080016706570c803c073f8c001408000c1020a1c80120320a8001608000e5059e5c802c082bf1500098c801c08008f500312c812c7a9d0c00120802b4b0c0d508044022708004c,
  0x800f6b0c35a0808418c588000208001c900a9e4800a0dd280006e06e854009a022c50009c06cd08000e0805cc3000524801e0800959001ba0805402ef48002a080826100025c8036061a180048d9b3b800181260e8001e08001af032c8c802208117ad0004c88084037f50005c0800cb9001438866a087c7470000e4804e1a8ea80024080002f08001cd06d8c10020080029501f18080120843c4b00046c80280800d2b008fdc806e080fd6d0013f081080803c1f02f86081fe080048102365c80060801aff034b08806a080689900204c80180340d400480467940018080055d02bddc801a0817d0d0000a0800c080163d14030880061909cc00820813d8100097880248d9750003c0800029080007f841ff9002c0800dc7001a20804017a7e00038847fd00052756084019a8be95803f00816a51000548813c18d8c002100801fa511ffa0807808000172f0cd080560a74dc0036,
  0x80f07100061880148e36400028080001d080006d354b71002a190be4000240d0780024080244302bf7080128837ec0088b391e400861de1500010086a1b300003080e6ccf82c00040809f530037a4800e080068503cb00831c342f480084081f5e90012c080b408de2800b6028ad400060801f85000920809614a05c000a0800125140220800c0804be90065b8805008007cd157d18849e054a1c0024089435700003480160802e330460c8808002d628002202b83c0024081bc730012248098046a8c001c08079b1000534800c080187f1c131c80480814afb000eac80240a3a7c0056080089f002db88010080b13100115880980800397004be880100cac08002050c198045a12f89400061d1708003c080010d080018d01b6c10008080c2cf001af080425b88d400300800ad9004f948042082f7b30003c880c40800427190d40809c08000df080036d07cb79046813de38000c,
  0x803637000e18800406fba0000208245bf0009ec800c0801639001cc4802a08001c90123d08022080118d01017c8090028434003008032b7036f2480b4080238300ede481ca46b53000ba031e1c0450081d42b0017b48028080514700a4ac800e080032b011e1080240800a93002d388036082955b00011c80c4080bee500015c80244ab2b4000603246000540568c8001801ce18001e1cf404001402a64c00360813163002ee8800c0801471033ee0801c08340e1000048801e098972100000c80506bb5c4001c97e12c00c802894c00b80800355080059f007b9d0012042e700020234130005e080050900699c8126081053d0005b8817c04f4b0002a0388cc00d6081961f0002108212081d84b000214804810a6bc0016080f2ef0050d08012080135d05b284805408009e30725f4806201dc0000600800cfb0052c0807072c3600086b1dbec026208028510016508114,
  0x80947b00118880c6080002f0550bc800605f070000e01ab24003008003772063a480164bcee8000c08021730006f08006080055140fac4801e08009f700ac08801408001a500bea0824c09c168d000008800a08682c0066200000dd0f818828454dbe005802fd420001e08011690041f4807e080e7c5002178800e08005db467dac802e1cf0500006c24774001808009ad015744800e05d238001c0803ae10018608008c46510000c080800b002828800408000bf10305080326b19c4012a08542800021f6a24001808003a1080044900cb750004029b2c006e08010b101102080888e30b000060d748400f00800af1030a14800e8cd5a801ba0814cd1000fb482340a28a0700000c817008ecc5d000044810243c67800ee0819f7f0009e48032080aef50014188036046e44022c113c4c000c080020b0c5e2c801201a7d8001a3d2c34004601cd580050,
  0x8241e100014081a80779d001f402748803fa0ac173900000c801e0d70b8002029a0c8003008004e102da8880584cfe7800540801fb5039ea080180808a5f00021080140b05303000008800a08002ab74bb2480666c3888005cd002b0003a704d2401ce0806c55003ba080080800a6f0064f0801c17ff58000e080007108000c51490bd000609f250001012ef10000e080ba53000284803608012df001328800c02735000100800dd31eda708020080dfc7000ad0801608002dd01119c803208000e50137c080280800853002730801a0800d2b2b9b5c81d80802543003aec818818c4c40564085e4c01da080025900bc808004a2e9b8001208008bf53e92c801408002c507a4f4800c08177a70004b4801c08012cd03cce48068081052300470c804e1795f00042d5dc4c000408087bb002ba48030188bd4000c3ebbfc0042103578000615306c0018024d5c0042,
  0x53941c010e0645680010080045d44e5a880360800139028a048018091c7400426fdf0801b208016250013848004080026b05be9c8042080438b0046688086075d8402e20402b802800809f73002238803260046400d60800ae701a9888008081dd230001d881b0080006514c63880e217bfec005c080014b08001af09ae95001608004d50c48c08018055c50001808000f10f6ba0801a0413ec0024080163d15cc9480224d412000242afe8800060805fbd0022ec80360837199000660805008bc19b00004080a60936adb00003c80a208048cd03135081ce0815a9100033c806c080146f0012b48074ccd8ac003604563800100800d810903d8800201af2c00940800191080019901689d00140b58f400900805fd5004d74817408001b700c91c807c26745c002a1b1b60009808a7401000070806007e470002e089802f00006c800e0827cf5000d7880bad753f4000a3daf700038,
  0x839d8007e87893c000c08001670a8d7c801208043ed014270809c0211e8001009c5b800800a49d5d0000088004080006108000e9133e31001e0d62e400380c9854004c055a4c006e021e50000a0800f5342464480061baad001040aee98001e080139106a9b4805404448c00180276f400a2081a33b0005f0811269822c00560800151080028301dce10046080004f05c2ec80a438864c00542390cc0024546314017a1b7b8801ea080214f0064ec828a22d9c0025008003f1019c2080ba080119b011634806e0bbf30000c03c0f8000625d76400466b27a000ae07af64001a1c09700004080089b0e4018803001e34800080800281313e588178050e9800240803b2305dde0800802ef30004201b31c00220fcf7800b00abb55f00000880185cf638002e21e91c00140adaec0078,
  0x8007790568c080340800ac102f928805016cfe8016e0800c73018a4c800c08253f30001e480460399a800440800e3500b4508004080010f080018503f1f9003c063b100026089af4f00001c8034080142f004fa4806c053964002a080378d04a7308012adf24400300800f67001af4809808232a500013480460921900140097ed810000108166080582b004074810e8a65880158089a88001e0808f1d00f98c83784cffdc005208001e70a2c1880141abd80009608013eb009cc4804615a308004a4f89440004b74df400060f4c20000c080619d0064c88012268bb4000e084161b000038803c0849b6d0004308024080f4df0007b88022081ed2100008482043cda7c018c08080d700023480066377e8005c3f5360003008000590a8980803a06dc740390080150b00693c830008003cb0047dc800e02bf1000306bebd0000a080006108424c8026160e500054,
  0x80823f014a9080206cb6f0001219cd5c000606c76000721580cc01244d736c00440807f3d0063dc802e04839000720807381000324818c03018c001808131cb0002ac803e080109d068a38800c087650d000170803408076db017268801a05927c0030086de5900004480ac08001cf014d0c80120801d41001038805001d618002e15870c006001b06c009e0597a0005a08001c9007cac801e0802113001f10800c080585b0003988012080243d0026bc803c522974002a08000e9080016104ee09005a0bcfd4010c227064002a0800e715ca19880b608018ad00bc3c80120803df301ce08801c0802a2f00ed00808c5c2238004808001af08001f3084aa9000a50c094004a036170004028d370012c0800b2d30a5d881e201d3e4003c08003cb0aabf480540252940042080409101171080360e0014001e080fd0d00069881200800593061988819263ce6c0012,
  0x19eb000220962f4004e0801073032a9080f6080017537e924804208337df000180800664d82c002a560ca00098080059505dfb0801832e6c00084080ac7f000fc8803c08000fb080015b3299c1005a084ec470003ac80de0808c390001d0805a0ed3f4000a099738009203a0cc011831ec6c0048080006d08003e505b465013803b97c04401c3b9400dc1bb73c000e09560dd000020803a08000b304adb4803e080cdfd000130801208005b3aa00a4801e1950d000121c9ea400460801387008160806e3f695c027008077e100196c802e086fbbd00007880b4080285b063420800e08019fd0252048004080e1970004bc801e0804f2500a680803e2a952c00a00801e0709ca2c804e9a6428001a0801df5007a8c804008005fb03b8ec81aa08029030217208384085a2270000a8802c0802ccb0045408096093334002e080004f0311b88008080079f0037e8801008243890000d8802a080035501cc148012,
  0x47050002401f348007205af74003c0841c4700004480940804643004254824e082357b000578803c08003010fa870800c0237b800160659ac0006706d40000808015171d90908072a8f8b4001e09db100012080042705756c804e080109306b090801e29c0e4016009fb64009808452c004c03d23c00180809faf00633c804e4f7f4000322aba3400ea08132ad0005088168080c3cb00063880ba1b50e400b808036e30039b4800864574c00c63619d800fc0808e0100ff40801656c544003c07e4bc001e1b4b60001e5e044c032001b584003a08003130800409008cd100020727fc001c01fe54001248a710007a033854002808099d70038ac802a0800a1f01e948806806356800a0080022d0b25d880364e4cd403a2055f3800bc2920c000520b6c6400200802cdb0135dc8006,
  0x8008276b799080a208001f713bec4803c0933bfd00003c800808067130012c48124385b6c0072080009708000c102ce6900146029f000c608004090586dc813804096403780805deb00f824800c59d7b400100805c2900e57480181e9b34005a0804855000828800e4f7954000c213d4c003a0800043080021d2df4810024082c419000a38804e01e9cc01b808000671e2e3c81b602e04000040800a670f72188024080e3c9003b10801e1c6d940078080028704284c8048080ca7300593481e808050470335cc8012080079d499dc081060821941000384802c0800eb7080f74804c12bfc4001832720400560869029000028801c0f27f000020807771000bcc800c04e22c006a080362300894080063bf1e40018080097700d5b4801e08001e700fb5880380800119018058807c0896a001269913ec00ba0800a93001560806608000e94b012c813e5645e8001e03c68403360800f292959508020,
  0x8021490a55ac80e63183680052080013dc146ac800208009a9422d80802e0801af30065c48020327c4c0058ade2fc00540800c0b2261ac8002080303b034ca880a008002cf0102d881b2055bec018a204390003e08a55cb00007c80ba0805cbd001360800a0801da500fc6c80683de434001c08001e702c034800608008ad2b16b8800c080f1fd0001e0809e0ba96a3000004800c081af530001cc80308586140048239e34001e0804807000460805a0804dc9000e74801205f6780048019f28012a08045f70005f4824802375c00f604e5d8006a080006108000ef13c7f5010e080035b07c1b8801a024bbc003c37ac4400180c1d8a5000004808808d5f1300003c8020080da230010648070080b07b00aaac8024042cfc0030ce889c003898ade4004e6f93280154080a24300c39081f42caed801383251f80054999f50002808003f5329f40802a0801ddb14d4bc804e,
  0x829cf30005f0801e03109c000a01cb60009e0ba818b000004804899a26400460803acd05af78800c29c8b0002408470050003d880d4068740001e08001250484cc8018080003d070fccc024080013d08a4e48040080550d0016a4804a0a1a3800408fc95800300801ec7000bb8815c022c2002be080075744b70481920803f3b014ac0803808018fd04b2b0804201efac004617fdc0000e08030c7005dec802408006ad015e2c8024081a0a7000e9c81e008c70a9000014803408ed5e300006c80145b8d8400a834554400dc0809a0f001f2c80984c812400de914350007808006b90102e08028080007f2dd170801e08cfc7100006c809608028d50b3ef8809c25a6700054053f2800e00bec78018a42a59c00320a3f90001e9ff7dc008e11f68800ba9b0c94037e080abfb0004f8806213f954004804d8f400060804ad5014488803a,
  0x8000bf35d8108018080080f0878408038080175d076430809082a4500024686528008403b4a0002408000fb080015107d8a900280804e050203888032080668b00868480de0803e2302456880646163e000180c423001e8080006108000c506062100660230cc001c08001191323fc809e080013918b32082a60331f4011a098da001f6025efc003e08056d500185880220800067032b1480200e791400763f4b1800600211c8001865746800c00227b8008001d31800282842c800240824fcb0000c0800e08f36c000c082d48b00035c80040d8d8c003018ae24004408000c7046d5c800401df6400920803d33005d708066085495500018480be08001af008d4880480447a800ba021264018e085c180066043f94000a3044b804bc0f75f001a004b59000060801ac90835e4800608001cd080021d097ec9006408001fd012b108050,
  0x801567002fe8824e080166d2cf0cc8210080015b08696c8058080057701854c801eaa3160001808006a30178b080060800e8f001b6c8008524e1c00ae081c3c9000478806c08018d10f4060802808021b313ddf0800c20f26800a208066c5001bb4804a080094322cca080a20800a1f50d46c80f092309c04b4081bc850006b4805a49ae20008a88149c001e146af0004e0804d29002544800e4be338002e697ddc003e0800bcb008d808024082c4fd000068801e03b7340006080856d0049d0801842f1c000426ea944004c080038b531204808a0819397001e3081f80518a000620802485012e6c81deccc0600488083419f0007708004066df8000808006ad101ff8800c08070c30062608016080e419002c7c80440c6b5ad000004802e0805cc90044108020080009508000e9076571003492cd4800084fc798007203f74c001ecfe7b80030080cf4d0041f8804602757c004e,
  0x17a9200046bbd82c00420ad4f000140800eb100635881d20800eb94703ac8356080048b430388809a0801d750ce58c80ec083a7db00016c80c004a77c008e0800db716d610803203aacc00a6080096b0fc900801408009d9027938802408016af00233080f45574d8003c080085100333080d40a2d78003402ef200008090b1d300005080e8080003d14fac0803c081b9c50001c8803261c654003a08018f5042090806208126530000c4805e0803ff104bb108198c5bd4000985261500114080c775001558834e0803cd100dcfc812a08053ff0010088056080011b01afe4802205fe6800a80802fd1004a8880540801b7f0090f080aa29b564001c0e028c0078551cf400201471040054cc29fc0010159ef4001a08017b31a006880160804e4f000e64800cb7cef4003808006bb0067fc808a081cd83001ab0800a78f684003208125050012388048080326f0005c88040,
  0x807187016bd882e4090db63000040806a0803bd70531fc8074080e61d00049c801608006a10062b880060806187002b8c800c080841100189c80660805d5b00e478804e0273e4003c02eaf400261461e8002a080089b3ca1cc802a092e76d0000208006080233500081480180803f41004f84800c1f5ba4004c81a3bc004407b134004208014450283a8806a0802b3308300481ee080064101c2e880a8aa279800be02046c02ba0801da7197a58833c08004b1092c0080c408000a385366880060802ba50353f4804e08197330021f0802427bce80008080015101f1d88058080011b0c95b8804e0811cf9000c0c8036101ac0005603295400180800af104f5bc8012073dc0007803f6b000168bdfdc001237b1800018b63fd000120801bc502ed7c80800805aa9017da480665d47200060080009d44bd20817e080003b100af4817c10c2640040073cec001208018490c86288014,
  0x231ac4002e080004f0539e8804a08001b710743480a2459d90000a0804d510008ac804e08382ab000120808c08454e1000068808e0810fd900056480fc080d6a5000bc4826c14e274000609c4b03000010800c0800c5f00a528803c080006d080083f022881001e11371c000416044c0086a3f730005a167f14010607f35001348f0338026e0808c5d006a2c80aa0817ed9000118800408d33000f0080161900ea908014aca138001008001fd0800293036c1900020a77dc002e08110bd0017b88032c8d01c002208003b90040e080300800139388ec08036759da400c6040a28002a080cc410005f4816e9941e8007205ee9c006e1cd938000661b76400768df4e0001a0806ffd002f9c81122566c8000e01e4b40030c25dbc000a08006cd04e5e880140801697006e50805408058a30059a880900830fdf000058825c0845c43000090820609cacc01de,
  0x8008a562dc48802c08004252ada90802e08013eb0646a4800e08020ef00be48801c02be600006390834006008032c90009fc8042080b687008070803c08003c70106f88086080127100164c830a09daa07000018802408013670012f0806e6836e401261a787801dedc24a4003c0810dc500486c8026080480b00bf48802206ddf400240800b1bc50fac8090060abc003e0acf60002407b54800ac08032f300ccc0800c4c98a801800810dd1001128802c08028d50076d080f601e584000a6c9a50002a06453c00f20807a15000968835a081616900015480a8081207700011c807809e294019c1130dc00021daea8001c08005d101e2d080320800025080033b1c406d001208012c100671880dc08199ff000150800607f3d4004e32e1e80014080295d0662208226080b6590017c480120800bcb520e90802aa219a4002a0801af301a8988038080009504a2b88070080cc1d0001f8801a,
  0x1013e001025d4d8c00cc21a7a4007c08014b7001d9480a2571bd801b202587400be0800c9110a02880da08326c006002fa2c00220800c5f047370801203249c003c3294fc00960800a57088d88800c057690004e73bfcc004e08052a50005b8800c080103900d5c0800c7a6058008ad4f10c0072a8a3b000a82572200038074690002e08010b100306c808a0802e0100d68080621c799c00ea08023090016188010080085139a788802a0811c3b00057c806c0810e7f00021c8134148d8c01a809631b900000c80028c25e00028081b0110000908056146c84007804b85c010e0803c4300048883000c4b28000c08001012713c08046081188d003da4802c0801d8904712c80120a353490000088034080252700237080c62ef674004e08a3b19000078800e0800c5b0ae044810002259c001e08091270002d0809005f8500024,
  0x8e2c2d0000148082741e4000080801945122cb08064090ee7d000018804a199e14001c031704004a08918d30000388010aca2380012080640900057c800617f6b80012083210700017480ba080f0d3000ba0808c8cce78007075145800f20802405006c7c803408004cf56f94c86320801169000d4880f00802a1d0766d880162a729c004421767c000c080060d006404801cd3854c004e08011a10013f8801e089e5010000848024db894c002408001eb0e4264802001dee40042045238019c08004fdbe34d0806c0804a45000af880200845c470000c8800c08015410014808006080385f00179c8004084b4c003e08047cb0100f0800a0800371051ccc8008080d655000f74803c6fc934002ad7a200003a032c04001e080071300a3b08014080c92f007e28801c100006b0af5f080025e5ee4016e081d3510004d0807c0800ed100229880b6d6d1c40198028ed4010e,
  0xc4d890008808005bf01464080f80803afd000bf080060818ebd000194801c0801459004014803c075d5c029c10fd2401f20805d47002188802a0307dc008408115b10005e4801c3f555c004e08010bb009198800e33e28400e415322c007008151c3000da481ca0808cc5008a7080300819b79000110807e0800b7b12b4448040080144d0024e4802a080006511cc40800e04a71c0028084219d00006c80420b33d000660813fc00420800d21001f8080f036c660003208104b3001b8c800403dbfc00120800cf70087f0800c08588c5000048800208018eb10a6d480780b11dc004c08006fb87e1b480de08003d1010410802a9e0ae404a4080006b055e84803808000431217b480540800db701379c801e08018b90025408078106a90000a0802abb0013bc802004c3ac002e080059507bde0802c0a76a8001211bba4010211fda00246080266903130c8016115f680092,
  0x80cd15005ff0801e03b4340028080194500470480180819f850002c480aa0b7a40000a080074f6af9d480188bdc7c00420505f8006008000f12be64880ae680c94011c033d840330021e2c02103a4914001683a8b8000e0eae54004c080051b0084548012061f20009817e690002208148550022d480180809de7001fd4803c08dd3f5000024801e0800b5d0030d8803e0807d39003044802e08008591961d0802602666c000c0800d8100233c807608001672591a080a202fc4c00e401e89400020275b00036442c3402980805455000edc800c658d940036080875b004ef0802c5179d80028080b9e70008b8805c89ae9000e4085ca0500003880889a26180090081772b001848838a0804723008814802c081579700064c8072084d329000038807e1524dc000672c34000040800599814668800e17042c0016080040f028ad08050,
  0x808bd9004428802003338800642754c0002c08001c14f2d28801e0800c83022ef4801008001374fef0c80c6080003d03ba00801430494800241107d0009a0ff1bc002aa19a78001208009a3035c7c805008017ff02216c80400800ceb002a54801a54dab0001608005b303e79c8044080033d09749c80f02dd934002408000df09fa3c80ae08dbf35000068800c1a9b40003008044bf013ee081180800a1f2c0850801e08000c508001b701937500660808fd50041288036080993d00135c80380ef164002891e114006202be8801380803a51060a18840e1cb58c01aa0800209975ef8803a43067400780800e8718fe4c80ec0801c2d000b7480700800c5b0186b48026476ab0004c18f97800080801a69137fa8804c08000e3080062f0284d100960818b27000eac800e0a7f48014aa046cc004c01a8d4000c080040f017e44803008023f908b1c48054080384b0016148024080ab9d0006e48002,
  0x6b83740020cabf1401c008307ab000264806e15a4a80120080085d0c7ee880ee08257710001bc8032098ed80052080006d26b1dc80d2080189d0b4f0080183d9fb0000627e91c000e0802ddf00ec98801c11e410003025035001340800133080017b03f069006a0809b7700041482906f2ee40094080c641000234805c01c8f40036080385301073880121d75d400940edc9c01a40fd5fc00d20812d87003b108134085efe1000038802808df78002a4bb3c4006808062210092fc8072168e3000f6c082f40006137ab8001608195a30000fc810e080003b2fe29080c0029c10003608015bb0010d4801e08646730000a881bc0801e89002910801e08005e7055344802052c68400181dcc6c00360805713000c3880c64c2304008e08020ff10d25084403c68b000b808005d1012d20800e08271210000f4802ea378c80086080050b0165f4800a,
  0x80b3e3006d9c801208110e300069880101b3e5800723f0b7c00de080079d0117d8802c1543d0014413b6980004080008307ffe0815e0afb340030119b94000c9334f40012080050903f81880284bacf800683f37d8024a080015d0c885c807a096f037000020800c0a6d67700000880120826f0b000e548100080116f0cfb4c806044c73c000e07ac68000a08029e900087c80660c00a8000e3fa2ec0088080001f07704c806e4560a000d208001610175348400080071307043482343b8d7c00025cc2900016080154900c384805a01f5f0004e082650d000384808401e9b4001a0800493015f28800c17f5c0000c049e280028114498005c080976f006ca0801e0800bc30db28c805a07b1f0007e029be401080800b035c3abc81120801c27003a8080d4080102104bfc8804001d7d8000e0819fd300040c8096d6453000d6,
  0x94e0c004e834360006c1d36e8002001b298000646a174001e270dc0000a083a7470000e4806608000e50196e08036033bf4000e08013bb00473880840801c0900131080220800aa911e0d4802408222df00012c801e0801f390025f880306b4ac800a2081f3fd0002948008085854700016c8070080009d0fc594802c08e8129000034806a0800ceb01c728801e080008b383cf480020e1d88001e080033d004bec81920800e9b008bb8813c5802f002c6cfad3c001c08024050cf894806e08761000d83be720018c0800ec30016a881020855b550001648178080048b00c2948006080006d020d78802a2621c400380868b2100005c80220802911005340808a03c03c002a08004a3007db880140e129000242e67f80040080f9e90002e88008039f08003c080055101bb20801c08035d50007988144080013d08d1e08438080023b06741080125322e4004e08001df0968d08002,
  0x89b74400280805723002fac8006251ef80018080006b08000830286f900746cc8c0002a08008a50089a4802e08001c908003e500f5d100d84e50a000900802b2701074080ccbbcbd8007e08006a100392480aa080e68d0059f8801608003fb0057e48014080665b004664805202e02000140800829123d28808a08006492bfcb481d88e12bc01b6080037100bb0882300800167017098805818c04800680a37080078036ea8002ad20f440036080ad3f00258882c80802a2f00b4788026676bac002a080384b015dd880040c5dc000300805a67005ee0801208000a347d8948020a8e78c00522dd0680008419a08005a0804be5000a6c80124dcdd0003c2ad3e80016080565d00207c80600f2514002c08026b30c6824808e079e48008005e41801de08020770440ac82300dd41401d80ade140038204e6c00607b3ab4021a55f3080156,
  0x80b87500361c803a0801b2f007008805408032ad025f20803009a680009e08f854005812e25c0096080250700ea48806608005ad254694806887794c0172081589f000288801202b4dc004e0800b1503d5188314080097720fe008496082835d0005ac8020087bd010000bc801208b070003a28b4140036080260504f4d0801808001370386a0800e08004b10548548012dd1b200070080146f0372c08066080179500935480680279dc01720803d2100abc0803e08018b30d7a64800a08001cd0b199080980800e7d02b000805208cc3400380800397012304801cdbaa7c002a269ee0005a09711c004a08002b304ab88804c871680004a080164f008234807e08000654bec908028080002f0b05e0844008c660017e0800175351f24813a235c10001c1a7438003c08008bdd65c0080264a018c00040bf4e400300802d40002082c1590000e881080515f80042,
  0x702ed800240803901015d70803001cfd0006a0679d40212080125300803881e6080ec7b00084480045e1a6c001a080134300d270800a282d5c005406a53c001e0d80d8005a445c5c002c080103d00353c803c029f24006408028bb006f9c860212b0d8001208006b9bcfbf48022a960800032325444002e08016bd0041408002080202700b7d4800a08aa7b900007880020737b40070270234001a0815c7d0003708066ab4b1c0012068ce00082080f2330056f4805a080062b05aac8825a169864000a02586000a208003d1321f6c80120804e35000b28801a0bc15f50000048004083b7af0001448012080059f006f18800e020fa4006c080085f0106b483660679d8035e0964557000024803c0400a4000e08000b53b54688034080080f7171e08008038c30000402aee800380800cc70033288024134d700042080043f27aaec8048,
  0x2286c00328b8c1000580801d5d13ab80816413ee68006c080b5d500016080240800bcb02e9b880064bfacc0018080002f0b643480044e033c0074080c7bd00505c801e0637d000280801a23001560801e0214a400ba319cb0016e039684009665bb4800480803341020f2886020800c912aaf1c802a113840000608008f92029c48016080931100589880263307b4000408005fb0138b480a8080011b00da34802a08000fb00e8508056064f7c000c080008308000ad0e74b500180804b5900ccbc80b80297e400ec09febc01020801f8500737080168522f40006033f18004408df10003c08012af007858808e080013906bb5c804a081895500236880f60801ce1002684816080a7d403483860c400bc080028700c814800c01dc3c004e08002330800481008981007ca7917800b408000c50663608014083aed10005688058026418002607fb5c0012,
  0x8024c5044d00809201f0dc0018263d8c002e0802c0f00303080620802a8307c3b4801605f3a0000808009250039b0801e064f2400a8080aa3b0002bc806408008f90152ac804a08003c7080043f014219000a101e5c0042080012538d15080800886717000070803408f3b8000e0883b4003c1419c4003c080186700340c80224063c800140801d750fe39080ccba92c8003a0800d0f14184c800e48b1e8018a0818c9b00024c85e80800053080017b09c5f500a808720400360848c2f0001c8800c2347b0002602debc00de4d7c88006c2605f0000c466828004e080090700ecbc802e0800577005e20802a53e404002c0976ac003a080001f08001d31e30010026080c46f0002e4800a41a1e0000e0c1d7400120800a81001be08066044e64007208006a30023b08078080e4cd0029c0809a08008db00f09c809c08035b70004bc8036080732b005ef8841c08019cf016550820e,
  0x80062f0684b4806e080094f005740801c08000250897d8800c080ce7b001290802408a11fb00004880a408077ad00056080460800f17022b9c814c057064000a162e28004a080521b0026b4803c0aefa4006aa7e668000e081960f000674804c0800e4b00a5e480da023b60057605538400d608018770195488018038988001e080a4ff0051b4801e7deb60002408f784300001880325c7f04000a080002baec1e0801a080033d01606c800c0800371d774b480420826d110000d080d608033d300a5fc805c07df0c00062b93a000400235200006087d55b0000b4800808000ef01b41c809608004095a8af880665d5b9c003a080091d002e088050080024b9242d8805e0809bcb00e2ec803e08000c501eac080b8087600900009081f8080010f2525a0849204aff400b60800d8700df90800652961c001c2495c4005c3e09cc005808a2d8d00002480320971c00084881828001c,
  0x80229f124f4480022af100002a33050c00248e95040072b72f80002e40482c019208000ef10980080d4240178003068ca38003c08266f3000880801e0804e190003948030081ab9f000f6480a00bfff400720800d8b05bec0801408099170001e880880f30480002a95db4000a08d3c09000030801a5826ec001e080f521000b0080166978b40012080006508001610bedd100140f422800181ee19800300800493006fb8804813c1d80030080103d00e2188082080010d08001a301efb500fc08009f728424480da08002815170e881a42d7990012c02a5f802ce080154028420cd740084082784d000164800605410000160800757002c64801e64a3b800420804a0f0306fc8006370e78001eb429c4001e03c3300018176fa0002a08002651f59b4802608057b5029bc0801025c3e0004208035dd008a848026099decd000010809a,
  0x977f2b000014802a0801709001e80802e03c594000c0431340026080033d0938c080420888e2b0000ec8022315f18004a11a7cc002a026650045c0480080192080b6e1001ba4804e6722a800cc08002b317450080360b701c0046080008b8c83c881d60807a7d00034c802e080028d03cc00802c1669180004080014b031c20807e025d4c000e0851a80010080496d00085880242e51e00008021ad000a208221b100016c80540394e4008e080804b00025880181932a8003608000e908001250273cd00020800eb7013bc8809410a340014a0800c7303f39c821608011a701f380803c04d9e8000853c528002202021400a80c108c00d2d305c005580b5770004a03407c000a0809301002358801a080098500238c802a082278f0010a0806c3e5cd8000402ca00002c0a2df33000008801e03c65c00240804b650012948010,
  0xc2570004608018131a6e8c80b00801b6b00535c819e091f8c9000038802e08000b307c25480480cef4c001a0807c930001d8800a0801c190012b480560800f530b5a988010086699d000078805008007db086df8851404092000120800727c16bfc807ea728000032080033db324e4800403e9c4010e343698008c1926a0005e3c644400c86df5440052620b50002c3c5e18000a034b9c009c021e04001208b976500001880ba08005c9015a5c802c0800061080006d06e77d419c08045770004bc801a0207b000360800ab504f514805a081256500061082580903ac3000020826808010f115e910828a23fd5c000a080640101d1788012080b3cb002a0c80ea08035710015f0802a080e0f3000114804a0803dab001af880180b0188000a0800eef004fa4803c0800871002694811408044090004a4806608155e3002d78800c49a40000480dc1100032081d8430005248072828658002a,
  0x858bd90000a08012090f2fb0000448022080071315d8788030080016f02e7e880020800e2100c8fc802a080059901e88080240800c950070a8803a08001df5e27a4800e08061c9008b48804e0801c3d00222480ea0804a87000608808208a24a3000024807e08015251065a880303fcb28004a080a129003d3480e402434c001e07ea4001980807b19002fb0800a080100f001f448038080cbd1000a54802e080236300627080180804a6b000300801808039af04e3f0805a08009c706d134803e0800a93c5e9a08136080001f08004cf1b5cc50648080614b0007d4801402c5ac001603813000144d85280054046d80002e089b5c0002081e03b000560800a0800b2d00f684801e0815c95000150800608005fba487dc801808152d7000e04801a01d260002e306aa40042630d80004a028de400c41d6154004405e52c000a081897d0013c88068045b9800521ff34400ec0800287007364801c080a86d003774801a,
  0x80028120048c801608000971f4280801408042970066f8803c40af60003cac3e38000a080061f009894803008267d10000848050100003532836c801eab10b80024099b7450000108012082eb6b0008bc80520800ed5060ac8803616761c001e16abe00054082141f0000a8807408121cd000c5081f61da63c000c0800bcba86bf480263ef080001c08009a90d0de880e00800d1f019ec886b408130cf0001a0800a08f004007476364c004032b62c002a080006d10f95080aa73625c00465091f00014043c88007008c9bef0000188012080058f295a04804a34cbb00010b53bf000a284a82400080808ac70001f48034080008b0286bc800c080254b0078fc81802b4064001808029030010148014080067f022bec80820813915000420802608017b90028b4800c0425240016080092334ad908030080269f007a708008099520008408033ad0017c880d0080059300b388808c,
  0xda7364001608000c10819c0800e68a43c003c0205c4005a027a58003c01d500010210164400a208016391fcc58803c96ddc0004c200001120a82880480852c7b0002888048081762d000dc880620803db501950480a840b9c4079c0810d0f004a64800e08004e1032f60802808000df01a55080120800e950106448062151388001008005090047e88012080aa8100bf348012080074f316c8080140800b6f01bc8880342f9370000c066fd8005a080033d053394804a5c99300084092e28000a0f288c000c175f8c002a0803c4300577880060831e400087b1424001008006a300372c80600800d4f4efa5c800253e0d80016022df400620b6a2800dc0fa3e0006e08001f31fe64481cc0802443004b5480de080074b00561081340803d21006538831608005e7019b0c8372080025f0368b88032080062b00bf8c80060807f3d00093880283a13580026,
  0xa99c0500000c8008080696b00d88c800a08005cf011e80803c0805c87001218801e1815e400980800209028e3480041000059190554802a0800047080010d191f4100120803cdd018e4c806e0852a1d00004080460825e530001148066036ee8002039219800be03b964077603284000063c61ac00240800bb7012484801e0b369000060800eed1320f48028080155f009e3480180800557200c64812c0809f770003cc8030080060d002cac80800247fc005a081c60f0001b880400802f830463c880540800c890214b080380212e0002802c4f00018080004708003350433210006035d0c006008049df007bfc80022686100030893a50004606aeb40062080047fd295e0849604e41401a403a47c0468c752f4002641db300016080026586a3e480020980a5d000020801654864c000845cf3400700802831016a64801454292c000a080217d034b1880060801e0100adac8008,
  0x827ccb000784801808116590002ec800a08005ad002bc8800c08000b5284880800e6d9c9c006a09b37000360801b9d020a24809008007bb001f14811008008410244648072080006716dc0081de08000c10340a4816e0673f801f8022c3800240800095080018503cbd1029a080025f03144c800e08001df0b7da0804c076ba800d801d808002c0804b490007c0803c1347980030080085d009638801e08021f10017a4804e550eb000de080431f00189480060800071063608800c02b570001298690c0006876e80002e080006ba4bf8c80962de8f8002008015d71d01e8800a26952c0020080006102bcfc800408559390000e481040822af30003148736624e580006080023b2dd23c800836de8c00ae264d10001208013570261ec803c1c8824003a713460004a080ca0700164c815c0803d9d02cbdc803c0800ed1040f4c801c082d33100018c8018080e07100063c80069898080042,
  0x15fe3401ac0801475000c94801208029e9000e18801e628954007c0804d33026a3c801a22e2c0001808000ad08005b302f9f10012080205101d81c8018059cec004e01f42000c4dc86a8000c886f80008608274d5000574806005341c00b80a8a4400b0428114005208006b90e97c081b808003050b9810812a08002ef23ebb4818604dfd00044029ff8001e1ee0cc000c03be34001223aa30004608002ab2f37cc8072081844900060080620800199080024106483500b212484800562989c400640808413000c54805408007510e0334826c080103934d9e481900800083029724803e0344180028ceac4800140d57f0004e080373f00124c8064080086900e88c806e062b30002a0800ae50036c480ee0800425003ba080860270bc00fa080042d0bfa60812e0cde34007e08004c700449881e408007f710fd40802c21d02800040803ea100a1a08002,
  0xb356440050080026956db7480403a2aec005c4b0bcc004807ab6400060bc2d0006a08000f1012ce480560800277074b30833c041ea800360807af500043c800c08064ab00119c800408000e30213b4803650c460002008ce06b000020802e0800b6f0b3ed48018080035f2c1cb4805a0802f4d05b260817c2180f8004c08003590197d0805c083932f000268808213236c000c436e24004a2a96e800281000049305a78805007d31800103662e8004a01ebb4036c0802d4d000efc80040bb8540054291bdc00de0800c3100234080d208303c500015c800e19bf8001121df01c011408075250017dc81bc3ed084000c05f4cc00387c964c00fa082ca67000b40802c6db9e800060cabac000c14eebc0034083a51f000594801433bc3c0012c77c30000a08057890002ac804208041bf00772881920816a1b00021c8318,
  0x48d580016080085f020814805a043a58002a0d3f14001208004fd0b856080501016c0007608b69f5000084801e082d4e10000a88002080002f0c236c80402882ac008c0800e9b0023bc81d208002e72becd8800c085b8c50000c08048080067f004050800e23caac000608079b7006218800682517c000408189d700107480260808a7700119880ee7feb1c0012469c98005c080022d013ab082140251280114c373e001ce0800c6d00b8ec818608a12e50000788018080010d0140e880740cbf200034080f21b00130880421b1e3c000e080fb7d003c388082089ff40020080848b00295c801808002f908003a900502d003c7bb40400460200a000140418280006080a38700115c803c081d80100019c80060815bb10001b8802808008690331f8800e082f50700004c80880492b4028a080082903b858800c0bba00004208023dd007c7c80ba0812a990000f88012080008b080043f05122d0070,
  0x8033d30034f88008775658002433c370001c081b2a7000f188020065128000604cf54005498578c0010160bfc00441fc12c009a0802c1700517880140800071022540818651f0ec04e00b9ec4023a9aab0000580a7f1000020800da3001d9c801c09aba4700000c801e08002f94ac2f880060803d75000e64802408001b7080023901827d0054084b0fb0001ec80065b2930002c0800d8b0f5498809a024c54002a080021d6e5b908048088a48d000120807a0848a1f00007c802451cd54005801e9b40068156d9c00f601a9a800042f29b0000c080340f00fa988044080c1450001f0801e0801241000ed4846208006fd00f9d0844a11b814001ccd4754005a0200d00030082598d0001b080022092840040025c140012080224b03e898804808730b1000108802617b4a40010083d7f5000114800c287ea4003601c9680068,
  0x81b3a1001d348036080373f00e7f08020080de9d000a70804602c69400080c93f4001008003d10a63d4807e08024bb005f888054219270000e0336f4002e2a76f8002408d8d45000030807810000ad05f8e080b008443750002808028022470001808001a5ae870080060800a8b4293fc802c5a037400104bde6c001e222cc000481feb10000c45496800181be35800920c7a8e9000004807808003c75f2624805e0805b490023e881c80897ddb000048802c15de10004201beec008808006d300263480c6daed10016238a78c01d401bb3403660800e59005c58800c8cf1c0007a01cd0c00241de00c00180801d2100b18c80ae908818001606b6ac000208000a30236d8805a08005cb062fb4800c263eac004608020ef03a0b0804a0892e9f0000bc8006154a90001c47dd68003206fe6c0046033d080030,
  0x454fc00520803ee103f1f880ce08003b308003f50114dd003c080107b000e8c802e08028c1013c388036081125500437480861c6b10008403170800582724180282080019108004eb00c57d01c240acd0017a0d6f2c003e5735800004b824f80032080310901e31480180805d410003f48052b65d40010a08002ef0afdfc801c082ff570000cc802a0800dfd0014a0800208062ad0008cc8274080065b09d7c48008080035900d54c80463dffc800060222b400c2080b54b0002388052080259d10fd4c806e080191b002788806608d296b000034804e080005307d6e0823a080a22900017c82c408d811f00001c80280809d0100222c800630b8c8001e080150b023d9c80ae026e50003c08044650126788024019e900006ad73fc001208925850000c0801a2c6c2c004c0800e2100bbbc80680d20bc001208024fb05210082e20818ee900058c803408004cf06054c801a0806a7b000e2080220fbe2c0060,
  0x809ca3000c84801402d0a400061e4e2000c6030fdc059204e3300080080179b04e130800a021d14000698fa9000060807cc001a08003cb012c50805a0800b51002954801e080059907bf2081ae1af964002601a78801ae47150400b607b6b0003019111000701e55500068b70ce0004208074b1000dac8076080003d07749081080b9a600008635ab0001e37489400540802c8104cc9c80040580440006080203301753880740800dd325ee50800c080887b000a18805a036b5c001c4bc06c01f20800119080042d01b76903420803d3301f614811608978bb00002880483e6fa8003c02f83000480800ef901fac0804c08027ef00fac88014080109d00910080120276c400100805bd501274480180747b4004808011a7010eb4802c07f69c006a08030710004b08012080026501b6b480ec149ddc012a08000950271808062,
  0x298640024056b3c005808021e900b37c8006080425b0352688024080033b00e700807e08000fb080028d07254d006608011d7008b988120374da800660800e9b00498c80024f5058008a530644003c080406700f0ec8052080df6700193880082b544800280d3cf80012ba10440002189fb0000a083cad5000144802a080031300acc880241e21c000320800b8d01f8c48034038544004e029838000203afb40016039df8006e5ab624010c080ecc9004e6c80d80800d134979ac812c0d76c40146b77a20000a0800199009ad480e033e15c0162080e717000248805208010c90062c480c81e802401020874eb50000b080e4080035f6640b8800a0806d7300ce7c8020080009511c99c801003a4c400660829380030080028d1a0e388036030d140008080148d03cc94807008007c900408c804e0806467003ed0803c67f3680048080026b104838802a,
  0x80060d0032d0801e08002bd006f848078080011b015a448024021534001208001fd00e868807203039c0038391484001813940c0052080016121baf080140802e3700218880069b1d4c000ca62164007e0aaab80318080013d00b79884a4c499f001c80800119085ea0800403a5d8002a080038f01e744802a4014f0000203c464000a370d280006347b8c0078080014b2d0654801208002dd00bcb8801808249fb0006a8801e08001f3d17bc4800605acc0005008019db005ea08010080e0b7002e80806e01de9c001c08001370265a4801e0806647008310805a08028db00494480240db084005003a5bc00220801f7b0652b080201d273000cc08013eb0030f880100b0d480054049050000c939c48000e0ba80fd00000480106c5cdc00320801d350007a8801c08001c102d9c08018062d30003e0928640600080c3bf00053c80e4,
  0x16c47000320803c89010b44803a083187d000a08807e08384310000cc806c3518c40060054b7c002c080040f006584801c080019900f834800801cf7c038a0802287009e508396080f6610001dc8006080b657000238802208106930029c4805a4e6cc00006100002b8963ac800e0801f490026d8804c0800f4d0064808050082f4eb000220804008003f163c1e080240a9068000c080a9fd008700804e08241cf0002348192825b40001808211ed000090801e08002a148cc84801a08018c700cb20802208000b3042354809608000df08003cb011251001a09126bb0000148090080025148a99c80780802e2d008314806a373548002603b3140042bf0ea800ba0803ec9007364809a08000ef032b208596043ad4002408008210080d48018082fa1100007c8040080004704f194800202d668002a0cba30f000004804298e820004c235e78006008004190fecb8808a080036d011fc4801eb17428002008005090033b88004,
  0x80286706f0cc80c0080f7d300032480240801ca302fb44800c080570b030da4804499d6540004080017f0700a480c6031740000ecd0c5400ae021248024a37382400f6080004f088518808009d43800340800f25111de0802008a1471000020813e08137cf0004c480c030e9ec00a83093dc017a08017a5003a60815602f6fc005408032ed01e484802808058c700036c80783729b400960800b6f0626a0804e06ae84000208053b900b20080041cff0800905263c802a07527d8002c0801e0b01f1c08004076e18005c0812adf00068080b20803127003474818c6aead4000608004ff01a2f8806008103ed002aa880140801e01011d5080ae41761400040804135002ab4801a031a480060080e8e5001bf880480802b8d0247d880d038000037aaaf880fe0800ddb2a39dc82160800e17004d20803c063658005e388c44000206d25800402719f8000c,
  0x1e745c006c128374006616bc10001c080943f0037c8802cad2520001e086c0c00542fc7640018080556f000b44800cae24d4007208000c50154d0800608017e100dcac8006bc8a6800303b8b880042066d1c000402811c0042370128006c150e10002a08235c700033c824e12fec00030080003b0800445046ca1001c083659b000708801e587514000c0858e40008635c54004e0809f77006458802a023974004e0806997019a98802a0803fcd02130481a4080015b0d39b48486ac56b000f008431000ba08003294ad50c800a08d72c700004880245492a0003c08015f7011b988018726a08001201ff4400301b9cfc001e0800ddb045b28808c087c1cf0000a0807c08000892a5bc8803208002c50199e480100a44840008080240b00433c80fa0742e000480801c2700d110800e08023f308be4c80a004da3c009c,
  0x8000f10f961c803605cc80005a0b7d9b300000480ea080011500eab881181fd4a8000c2864d002a60802a6500773483fe08061ff0059688006b1d474004815efd4003a49a9580012080e2c005a0fd080000e042d540012027ec0002a08001070800167016245003c0cc14c0046080120d18bce8804205ae94002c09ab2c00c608000c508000df01d381012004d3c0018c18b78800cc0800599009cb0802a01af54002203943800240800ac10d011080080899d010000208034039378002a2c466c00140803e3303e45c804c08020ef008424803203ddc0000a0832f1b00026480380913540004080022d1ce3fc800c0c9504003e031ca00148cd45b0004e019f4402942d5e4403a208003736c304880ae60125400260ef7e0000a01db8c0066080025f034c8081b008021c1001da0800862f690001e,
  0xd484400440801517071c54808e01e018001ab488f401380f263c051c0800713db46c4805a01d6c8008e7445940084080013908001af0447cd001403fa9401da1370c8003408061b5028f508008080005303364080c0bdefc000340fc3a801140800859041f708006087a85100015c800608003a9121998800c0aa400001e080ab5b0001bc801e0a0f6800200805d13018ea8800a08016c312fa1480263dcfa80010852a680014083c08b00026080040800d3d00e7a88026498cd400ac2932ec00260801ead00084880f4080fc610006c0827007b720041c200fa800f061640800ac0800e09023670806c08001910cba4880729544ec00ba0e3940005a08004eb347a24800e0a317af00001080240802d1d00476880180803fe903ab08801844a118002408065a1009980801c08043c700361880b00800265005f988052080109d02295c802a5c19f00002,
  0x1729a4000205b130000c0806965004828804238653c00460800bb70027188032080023b66d05480040800167080095500c54d00f00984e3100000c805047125c002a4eca18000a151fec001a4aab00004e08054f700ce6c8042080058f3e12e080ee080087122629c802a08394b1000150802c0805053000388809c0804cfd0054a0812c0801ef70010a883fa26ea0402a8203edc003c4af464001c78a5b40036396258000808040bd0013a880100800115080040703c739000606a14c006e08009a30028d080ba01cafc004608054df000c30805a0806f6100344480441fc2c4011808027a702e4f4802408000bf08001a30d038d005a88bb8800240800db73a83608014882fe8002202cebc0008b0747c002e0801e71035088800202e39c000a0801b23027150805a085344300003c80084ac3e4002a080092b484a68803c081abcf000be0801c09faca100001880560809f950067048028,
  0xf37f4000a01f878001e08027ef00969c803808002ab00f78480720880dc100008880660807967000484801c04c134004e0819579001d8883b40800053033000800e08109990001e4800a080020902061080142b910800067915c400600877840040224bd4001880adbc00320804855001618803c480fb000b20803d1b05a56481ca080335f004c788264080035f009970818001ff3000b40ad528009c080003b04e070801e0875e7d00008c80d20806f3d000230801c62fbc80048080096b68deb8800c0e3cd0003836f7c0003c0803941000928804c08051a100033080f0080632f0007b08024080074f011418808a0802f090006b480b01fae9c0010080e40b00189c802a0421e0008a08002ef004e0c815e08007ed0038908154154cf8000c08002770c51f0802a08001cf1bbcf48068721bdc000ac781c800c808001d32d0dd880340800b890385e082940f7b480102,
  0x81e45d000378801808006d90040088020080203314fcf880701b72d800980805fbd01a0d882940329500004080014b080017b02eea900020800f252a6d54801c026484007ebe99b000560821f730003d4806c02d82400660800101080010f0238c1035208000a7031254800e0800cbb048e808004a6af58001a080077300514c800601cf4800702e04e800e62a5524004c080560f002334802408244f700015c8038082aacf00035c80dc08006853a7eec803e08039e50036f881720805ba3000b4c8060080f787004af4800c1dadbc002c03cb44002e647d78028e080fc41000264801a0818451000c0880300a7814f000008809608003ad34bf04808808095570030cc80380803f7d001f54802207b738000e0ec51c00420845733000038804c080014b080045d0111c1000e0800067036634808a0a434fd0000108030080b3e1003d9081e408017c9239f28836008010c10046388050082a197000068802408004a99461c0807608011c30024e48014,
  0x802c6900e75880282e49e8001acf86bc0036080b98d001948805e188b1401a00800e8f0517c4802803282c00540801edd00cc6c8030080187f00db9c805c49de9c0058080028102790c80180fe51400e408002950c6dbc803e080079f006688801ebb9d8c0028080010f5594dc80500800df301b52480821b7458003208169df0003dc81300bc33400ae091f4a1000018805c0800251088a30801e08012c1013da4810e1a852801d40bff3000a80803109002a808310080a3d50004208116028904001208007371823b0801e0802f4502a38c801608b2d8001e08048f70314f480301dd4a4002a17d198002ac70af4003852ea0400160804e85001128800c0959b890000308026080388f00367c80fa0808bff005e50806c0800eb702a0a880fe0801655002054837008001c11be06480560801e17000eb08048080016f47438080be0802f41003dbc805c0843abf000184816c02b9d4007e,
  0x10ac4803fc6f04f0016c080044300871880b008016f90529b8801c0802291002820807e08001fd025494800616d5c800020ef24c000c03326c0012183b18003a3a86e400020800ae5053920801e081b3fb00028c802e08004816e6e3880540823c11000360804201b87c0006a2d53000c6080003b08000e30637bd011a080479902a570815008194c30000f0800e0804601006f948090025114005405397400f68aa2e000b80801bd90f063081227d1ab40006080285b0022a082084840b0007a08028070c18a481900809f2f00864c8020098af1900001c80100802b9700fe7c80600807d33000ad48074080079d00c47c806408000df03f8048050b1e93c000408071c3000624804ebcde8800b60800d0f01c2f4800a08005270050888038471e18008404a95002683e802001400807bef0009a0801e08024cb113a9480b8845cdc006c0800e2f07fa94811a080824500dab88038,
  0x56f164000608000bf728600800608026dd002e9c806c04143400520c160800120804255000f0c802008038cf00682c804220981000e8086640005c080055d0ad0088424080026b0acec0805008005d1047d208010080038b08e80080080801ab90e36f0804601b9b4000c08324590007448008080a7d700b31480c44dbfa4000608207bb000078805c0824e1100067080940802f05000ac88090083fa6d0001c88122215bdc01f00800c8903ca8c80f00801367009bdc803e0f0388004606b6dc001408be20700004c80124fed9000a815280000a66afd94015e398678013007e438026c080116f0127c080466023ac005408000d3189b04800c0807597000d2c802c08021fb00c95c80060818311000790806ac5ad1400b40466a40134032fe4006a08174010002288050bcc12800420843640028080017b04446c808c08031ed02704c806612c740015c,
  0x330240024752964009c07b8f40050080044327b44c803a080175d0823c8804801cea8006602d09c0110a4114c003a08004eb004f0880f20251ec010008004fd008fac805a08000e3017d90803006ee5000500800df32bd57083a801fe400010798f60009608027170025448032080404500091081d808000170afb60c03008025bd02c100803ea25aac002e0808bf7002a18800e0800fb557806c80a6080151f0063c080200800d2d424280804e46a944002a08077f90005f080a2080187d0ca3f480a808004690856c4802829483400620d0418005e632574001e08217d90015f0801e313b24009608000c71627f8807e1ec5f402f051fa7c004e092379f00001080a6080562300c5ac80d20829ca1000360807e08000b30800119052d65000c0801d7d1c39a4805a714d68000c060fc000320800ab500e0bc801e0800059031ee0801201b58401660800bb7004a1082d2,
  0x80018d080038f035ec10028082a100006084e5ef000084800e0801949016a388010194ef800189fc0a8004208008ad149964802408001e70272dc80067481a000620801f0100ef54810e1549c000ac0add1800689d47280036080348b0006dc84c61ad060010801ee7000120d4a24002601b3a0003c020cd800180805d79001238800408007370039f080540801b3702218880601e277800741bb7200018080077356d6b08004586fc80014234ac0000a04098c000c054c6c00b4080286100183c80789ebecc002c0482bc0250080011502961c80620806e8901a500801802e990033007c910009c080011908001330406a90210080be7f0012288048127418005e08000c12d654c813808017f30b232c80201c70240024379b7c002e080a55300118880060a8534004a1e36c8007c0801a2106b2e0803654e1b40024,
  0x8c6c4001e01fdb8001a469394001208044db0096e080ac1c0728003c08000c1080023b0375f1004a0800281080032b01271d00420805071000c08800408008f5003d50805008008bd007070805a12abf400a6081410d003750800e081e87d000a34807e080065b0398c880cc0809287005f208402080881901023481f2080545f033f38802208430190003b4802a080623b0004e0801a08000d307a314804808018b3088fac80be080064d010da080847e36d800440800815017290805808000290c7ce080a808000a76068d0800c0836e1d000078803c08000b308001c9097e01003e169ed4008428727c0006045650004605fd8400c608000a302bc98802a0e390400720802a65004c2080fe0800f3100106c825c31ea8c029c9db0ac000a08004e10f7da0803e25760c002e04ad4800140514600006070b7401a408013f9001cdc814e934b90007a0807e79001aa482084efffc00681b37dc004e,
  0x83b9bd00008480e00803a5100041c8048080c3c7000514807208049ab002108800a2684040018080004f02d8dc800cd746b4002c03c5fc007c080085300fe64807e08024cd0d4a9080560800e4b01f8748016080022d01702880260813847000c1c804808995f900002c80ee0800de72f3a008138081a08d001ad080020801517304bbc8006343780008e089726700002480086950b4004e131fd800640800a67007d10804a02dc2c0168646294031c024a5c04580804a390042048004080159702588480120810543001ae8800c086897b000060809c02ce980002080346300ba9480120805917009100802208001fd046c2c80120402d800120800abd522f9c804a2de8600072083567100023c8046082a47f000330803c0800a31037608808c0800dfd00eae0802409192800640804283003f9080140800d812cdcc88028091308004e081e7610001bc800206a9d8001c058c80004e62d93c0018,
  0x8015c50015b480060802c170009f0800c08001af08003a100fca9001e3caf8c0008087614004614c9a00006081b37f00017480fe080690b0009e8807c0802a9d003ae08038082142d0001f080540805cc3017e78803a04a6dc008c080134501104480765260b0012608038dd005f94803208004eb0032608084081279f000368803a09e64d500000c801208006cd6fc84080323874e40022080041b0800493006e5904fa5e09940214086736700003c806c08000fb01a5448092263200003008007510abee0805838c7f00002080038b006ed4800a61d2c800024bf81400dc080980b00020480320401a8003a0801d7b1a0994803208002a5011560805218cc24000815d2bc004202a89800040a3c2000080811aaf003250806408004cf004a888048087d0a70000d8800208422e70000bc807c08007eb06909c802c0800c61124c5480240a8604000a619f08003c1017f002e4d1e4c803ee,
  0x1e1f08001208036ad00134481e0038de4020a08107b700042080500800bc308ed8080280835ab5000390803808004433b59c08036081058f002ccc8022022ad00050050770003cd763080024088bbad0000b0802e0800827006dec80800807a230067048034080026b20a42c804e0800377006150808c0802dc7024a5881a40802a970006b081540810673000a6881b8080426100e04880ea1f856c000c08002d7009154804c3533c40066080032908003d10059b9008a080358f005e7482f008021f5145f54800602f9a8004266527c000a130230003608005a71d100c80740db82400d2080a187007f18801c0b37c0006608152f30002348036031a2800200803b2d000a28800454dec0010402fcc8002217e104001808026ad005f348074028054007e2447e00094080e8a50005888008156c880342080085301ff84844a04bd100016080341301d604804402cbcc00a0,
  0x614dc003608004696781688050080a6e70083f8800608008db04492c802e08011a7002b20800808071c30110908004486df8004224873c006e1276280016100000d0800089a215850018080c28f0018b4804a142568001808013eb04b818803408011a50962a0802469dcc80030084e2ed0001088032082575d0000f480ac080c24d000564803e080916101174081060803c5b00d92c8056080044f00b6a881060a829400a89dab5c0054082788300057c802c08167cf00011c806a081ac5d0001988026080931f00019c80340800925216384800e7463680024080034708003f100c1410118080201b07a13083b02d24100060080025700a2b080220807a570144e4808606a060004c0804cfd0099d8803605c394001401f04c0060084042d0000a4801e8912a8000a26c82c01c4080045500835482100da0cc008208000e308001cf01a179006608003a9080048b00648d002c080366b00ee64801e0806305000a48801e080ddab003ab48082,
  0x80087178c73882ac031a400044081670500230880ca0800241080031d00c39d003801e79400120800b2d004af0800436aae8001408005b30c6560803c0f5158013c339f9001d0420a70007e09333b500002c80f6203ff800d80870ecd0001b8807808007451893b8800a080085101728c80900800a8502dccc8012b6bd70003e72a7ec0028080030506c7a480aa172ab0006008023dd02977081a20dee9400f60893f7d000060806808005a700e05080340826a170001688012b3c9940086080bf0b000e08807e08010a302606c808e08003e5032be080a8059d90024e080c365000f348106cde0d800020812289000634808a071ed000340807d5900076880d80801a3f014418805c0800265036100803405d2b8006c0801fd30855c0800829af500024080babf002098801e080014b030cf4807285b93800b807d1d80398080cd51000698801cdc49700464082bed3000098800a,
  0x8818ed000044801c0802a9700087c800c02ee5400420c783000200a00d000f6080102b32c1c4802890b55c018808001a3d79e34800c7047a4000a096eb8006c0802a6b00186080120800dc700702c812c0568a401460a7ab800ae080606b0003448010068874006008004d5007a94806810513c005a0ae8011000008802e08000c52592fc811608010c1004a9080b80801127001ce08092081129100041c836a466cf8003e025e9400300b99b4006a0397f8000e024ea4001c07542c00960800b470886088044135ad000cc08574eb000158802a16096c001c1845e400960800617009ea0801e06c63c00bc080043f0300d4802a5247c80064085fb0008a0803dab01b6fc8002041608003a0818a7500189c80023d660000880c14700014a4cee8000c236db0005818fc000020080013700eec08154,
  0xef6dc000c06966c003208002e3007970802e3c94a40078b711340056080307d09f098802808029690b0868805408001f7090ea0800e02080c000a0410d0000c04cde8006e4918b4001c5c1c8400122b6ce0008002fce0005e409eb40024c6699c00240800017270084c08002462c00280800265076e24807eb391a8005008059ed00ac788078080580f0011188534070fd0020a080051125c64c817408002330739e4800a081c69d000a8080300356a000a8187950003c080f551000f78804808180af000288802a056f64005608015250284388022097a3400360e5068000c09c900001208013f3005d9c8006080010108002ef012871005a0869e1100002480180800eed001fd4800c080015b00e1b480b6080b76d008258800c06a190001008051f702dc308008092068900002080a624842401f407063c009a0804159001848801a,
  0x9f138c00260826b19000640801c080374f00139880540800047080019956e4a10008085606500005080cc080092b034838808a08013d9013ec480e484db2c001e080035f006220800a080143b016404808c08004431e74cc80040800a67002fdc801e91dc700096034b6c00420808189001680800c1f5c78010a6ac1b403100800e17003b34846a080fd850026e080340802b4f004d8880080800665007c1880c6082e93f000b2c80408b83e400301243d4002a080036d0876a88060bd634800120580a400020812931002e408064d16118006e094cdc00903c2f3c00182b606c00242741bc004608043f9012828805a086b4a700002480600800a49296b5c802c2da4bc00420f8cc800d00800595003fd8800203cba402260800115080088300f709003c08073c1007bc080aeaceabc01e80802a130006ec81140986ec036c3ff6a400460800985117c48806808016db05ed388016,
  0x804613001fc4803c08060cd00311c80061b7f90001c080015b01d7a8801a08ed5c001801a8b40028088605d000024803e064a680064080013907eb4080440801ab10a4968800ac9a10400020811e150002e080047064e80084080074f11481080d408082fd003ec8829e0379bc004826e6ec000e180000b576b0082d008001b11e4a20807008054c500438082303c6c2001a20d4a0c001e0800175015060800608047a50006fc804a080123700a600801608009490048e4805002e0540018045f140046084fa4b00022880240800a9703c2d08032080150b00139c8094180d5c008c08013eb02723c80360d9ba00528c7f3f000100809805000d50806e08016d30196fc801e23d8380052076a340062080030100643080042ef788003012d8d8001eda6fc400bc08030550034ac8088087a1e5000054800e079f7800dc080018d16c6b0823008044a100c7708022,
  0x63c200060a464e000640738d8002430fd50000e080e1b5000814800a0800773097aa0800c0589f800363f6f6c003211ada8001c023940002407888800480aa3e8003e080296900094480f6080ecf300010084a20799d4024e03f3a0007c0801b9100c5e88038694148002805d25800442a3220003a08000710800397028e9d0062a288a8002e3aebdc00060800557016bc0812e080007104fc24801c03cb7c0050080024102dc44804621d680003e182f84004c5408c400020800ddb03d978801e571dcc002a0263f8003c87c8e000340800e09039258806c0202200044150928030a0573fc051e06f98800f4080746b000ae0805a080ebab0047c48030100006b06dbb48048021c2400140801b370028fc8012097e50003408002e30b002880660800d03715efc80300804b0b03ae248074,
  0x187bd00036080143b0010dc8040253a9400f64347d801161be3840076080101f033720802c0425f8042008163f90004d8803a08053ff00239480ae080457f000648800608027c501f43480240800277046b9c80140800b1b05f414803a0800f53632e38800808001bb012868801c080094901944080200479000022083360500018c80061d99d0000e9a5b2c00460d30f800d201dba401280403e400a8b6a874001e039c680028061458005601c25c000408024170fbea4807e080b599006d08812808140e90002a88400828cd80006241a94005a1d64d8005a080159700a6a4801408002cf02fecc8046080ca93005730807a0802fe70058cc804c0800c3113faac80b00800397956ad48024080204703767c800a080103f001158802a0373ec004e08004bd01150880b41a775000966bf4cc0086080017501e548800a08037a90108fc80180289a4004a,
  0x802c570013ec80022c7878007e08161d7000614805208011a500f7f8800208006c5649ad4801e100958006066476800de080f27700418c81b018a7b40148080277300cc9c8086080136907b1a0801808024df09aa50809a04b0e4002a09935470000188038080b7f50005c8802a08005bf2c67148070080010f02a80480783aa93400c209d252f0000108046080210d03b2bc808c0809d15000c048060080028103a2ac8076080762100084080a8080028d00a23081b808002b300aa008052080a1050027fc806c0852b5900003c80e602861800ca066cb4024e080c2bd001088805a16f4740046080008303df0880980808f71003508802e01c32c01c2043878006e08008510178cc800a081d0b70004388002080110500ac64802e061ab800861c8c74000a06fe880024080060701ae80805077396000c054bd2000a20801d5d08a224820406fca4002402c56c006a0807e7d0124088014,
  0x800b99027678804a080002f073084802208000ef3c6cf0805c08003a14b5078815c0987a000f45f5998016815e4a80014082a8b300058080100b5f2000de08000b5c9500480a80836bc500069c8480080010f0800151156a4500860237b8000408002a50dadc080685388500024086991100003880340800abd1ef3c0803011d6600032080033702ca94807e0800d7901d900804217c8ac005208001e708a1c8802a25d13c000e080a82b0057c8801627b9c4005c5b22cc00840807ea700027480102d990c050c10b1c4002a0814dc7000250803ab28aec00660271b000d26cd344003002ffac0056128f000018a69a900006080063d0578bc80240801c2d00d874801e080337900484080249337a800220807489004c5c80ea080102b00c2a0834e0281ac00d808009250d0f5c803c0805705001f2c802c0814f5d0000ac8042087d7310001408048081f4ed000310803a,
  0x833cad0003fc803e08064c7000b2080280800049080006b91845100240804c0700064880243df3800006081353700030c8018085e1710002648030080c839003bf4805a08183cd000210800608024fb00060c805c42a16c007205a32800247c3e40002a26b9dc029208003df005208804809efbff000018807a2f6024001c08950f90000e48006080007139e700804801b3f0006e080006d15b8dc853eb1d72800980b3788007660c42c003ec34e800022081f1ff000c3c80780807db70147fc8036080166f0832e080087c26d00018875ae000040828e13000228800201b04400181def540046038d4800800831e8f000088804e33af7c00223bfdd80086080555b001ae4805220e4280012189e4c00560ad6a800100800d21002328803224ea64009411f52c005008098f5001ba4801802010400ac0801f4901c644803208006fd6923c0804c,
  0x1269a800140805e2d001ee08064d580e8002a08002f90097d48018080c6a1008de4801854102c004e080c03700052880680802089000748807e032b54004808000a3080015b133b1504ec02512400420800565037bb083a6080283d041bbc80140f290c006a0804d81037998800c080134307cbf080080889be50000208006035ccc00b80803749007d348036080100f000fa88024028350000c04c428001e2394fc0048080ad8100207c80148e627c001c04a2a4006c4a8e6c005603b0f8001808002ab08003ad006549001e082d6b9000374801608132f10000f0801417dba8003448bb80004e080d4e3000d5c806c08cf947000024800c086520d0001a48014080009d0fb4dc800a0800293293da880aa077614004e08019807620e9a64001010000710300cc806829e114000c0984d2d000014803a040de800f6c5e044000e0803e1d009680802e0a21cf900000c8024,
  0x28fa38001029cb98003287857c006a08004b103e97081980298800254080a56d0024388004024030001a1509ec002e08004c11752c080360845239000054805608290d70002c881003aa2c8008604675400826a93f80008095558000c08fab7f000010801c080158321c948800808180130024b88076046a7c009c0aabf2100000c808c08012fd00157480c4a4211c00bc10178c00a0088e3390000848122644ff800dc036090010e08010f118654c814008054c50003448034035a0c000e0306d000301025b0006a080115900771c80ae08005ab006d8080980801e0b15aff08130145950007a0414c4002a6b1bc8001c0800449003cf0808001e47000220914dc011408011810e373c810808372c500009c80d4095c29300001c801808450f50002ec8072080358d002608800c191660004208008bf0146cc809408000b50382148036,
  0x837bf1000078801e0d122c004a0817ca10009e88012080189d0044cc801c1effb400443b35fc001e080ff2f0013e8800c080540d013ab080bec14f94002a027e4000b02d7d6000520fdf5c00aa083378b00057880f4100002f58500081340806b9f0217a880c033fb98003a05a3cc006e0804eb30142e880420843c2d00009480784bbf5c02b808074dd0018348100182cac000c16e0e400ce054cb0003464b108001808050e300a9688018081be290012d880240801079057ae0803861567001ba09f74401161f5b3000940800ab573b9d88014271e40000a08000e5014e8c803208029830466a8809a081627d000aa48084080023b0276e48056080002b05d3e0814e080050b00690c81080827509000324800e080085d0038488006080832d00211c803c081ecc70019fc805a0804c010024a0800c5ab5b80058167d48006801e6c801185f5c3800c8,
  0x8016eb035d548012334128000c374a60009608002f928620c802a0ae8a0004401e3e8009608000fb00feec8034080097700252c801e185838000c4968f000260584ec002808002770094ec82d808016bd1176148174081e72d0000f4803408006830629f48030080f223000174806c08003050453e4806632e3b0001a08133810010ac801628f7d00044dd573800401d9cb80044083ae0009a73f4dc033e420cd0002808003710800397005d61005a08cc36100002480060565e000120804229001884801443fcfc000608000f10ebeb8803a080ff9d00504c804e080050900e8f8804408216b90000d0801e9634dc0052080004f08002bd0566d1002a2fdb94000808f6bfb000064805812a0bc01c80803e810015b4827603ff0000f0084fba10000608090082b9a5000c00802008000ad0b3ec0805402a2680072c58fe4001e085a44b000298802a8a74740046,
  0x800dc768de04806e1d2db002620848bb30000b480440251e4001e080d393000728801008006fd015738801208010691307dc801e3eeed8003e082249b000e5c8060080e7890005148016686100002408005110697c88090022a58002408006a10135f0811a080194511fbd4803c08016cf0028148050952cfc002a08005c9074570802e080125f2c531481d0095e1c001e08051b9008fa88042085ff770001fc82160801ecb158cd8800a080060d00357c806005856c003e0802b99022bc881982c30d80040082179f0000a8804408005270484408364098ae65000018800608016ed04a8ec801e08007d31c2390802611e29400160802173036b888030080026b302a188062080033521ba4c812a0831c0001a1e3a2400f40800185080048b009f6d0050083929b00004480220800013210540804808000f108002570403b10042080028112b9ac800808022210008e48072080049d0099f882d6afbdb4015002cfe4006c0857b2700016c801c,
  0x800115024bd080660f942c00240e1dbc01dc47d47c00100806b05003a5c80200801e0700407c8066080022d23f228800a12fb940096080007102761881b8080010f5ab13881200804723021088807e632adc01da080026900ddd8801c08000710f2b20800c0831a0f0002b88012311334003e08001cf07e848804ed173c4007c080298300e67c806c0800f250612548038058a440034763464017c08004ff003a34801ca7ecbc0024c857ac01a415966c02fc0bccd4002a1800007c45338801c080136d013da0801e62c16c005486b0a40012286248000e08044d7006f64801c0800529db62f4807a09e088d000010801e080064108006a1003c7500400804b7701698c8072db9270001a087b99d00007480a08565b400fe36af0000c04aff80016e08036f700b46480302038540004081d72f00063c801e035a00003208004ebdbde5c80c4019fd40264,
  0x80169705125880260842b83000064800402d33c0014080772100113c8036080db23000250804608001c90feb7480ba08128890011108074080bf9300426880160370bc001a1c458800dc08006cd0355b0800c08031610008e880680a0b0801680474e80094081f909000150805601e2ec01c80802b6d07ff7c804e08023590025188006080032903547481c8698924012608172bb000e30800a0800971cc9504808c080a0df00561480b476f5bc00826a9548002404c230001808005950ae1e0802a080406d011f94800c0801183001e548024080f3af000ef4804a080a2290050d880ac142ec00096409bb4004408000ef1bdd8c805a501ef8000a0806ebd00096c8066aaa288004401b3b006b408015bb0389488022042f3c0026080127d25262880ca081d5ff000894801404fbec004e01ac20004e08038650048f48060046f1c00120242e0003a33705c001e,
  0x7d4d801100395c80148081552900016880c67530cc00ec8a0094001e08006cd0ad2e880420805a9d00b5f480041651a4001a0809a13009b78802a55775c002a2bfdf000102d8070006611c7b400080804d950182cc81a20802eb709fdb081ee01b10400120801d9f07a3f08018a3ad20005e080026901c73480184729ec0024020f4c0050080383304808c80483a21cc0082080004308001bb074749005c081ec4f001580814208006790028ec8164d0323400fa0af8c000de0800b8905486480120801ec7005fa08044080001f20d818800a4a6cc4000e1ffda8001e0345d400300761ec00300813589000bfc80a012114c00560875c0006498d6d800ce100d9c006610e89000d80806b8900022080e208487190002f482060801de1061cf082080800d8b00d500824c86f9e8006e080085927329c80b8236fc40012,
  0x4b51ac00240800511040ad485e00878e050000cc801e0806c59000c188054080f23300270080243a68480098080085f01c408804808006d3368588803c544880002e03993c002a65b7100014080483d000cf8800401f3e0004a022c840016080067f002760802a080092300d254800c0c66e40080081b27b00055c803005bf7c0046080060d0034f8805a4146b4000c08002cf77ad1480420816d2f000828806818d598003c0800313018e30800c0a310800a60801b7f00443484507290b400260800da382eaa0801c02f058000c080188f04d370803e08a73390000ac804e5774a8010205bff403180801a510ef23c801009704400907870a4000608055fd01ac58800e08014330016b4804650a090003c08098cf000d3880987c67d800420803457034e0480580801c5500a1948054860cac0044052e0400d6080024b080050b00e869008a080511100960c813e,
  0x800bfb033dc4800c0801d7b00827c803c09c33400b4080103f001d8c829a039cc80432088e53d00005c820a0804369010010806a080b9d1004ac4802a080359b0023b8802a154e84001a20d140001e08003cb0a0154805208003b99c43e080121dd06c00180802be700782480a8041994001a0803745000428800a01c5b4003c08023bf000ad4804208023c501d748801e031be4003208003b3004dd880280910380026080032b00a88c81fe6e5e400238080043f01df108048080010d4e18c0808a0800133023604813a01f37800760800de70032c48020682634003608017b90188e081ec8371d80258848fc80028255828003c226b90003608030550010bc8042080121f2f2920806201fdd4000a055c680006077db4005608008e900a870805808008e104b8a080b08f13400006080006b08004bd083f55000c0800905045fa48070080013d03180c800808383b70004dc8420,
  0x21ee700150034cf00376752a0c001a080064734193080d208001b1080060d00f6a501b614432000f608002b315e23c804608005c900418880360a353c00661a1f30002a04b7d400421553b8003814310800308b0af8002e08037610255cc8006080051b0751e08074120bd800a808052130029f8800c080028300fb90800408001eb9b4dc8805a1deecc00142d9f14009a81c9d800020801ac900d64c803a080109d004c80806608006233a913482d20c6050026406fbd802c20800ce506f504803e2e87a8000c08166550003d0804e09107c002a2da240001008199f90001e0804e08020b10261548018080289700912c80240800b93a112948006be6200000e7b8bf4002aac6390005a08058f100887c802a0801c5506dac8800a080036d0800593006a15000c08011c5000d2c804e080e0f3002340802a080300d004d34802619d62000a608138650001148020,
  0x80021d1c8e8c8046028500004aa8af7c0072129ab800240807b5f0003408060082e4b10002808070080004307722080840800151025068804208006f700371480cc08009a9069ccc811c08086c30085b4823a10147000c4757c98002603edc40010b66394000c08006f101bf6c803c345a44001408002570070e480c00c63b6100000481c80801b05000e0c801608005bf444828807a092e94026408001df02d5fc80ba08016930a5398801219fcb4000a08000431de680809c081cfdf000108801208136f100048c805a603ed0004e86aaec002a05328000121021ec01c20801843002f58803e1e766c00480800fa301018c8166080020b27b40080c001b7800050080134f007160807602f16c006608107cb0000d8801208017b906816c813e0800bf5328cc8800e1614ec001808031d500b00c800c0807b9b00508c801806478c00602ffabc007008001cd0253bc8032,
  0x7b2b000e8124ce0002408000831036c88012080900d0001bc800e495ff80052052644008a080033b02052080840eca4800780a6cf800e00868f71000038804201ad94001e084fe8b0000e8800408025e10172e080021f762400487e2254002e0800061080033d0324f1035c6bfa88007c857c40008a0810799004614801e0b26b0000c080c1c30064088056080018d08001fd058ff502024357c802c40801d95005820804e5cd8c4004a0817cf3000670802a128bfc0036080008b13ecd08006088316500002c803cba8a14005a08340e700029880420805d55002fbc80040801fd300e25c801a080da1d000118802208c43c003c08001f758374c827c023ab4011608030790614d881d819b7980284080009d017560800ab7cdbc0030080341306bfc4817477268c008c20929c0024080062b01976c8012080030570ffc0806449fe48000e02238400a8,
  0xa6a3c00a8080017508001df04306d00de0800c0b22c3a88076080048101efb4801e0800ae7936c00805408006fb057b888012081ea6f0000cc804803d6a4003808000c701b634801204f93000241572f800460ef34c037a179cc8036a48df5c004a080033501f1e0806408011ab3d3398801e1ca4fc00de0400e0004a080016108001c90c2eb500160800071080009508aa210030214b0000200c0940005e08065c50090fc800886ed9c008a0802f83001720800409e6d4b000018804208072e300092480e40801607000d4480381836bc001c08002c5015bf480c678c828005a1d397c0002492c20000c0202280006080419302051c809610000831a03b0802a08022a307c07c80d00878fe300003c8206cdc550004222a98c0196080006104e2a0805001f400000c083bfed000508801e08015f7010294800a6f7fc8001205de94004a0456200288080ba0d0016f080f0,
  0x800acfca794c8006080061106e52080360800f0b00e874804e22cab80032389b5400040cf7440038311dd4001808002d705251480285977bc0012037bd80012232b8400142872c4020808126670007bc80de081aec90001808618b4237000c80815161003740800c5dfc9800184cbb18000a0edb94003c113904003c0a94c400500800a7f056f24803c09532c0024b513d4002e095cb8002c080116f00ea20807c080766900e898802c099d257000010803442c168001a0800ceb0030d4802208bfd4300003080260521ec005208000fb018fc08032643664009a9c325802c60802065002c548078083edc10003c480ba08008830023a8800ad4b47c000e0806cb3000c8880820801039219534801e0801777002358802c49ebb001c030b01000500801a51001c70800a047d24018e7560a00004080136d012af88032,
  0x21bfc004c08192110002c48020080072700c404802a080074b5dc4a88010080977f002a1880021e6af400ac08002f900818480022b65b800d608004c100531c8492358cf8043813ad78003e0802cb7016094800c089f24002a0dc2a0001232a25c007e0800377065d40802208002230105e480200812deb0012dc801c292eb4000608002cf3aa058800eb2a5e40034081a08300023480380804b49001414805a08099d700a5508036082338f0000d4801e080154915288880881243c800260860b0900004c8040034a0400f8080384b014564800a080c7190004388428092ae80582080031dddc47c801c6c02ac002408004a90090b4802c0813ab700011c80123612080016080a62500bd548014081185100050c804608000c134a358809e0800f0d00222480040879ceb00005480380801d7d1511d4802208004551b7e60805408014b7000f488060498528002cb4c460000408004490306188096,
  0x80032b27adb4805208027af03dd408096080e819000c3c81460914bc300002881243e7cc0001e080502900057c800c045fe4004a119e1800de0803b03001e8c801e080022d080062f00eba1004e99a0dc001e08012b90c2a588004064b00003e0801a3f21308c801c69d614002a08012c100d8788014080e0b900623081182d522001b205bdd4008208035b701c848808602c62c04f2080015101b12880160800049040164803c08022b700128480140802c4101366480220800b29004ab88008080a8370046488058080011b00ceb8818608020b902108480441bfb9c0064080668b0011dc810808067ab009684800208000e50800107012ba900241d09c000160800c774e5a9c8002080116901d930801c57e86800240903595000030801e087475b00009c805a08039230116a080060800ae505c1b48006080063d17167880c80822f8003c08660000180802b55022630800408183430003a8802008005273f455880043e2c800026,
  0x80052f1c2408800808005c907dae8805a3d6f7c000c6c0094001c0801d71005304803c081f4dd0000cc800208040430024088058080061109d9c880420800e57072da4805a15a980008c937b0800520b6e2c02c4049cd400cc0f49a40084258774034e080059f00f000825213e24c004208168c1000bb8800808002a108004eb0059c9000c090d02f00005080340800059081288806e0801eef000934800c08004490eaa54803008107db001a9c802a04dea0001e058d5c000603a048002a0802b13001b648006081b9b90000f8800ca3426000a0080afa30001e08020257ae000060801073003fec8042080aba7000ad08010080193109c450803e05a54400160bec380060045b28001405aaa0001c0231480086071b640024080602301d50c80460812671002cb88104080002f09a00080660272a403a608003fd0070388132022524000e08001150187a88102,
  0x83e78500016480e208064f1000900806804d510000a49194c001e0805f7b00252080080800209051d1080168c5a7c000c047fac004aa10a88005203797400261aec28029808a4813000048828a7b260c00fc0c107c00f6080254f0209e080280801a11008430809608745c30001a4809e0b58680018080183708780880100a021800180800d0f0050888006757e24002a5fb1580044068cc000400801b55000840806208003fb03c4c48016055dd00062668564009408006f729ffc4806e3c51f801965bc20c04ca080298700219882e2080753d007f34801e06c1b8003c02f810002204d1e40012080058f4fcd88801e08efbb500003c800e080d6c30054d080765845ec002a2f60100032084b72700004c801054eb74003c08005cf1ef21c800203e29000100800025080035f21cab1004802f760000c019e180048,
  0x868c3f00008080e20800125047bbc80e001b6140064078f9c001a0800059080006d1a9f0100de081695b0010648042090d40014e51e88c00380804bcb02ea1480243994c4001c08f6dc0056080022d04aa28804c288630006e12a95400a6080723b012228819e080346900048c8366088704d0000c08044080ef2f000248801c0800f671d010080180800d7900db9080146ed208003c01da50007865fb400004080adff00463882ca08900fd00005481400805bb100979c805a0801fe10552508024080010fd7e0a8802a080860900097480280801835052e54801e061b48003208040f700051480340809d310017c48038080a0b5000d1c80366a2a60022e5fdebc00400800aab6c03e481be0805921000de88252039b2c002e0800de70044e880b447f5e0005409fdf71000018803883a6f8007801ea28001c080465d0003608020080150b091fa0801c0729180014080631d015200819e,
  0x111a0000040815c730000a880ae0806ee9002e5c820a03dfc8024028de080062080569b0010e480400805fcf00f354804442f1e40040080085d027534801e03a68000728f222400320800cbb011e88802a04216c001208302dd0001c0800a08166e10001148014050c8c000a045ed00002084589300008c8066a720a0002a080024116a85480cc03b9740138080ecd7000cbc806404fa4c02e2080038b008148808c0a95e000222e7d8400b608345d30001708054080501d000b78800c08005d50ed5308030c9d73000cc38c37800d208c441b0000448118080577d00f984805c11bfe4003a080e4710015a880060800eef009474802416472400360423a80098024dd80004045e40004a08002d74ef0ec804c81849c004208000e50c50d080960801b7300a884814c081154f002d74804e22ce50035e9c12cc006c080006502d0b4800e,
  0x801b050c5d1880f0037e4800420800a490519cc800608002dd034f0880361e9c3c00860801709015a708042080654d00775c83a801d0ec00c608093e500ba508016032c1c001e01beb800480abe88000c0730e000f008692a10000c0801e0800aed0018fc80b408078fb0015e4802c0245e401f00853a9100023480d20687c00090080016f00b2e080380a64b6f0000108064082dafd0003d880180bc628002c04ab6000a850e3d00096081be3500076c80043dd304009e0800223080026500a6a1004e7213ac03241340b40042084f08003a061efc001808017e9029db48026080010f0253788018080008342479880180800a610ff158801e080069da6690c80f00854a610000bc802e01bb1000060800293080040f00821500780790a4001e24d0380030080007112bb98804204b14402ca0915c001320888c730000848008081a501001334803c036194002a,
  0x8000ef0817f883f604d034004408059f500238c80b8084d72b0000e4808a080549d0003f0804236fdec005002db74001608000b50268e0802a09267c00260ccc40004008672ad0000c0801808133390001508014080006b08003a106a64900361c076c000603bb90002a345d3c001e0801079000e6081ec080122901a04880480803ebf001498804008004bd1dfef8802a0800259061e5480080260a400d29d27d000100800949001d7080060655a4000e02be2800e408006117137a0803c0df32801b60800c5b0fcbfc81f2083409d00009883720950ff5000014802a08076df011f20804c08b20f10000488048080006d363378803004c1b8005603caf4003c3710ec0012020d700006027b44002e085d86500010880120806f2f009d2c8006084ef7300004880380ac9245000008816604595400fc0800337007524806c0e8eb4003c08437e100039c806008082d5004b54801e,
  0xa2af00001008005a7003ba0800e03265c00100800265083a3c806e0801d87049dd8802408015c101a680800a0803fcd00855c80260807b0100a520800c080238f0013d88066089860b00001c803014be14002aa25e580042080013d08003b900b59d000a0820c4b00009080241585f80044081f5d90004a08016080416500509480aa082bb61000b6080f0080011b08004cf0202c1022c217ed80260080059341df0882d63c313c002825c38c00540803a5b003abc80f20c27e0006c0922e21000038808408012df003ac0809a0800b8941db1c800608017cb003c00803002f9a00048080003527d8f0807a10e86c003a109578002c080187d000c50802208005b3d7628c802075538c001608004430368a0800810063000400802da90500108044085e4e700014884200528b80004023040003c0801b41023ad88008c6dce80022a7ab4c001208001330d3b9080bc08000d3145e38801602f5a40042,
  0x2109b4011a0891a800ba0801e8900e4fc8044108454002a0807591004718800c0800301004cc0801293eb1c0052080028d08003df018fa9006202e2d4001208008f500553080780a1020027a08000c10157ec808a08002b32edf88803e08014a1003a1c800c0800359129bec81b4080298300201c813a8e1648037603b754008008004bd03cd3c800c2f777c001e0805527006b08801c15c6f0001808002d7069a808026080ee1900049c801e080122304571880360801d5d0c04c48022100003bd2ea188002a838ec000a08019b100cb708002a8604400ee0807f610035708012af68cc00601cd9f40072076c9801d608007e100c37481c6080fe9f001290813208005770d04f481500800115010ecc803008002bd030bdc8330080485902991c80600800c9d004e9c801a07c498001e081816d00247c8078080d4dd00053c80782cd314003608002ab0b35d0804e080028d00de14800a2e1e2000b0,
  0x840a4b000054823008000c5947e0c801008027c101cb9c8048097cb9300000c8002080f1070004a0807815ebd00072080a18700038c807008262c100029480800c3bc7f00000482e80800503006de4803c28a93c0010054a44001e080d1950070388036082ce3f000144801e08009250e9760805a08098510003e48104080c0d7000284812a082a8c90004b080620800419009c34802202cc5800565536ac0072284ff80198080364f001c48813e332c54006408002cf0055a4800c08021130035ac800c08019ab011cdc801e08161d70000d8800c080009d080023b0ce581002408010c106628880261069dc003c34ff7c00060ae2b0f00000880be193374004e08474830002708030080026b0753f0857608016d90010d480720800305061ce0803e08008690c1e5c8006022da80052080474b011154804208b4d3f000090800e1c4c14003c081843f000134801e080d375005720804218f92c00781bf26c00dc080048b1b212480cc,
  0x8b689f000088806608031c702f4c4800608002ef46451080220862dcd000114800604d760006803431000460805d1700183c80802d8c6c00160851c9100037880060223bc00c628da00001866d7100026080a3db003b74803c09702f1000014809a081f8b9000198802c080107b355780807008000df08004c70286e100f261e74c000a080003d080013d12a879023ccdca50006a02d474005a08022e5002d78802c03f9100004bcb428002a086b0f900003c80780800a310e847c801e0800239029928800e0804483000f94802819bb0400aa0801003001dc880040800be9039900802089c2400058ab9db000900809575003db0829c0e2298003a98373c002c2f7154000c082caef000124802e076458002a0847b2d0001148042038820005a0800da3004cd480fc08004558f901c800c0bebfc000813d1d4005a0810c670013d8803c03232000de080010d080013d01bf1501d8,
  0x1efec021c0805209003ecc81080800a7b029c748048dc3a3c008a08062a5001348800c0c71e000e208016190016bc801e080178d16c1a0800c2b5708000c0800bf54611f08090023c70000c2bbc18002c2471e0007206de74023a081174f00036881b4080006d17526080320811cf90030a480b808158c30012b48020350e1c0022187b48002614e7e40088c61e240036080004704440080060803ebf050a9c8006031ba8005402e140002a080136701c854822a154dc8004008001cd547ff880f008000ef08001fd0d0c39002409ed3000320803d4303f34c805401f19c00f608012970037888036080131900117480480849b49000154805217056800c80800a3101e098810c080cca30066308446080d721000aac8024080024103109c8094080015d04109480180812341001c2c809618e7a80044050f50003c08003770095d880280803e57000bb88144080101f1a9e80829c,
  0x80015b08004cd012cb100040804d59022518802005958800647e810000260813c21001ec480d60806e17004a58810a9c637400340800f5300576c8068724694001e083fea700008080240800593014d98802808704350001688044083260005a149d8c00280801ec70c4b0c828e080142f018b408138080074b28725083600800c610045f080480b1a80002008018df0532c0804e080026905986c801201f48000480849efb000050810808004810d14a0806408001a3008ce8801a0800083026b9c802802abac00028ce930000a0802135004f44807a3cf838005a085443700002c803608003550800373020529002407ad200018080099b008650802a0808bdb008084801806d34c0006031e200034080562f0036188024080022d280d108092cdd72c001c0a302c025e47c0880086de2734001e08011a50103908028267600003e07201c00c408020ab020cc480b408055fd0060cc80f8,
  0x800035080004712b5c1006008062410117808010080003b03d86080260dfae400187eb12c0046029e68004e080665b0025bc802a080259d01ea3880120801a2f000924804851a1040020080064700322c809427015c00b608000b502662080d05ddec00188083a4390004f083d808067cd00358081aa0803f37000bfc815c0662cc001ca70db400680800fd316e1c4800408225400380252bc004e08a0cf9000038800a9bdaa40012080163d000d208054d877b8001e080b9f900651c80620e17e800100800aed06793880420800b2900207c801813692c002a08008ef2abd9080140896d9f000028806408009050088e0801e08000250cae54800808fdadb00001c802a0801183105f40804608000c54f7cac8096786a6801e0369d68039c0a4a300096081cba90019d482c40801e07000aa480323538b800066cea5c000c080903100c4cc8108082532b0001348042080153d0044c08018,
  0x802605003024806c0b1d14000208007130126708084080169f012bf88018ab6ea800240a9db0000a0802aeb008dfc804a29ad2801140879f5d0000808316080074f20bf14806e0cdbe80010027a38002c08000b308001990ebd01001201d30c00160c4e30001e0806a4b01992c8036041778016445a64000a8465c70013c1b4968011a080025f009f24810ec633d8000c08015cd002cd0803c080283f03bc5880920aed54000601b578006c08010850f0530804608018fd0f7434800cd5c39c00080803d3f00ebe4800608006bb0628f0802a080450503a034802203bb98004408010e7021cb0800c080019121ec98803008000b30176f8803071b4480384416d1002f82bdd60002034bc20003c0809e810017d880b40353c000060800b2d59945c805a955c0000a0080006d04af4080780800af100189080380800dab003d6080100acbc00080,
  0x8010a34165ec803808d507100001c8264080244d007e7c809408327bf00009c801a0800dfd00cec880580801c450089888026080021da6322c8066080127d005060800601d2fc0078081e00b00010c807e06f2d8001236620c00340ac106d00000c80189bb17c002a386c88003616d784007203b3b80032072ebc003c080eaf500147480d60804061000e40806c080006576e1988080088558002808001d3058f68800e08036ad04dc5c81c2ac2698005207c02c00f806c38c009408006d303d1948018080084102913c8042080085300ab18805a39d3d405ac01fe54000c0802273012054803208006c5030f8080760898f0b00006c809e0805d6d00d318809008026b300311880722573fc0022c2e77000080b2700000408225d700019880320801337002dc4803a2d94e0002a0ce64c001410181c00640808f6500c144816408a91c000a0800151221a00802a,
  0x826405000db48046081dfc30008a08086d8f4ac01560d5b78005e08086f50008dc801803db84003e4d14c00114082161d000488849e08232bd0000d480c4080201d0131f4800c08398570003fc800e1002e000420c789400300800fef28730c802208036cd00319880261024e4000a08000590800e8806c2b644000f201dbdc00780804bf701381c800408000e50d89548042080d8cd0049208066080041b81aeb4801a08020110de6e080040354480078080e657000798802008008e10ae54882ca220064041e0800e950079c8801e03b424000608005950045308036080058f003594807a08000bfc4a0f0802e1c479c004a5902c00082080043f0264cc801e08023e3027480802402a0a800269b00fc004204914800300617a8003a01ac34008003f01400ea08e590900004081c00800049080010f06fcc1004e0cc78c007a3a9df003341ca1d80066,
  0x1a0c4000660800e3b00936c808a0822283000a2080ce0238dc00b208007cd0065a080020e913401b40800083080041902153502941fa874002001ec7c00a008007ed7ff98c803e08119230001d0801808016390048a08036a492cc000c149234002208005270220988018047fe8003c080050b2d1170802a236b74013e08007bb309de0806e7448cc017e0952c800ea2433cc002c083fc7900029c8030039274001e772cc000520272dc0134312af4007c080044f006ccc84fa0a87c57000008801808000df0f5f988016080085300d7048078080023b097bcc801208004554cb978805c0800049037f60803c0801f6701be388010be0ed800bc107990000408004431a617881b882382800060800427003f04802808032170011ac807208f238010a08984df00002c8004094e9c000c080b2c30023c480680805111007c648024080058100426480580801697000a5c8038,
  0x9d64c500001481fc080119b37a5bc81ce08053db006b58800c08405ad00042080020810229003f7c8004765dec011408000a3080055d0268ed00ae04251000661da81c008c66af1c00642eea8c000e080258107a728804003f288007802fbc8000e0faafc00960d1c5000c60815e9f00017c80a008013eb2337b4800208005cf004f00822608031c70005f48024215f940002392d08003a080732b000a2c80983e173c002208000253c7c80801a0801d53001a54800408004d500903c8054080157d006744804208052810003a8801a081ab1300071c801208083ed004e40801865591000ca0800a6f0b183481c8099e94003e039a10004e08000431735cc83b808005ab006d44800608008bf34b1c880060804b070253bc806008003c7006fcc806607bb400026080025f08005270062d5001e080021d026d68801c1dc280008c08200e70005d8802e544cec000e0804e67004d5080d20eb6340046,
  0xb0100039e0af40c007008002950a38cc801406e88400040ce184002c02465c0006080025f02a43080ea083700700013480280ea3cc002a066468000c081f2d7000240808c3b0f98004808013af000f08802e083babb0002948018080049d02ba1c805608000890271a080360800f9500b94480300821ce5000bbc800a08020ab0c7800807acc152c003c05e2dc00a00800e95003bac80b40802239006b34815c08007510656648042238470008408001370166988168080064d006c4881160806d2500f4dc807e0801f010389b080a003f9f000aa0b8d24000a096d4d1000018800885688800ac078ea001760663bc01b4a55784004a0825d2f0000e8800401b81000320802c59000754801e080349d0008f0808a0565f40012080047f009e08805409bd10006a080715100c02480ec02c2840238030474001e08016690016988008dadd88001e,
]

theorem S0 : RSFrame.seg 52999862000000 52999862997892 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114100400054550145010445540010515514515514045555155504055555555555555555555555155105544545541545505155115155101555555555455554555555554515555555555555555555555554555555555555555555555555155555555555555555555155555555555555555555555555545555555555545555555555554555555555555515555555515555555555555555545555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999861991808 0x0 D0 7546 = true := by decide +kernel

theorem F : RSFrame.finOK 52999862000000 52999863000000 52999862997892 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114100400054550145010445540010515514515514045555155504055555555555555555555555155105544545541545505155115155101555555555455554555555554515555555555555555555555554555555555555555555555555155555555555555555555155555555555555555555555555545555555555545555555555554555555555555515555555515555555555555555545555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999862 * 1000000 ≤ n → n < 52999863 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999862000000 52999861991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999862 <= b) (hhi : b < 52999863) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999862 52999863 RSData.cov b hb hlo hhi
