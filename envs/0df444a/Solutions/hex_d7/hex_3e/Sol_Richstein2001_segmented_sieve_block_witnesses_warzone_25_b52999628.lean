-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999628
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:22.509743+00:00
-- url     : https://prove2.me/submissions/25020e22-b8e6-4bc1-9a05-a299ec2515b7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999628. Every even n in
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
  0x6cf6c0014080a64b00d834800601cc4800180b5258002805cfe8004e0801d1b04bce4800e83f6f00018d827e0000a08017d513e2f4802490780c01045a098c003a08008e1017d48802008040b700503880281000101015fa88044080480b02083080a808001f7022ba080180804ce7000530801207946c001008250370007ec8050159074009c080aeb9003f1c80ea080005909be0086f67d5a140004228ffc0060084cb730003fc800c0804859009c8480120ec6d000260801813001f9c802208003df004c80800608235f90003548024080009d04f1ac8008080d94f000bb4800c8642cc0046280278005608008cb2117a4801c0801ec700357c804a080377500b8008010080010125ef60804209d7f400540278ac0020065e64005e08022a300811880320800b5d04244c801008009d9c76f14802c08005a72d3194807e08006d906e3208072ba848c0054053324162e,
  0x810a03003728800a01cdf40008b8c9f400464543c800960c585c00321c100800b8717af80128080188f0971d88034080009708000e302463100c008034ff076ad08020080035b01b610810e0802eb7000bb481bc080a7450023d4839408017330016ec806208006cd9a1770800a02fa0c006008001b708847c801e080096b048ea0801e08020fb001fd480560ab1e800c608000ad080067901ae0500a208c9f5f000088801c080003b06be5080240802b690935b88020084ad2f0000c8801c0800c310d6a708038084bb030000408006094d2c00160800745ccee688012080014b017afc80aa08001390caa30805204e51c00b608013192b49008058100001708000a711f791004e3242f400120811f5100219080020801d9500cc4c800c089ed4300004c80100877e810000248056080127d001408806a03a8cc07ee08000ef080031d0142a9000a0801a6b0012fc8054080051ba5498c806c377784000808006c5016ef4805e0dad78003c4645200012,
  0x877d300024080095901434880280701e8001e0800167243f24805c08003552429d4821a303db001ee080135700185c83f0080e17700050c80b208002930b08b08008024dc0000408000fb0f379880301017d8004a0801c3d006a34803a06cab00026080040702fbac80b8080011b025434801a080177b00122080040800af300bc28803c08009d9a2b6a080b008002e308003fb015e0100dc080d7b30021488002084d13700003480640804be900aa4c800602d6f0007a08015cd047374801c08023c9003bdc801e0bdbe8003e080090702e3c480820800017282eb880200804a6b002228809609bef40028080039708004ff00d88500840801c09004134801a052030004eb7905c00700800d8500a4c48032176ab0048c097c2803a808002510077d8800a080042783fff48098080207d00091c80060215c800dc224f40000c08003b90c28f880141d240000340800071870fd88048159d68001e43977c001a,
  0x80356f06a9a080224c7e7400123bf9b8001e0804eaf00726c80480800a9702103c813a080665b0010288046512664005c0802029044d7c807c080128f000dec806008a579700003c80080807eb90019ac823ada20e800de119dec00484c82b4005a08006d3003008805a0800cb500133c80a806b47c0028087b7c001e08000b5063948801808855f10000a8800e7070fc001008e1c400c6080008b0858f08006295ddc007a08b576f00005080f4080006d231348802426d54000de0802be7001d1c81a00858a3300013480ea082494d000fb0835e0800d690012248036080cb53001008807a04af9c003a1c4520006e059fd4018612bff80006080924700020c8004ac143c001808034a5008904800208044a50019908022087084008694a42000280803bff0102f0803c082db65000108816401b910009c08055270068c88028084a575000138800637aeec0086,
  0x80052f044fd4807008015c106fec48002184378000402de700050080654b001850800c08048190016a880220217bc0092080663b01e9b0805e29040c00860810a330007e8802809a68ed000018802a0800517006b94800202a52000060434bc007204c43000760800f9528c9a481400e707c011a0800305850b7080b40801f010113488256280000308000bf90996d02b40924961000044804c0800859097bb480ba2a4998003c25587000d208008f5004284801240f72800200645680004309cc0001a0801ca30152248010080008301bb3480320803c6500a7a8803c02f170002ac6ba34009408007db00459c820002b5940118030a1400620802cef0029e0807c3b713800b0080e2c90030e880180807a2d0039e880041df5500090080e7c50001508044045b78002a1dac44007e080982900fab880ba0801b7f0113a4803a091ad8b00003080c608007271df8bc8302,
  0x85693b000030803e0800355082fdc8004080009d03db5480c2080aac5005c68805a08011d1117ee48040080010f035ed481ac049d5401b634709000464d45c4059a08007cf00855080483e964000560d92c40018080135d02c2dc806a0800259080033d008431001426bbc8009478e64000380801ac9000dd080403ef31000180860a00026084f9d300017c800a080001708003290b34c1005008023dd0191e0803411bcf800020c90d4002808072c7001e6c800603dc9800029a2104000c8ebac400dc17427c00060800527003048814cb35a20000c086b580384080545300074085080801f0d00d1d08044079748000c3fb9f0000a08049ab0014f480620801877004b2880220f962400960239e8002408000430dd400804e080077950b31480481f66d400365257680042080044f03573c80500805e49019b048004080099b23829c8056080074f075ad0805a,
  0xd0df7c01ec0802c41001ee480d2088ae80008235208002217781c00440e1d3c004e08002f5d3b170803c01c77800660833541000124807008004453fc27c802494b6b4002008021a10006c48060c87cf4006a08006c5ba537085040802531001f08802436ee2000360809467003144800e9e8c58009c0801e710079a080060802d4d0009ac8096080637d011e28804e081eeb10000ac800641d7c00016053ebc000813f5bc0010080451300276c80440817ea900078480940800db7005f64808cc24b240054080eb630006bc80a008029c300feac83600b472c006e6cb698002e08b194001a0800347080041b0174f90018080428300077880240813381000410800c0801655001198801208003cb003afc800c0800d0f002b54804e080047f009ce0801201aa14003cd5ebcc002208002e300684080080808803001f90807808039e50143c0801c08099cb009b88800c5a20d00030,
  0xce5b54001e0800a7b1359d8805008008290d4338800608013af0022fc80280804c8d014fc480720800115080057701a6290042097c33500000c80960801e49004068805c080a8c700280080900802ec1045320807603d104032a267660003e03a56400a00829e330001d4805601ed4800340846900008080030503fd408084080015d075e788048603a2800600800d870023c8805a08038530007e48004080238300a4ac803208066eb0052e883eea97004005c06632c000619fce8000c59ab50003c08000d308001332bba89006609ffbc0016a48020000856a47000160802b1303c06c80060b8d5800120800067559adc802a08030290295e080180800fad3d47f08042086188300003c81ca02e6e8038808107ef0016c8803e0f3d94002e080315d02eef0808c635d0800c0080a27d0003f8802e0800eb702a7a4804208011ef00226880540654300014128288007c0f0bd000c6,
  0x8001a308002d7011a31001e0800f5b24cffc800c0806b4100564c805a09a4533000018804208010c134095c82ca0e87d000a81dad8004bc080017500feb8809c08001eb018d50802a041e74002008017b902babc80420b321d7000008805408004eb89db50802804b840001e028bb4001402bf54001001cddc0006403a70008008029030097d0804272d6c40066080cbd5000460800a0399cc002608000df10bc8080780ee6900006061834004ea1a3680012080067f1e3e4480184cb5140012080a855000790801e2b529c0204080a3fd00048482d4773fc404587a471c003002f974000c080042d0120ec804208085090001b88012035d94002e0802c350026b88018296a48000653097c000808028bb00094480340803e0f006bc4802481d8b40044085dd2d00007480a20800043080014b05735100a0080146f0a63b080080ca2400016080d6ed005d848048,
  0x80165500e5e080240800aab38a018801408028d50151d0803a0d404c008c081bdf100014c80100800065593f04815e0800bcf0864c8803c080e1fd0010d0801808131b3000b60800a0800d691df51480200800557160f94802208003f18214d880180259f8003206316c016008040f7056964841008027af00067c84323d7d500004080f86f0038e8800c08003591e6090801e0800d8d0048e4806e94095800b83655c80024080046925bfc08020081b145000e00803c6a7dc8001601c01400066247b0000e08009f71637cc8040080044f01410c80360803b2d004e78804e080061100387c801e0801da5000870802608052c9002c0c80b45c8774002229d6d800440800bf5001310801e08f041b0000148058083b6030001bc801e080c005001fc8800c100000bce739080260976240016994f0800680801ab10682e880285bc7580068080009db48cf8804008023450ae6a8800618e7fc00180802e79000534804e,
  0x8009890042c0806008002a595970080500804223057ee0861c212f88001e08af147000024801a0800d01004c18800a90dfbc0008036f340034080cf3b00012c800e0805c05023170802e10db8c000e1063b800460800a7b00ac74803c0caa4c003c080240504965c800648ae90003c5ca64800a2040e9c00300283d400e0913ccc005808850c0080082a703000c44803ad143f000428c4f84004a08017e90fb398800c04c9a0011808006fb00249080260435640006080c091000628804008020ab1231388074080044940e730801c3d01880032085664b00005c803a0800269035160803002da80006008008270072c080420341ac02fa08017e111233880fc081ef0d000f3083d4054b080094482e8000320d4b9c0012081fcaf0000c8802208000df07a844800e77d478003609789bd00001c8010080376100d164804a087f28900005880ac,
  0x81708700020c80480815797000b0c80220808a0b000678803c08986db0000c080b0024da00504080416b0045c881440afb70006c051ec8024c055a20001608000e501dc7c807838151c0012080b477009a2080060236340014066934000a080021d01d058801e080101f190e84814009c214004078375c002404f6d4002c29f9ec000a080063d06f768802c080013308001510154d100c402c958000c08003df00519080840800509002e08800611a90c00487530b4006810a27c0054650dac00720807dd500985082f4086341f000148840c23ee900008080a9c10093e08052080037391bbf480080592b400286c04d4005a01f548002602b69c001c080092546983c801407dc3c008e080055d0196e0800e087d9c004c08176b90008ac803208000e30397d8824c0c859000ba088fb400280a76040026080061f02b5a08070,
  0x58054400480acff4000a11e98000f808003b305d010802a04f654000a081598f000468800801b658000603f8d4002a08023f3003548800a08005d12e028481561c16e801d408003050ab9f082940d8d38000208074e70002848010080046903f5c4802c76fd2400100801bd10010d4806e0804561002150805a5945bc0042080008302c278801808018d121de68801e0806ddb00073480a208004e100ab68801e0800fd1001784801e080c7d50005f0801c0838b1900004880d241f88c01c229c85000c008000c7080014b401cd10030080020b00ebb0804a01c2d4003008004eb01606c80122f92b8002a0800fef11b78c802a2fd65000a2932c8400040805e7300723c8002080043f065e00802a95a3f4001208a5f470000288078c790e80084081cd11000430804632277c0002081f9510001008076112b9c002a0800cb3005c408018080122b01c2308072037af40050,
  0x843e2f000064814408016cf02953c820438b88c0064080006702e46480300bb11c0006ccf210001808001c107f5c080561045c400465aad8800304ab4e8002a90026400ba08087cb00096082e8086d1f90000308134067d48016634056c000c04fcec001eadf83800260e1cbc001209f488000c0802fdd0066808030080a0790084a080cc487a1802d007d6d800fc0805a8500d79080060813f69001004808a08006bb00bad0800a08025e10194ac80900800581002cf4800cca4ea40030080022d0c5a9c8186350da80024080015100e0d082d00811083000270810e0801d090c384c801a08032e9003da08042080078b021df48004046854000808003f500770c80063b74e800162d920400140794b400c008027a7000f3480fa0800049080011b17361100320800a210a1294802aa85738001c08008bf00678083d24249740032102098002a,
  0x8006fd004be480445a8dac0066091066f00003880465340b4002c812eac001e080017f01eec8821c08093970027e0803640285c00160800acf0031f880720802861024564801a2ceaf00040142410002a4a6f6400081959d400820800f4f023f58800205a2e4001c57023400c208006414396d8801c059b50004a215be400041161840048081ad050000b480d208013d9007f80814c080d567000728833408000fb0169808024054048007e08009d9001ee4800e09692ad000020802a0f7e04001c9370d4007a10000430487608022cf9f9c00320803afd061388813661a5a40042088d96b000078826a08000f133d85481460e258800640801e890008a0801a0494e4008a08004cf017dc8800c080065b0abb80802a080024b02703480b209a8a8003c1b25b000b60801e25001b74803c0811e2b0000ec801608000b317d240802c0803161011f38811a,
  0x800175080085900a1e1001e080058f011fe48036080015108003fb00ec790352080012505976c804a0800233080033502e281000c03d1f800162c64e400ce0800773a497e0802e0337a400269b5dd8002e0550ec001808099c70001d4801208000a3028578802601da6400360809a7f0057108084037f18027a0800a7b6c5db4834e080b309001d28801aa0db24002a08350990000708006462c3400181ab1bc003a037140000c5219880050027fe8000c080119b00b570801e03c63400e4b71dfc000c080336701678480b88468dc000208005930033e0801c0d17a8002a28ad84001429c87c00ea1a9288001804c0880034080156b006cc080de080440b00077480bc15db6400660800eef0281c0800608011393e9744807008102790030fc800813622c005e080430700046882f6080010d08003970151e500cc080193100f3bc8082080001f13680080c809ecb00172,
  0x8024dd03d0d48014241874004c06fcfc001409de7c007011ac0c002a080175d005328800602b584001e0276f0002a0807271008ff4800c08011c328d34c8072075d20002c0800e7d0010d88046080f9a90000fc80300800239080028100846d003e08052ff0002e08030080385701bd008106228d44017008873cd0000dc81180806689000e4c81bc08009a91240d480a4b605b403100802ce30005ac802408010b104ab4480543e7b040014082abe700013c802e150e7001680800a499d3a408090471720003ec4f87c003c080c719003a3c800613c220000403c76800080806943002258800608a7ab500002c80460800727004e30800e0251a4002a0804cf3000b80809a01a48401b0d1ba64004e05ed10005438fda8008c12e2f0000c572d38007290032c00240854ae100004480541159ac004c49cf2c00360936600020,
  0x111e1c001208012fd2befd880020800e5700ba2c802a073d80004c077dd8013808102290008e880200358580024080038b007690804808012bf2ba3e0808a39ec140136080187f0020a080a208001190173f48558080073700590480380519c400947be43c00020f75b0002404a588003c4d0cb0001208011d71bbf9c80060803a2b00f2e08006081741d0000dc809608fba67000028800c0b66f00006029264005e080a47500a99880300800e8f0192a8805ac43bb4004e080015d0f7cc88018121b180014080959b00f440807008004550151e08176081b4a300050c807c0a2c54024e04bd6005522fca34007c033c3c001a081d3690000b0800a83e56c001e023c40006ca9bd38002403ebe000420803ec902e344803808017b300f8d4805a08008710020a880129b39b400480801387099e6c801c080e833001ca4800605d6000096,
  0x21f2f400920800755001ee880e223369400e60803d9100044884aaa6d80c004008f43a5000024802a080139d004e90800e084596700004480160800649b5e078802a01b81c0044cae5540040080283f0077f4800e0f0d300052080013917fb74804408004fd0133ac801008001c1080029500a58500500b92cc00f40809d55001b24807a0801ad500287881de0cba3c001a0800eb9009fe88010082748b000bb88018023628001a085c4b9000064804e0800607041d08802a0802da100ec2c800a0802e0702e590800c21709800a29d49ac00600825a2900012c808a0803fd30004e0827608af54039ccaa2a4001a08002ab1d97f8800623263c00180800859001fac800c08002590800443012b25002a272560000a3b421c000808001d300f9c4804833fc7c0076080457f00618080200801231007f40804808052eb0022f0801c080241900b2f88050080082302a6c8802a236adc0046080438d002028807e,
  0x8015b503fdc8801a0805a29000a6c804c080055100ce34801e08001670bd0f0803209a604016808277c300011c8102080d1770072c881e610bfa400640813dcf0000fc801e08000c70258a8804811587800a2083a0c300015c80da080cef5000320800a9927e4004808038c50004d480e6080069d00691083660816ab1001f94804823f3cc00100856f2900003c803c08000bf021264806c080136d0f21e4801ab804b0001808001af00c6408004080098501e798800c080605f000420805610e424001c080ade7000444800c0803daf0003fc8066080003d24a0088020080074b0420e8805a598d84004c0803d3300d23c800c051474001e0800c3100865880deb6a5dc004e03fc6000023229fc002e080102b10f2c0800c0800b1b00dd2880060a85db700000c800c080235309dd648030080024b00caec80240804ded03383480507494d400b23cfc18003219888c00100f26040042080f3af0002108012,
  0x136284003802c5ac00340a7904008008789c01740880540016154110002408000d308003b3048799001e09d589500000c800c080371b003cb4803e080471701a288801c08000c101a7c080261561940036082aee3000188800c14773000a6080b819000294801e0806da501501880020801c090bbf7c8028082a5a10000cc80aa0807efb014740803a08006bb0068c481b22c8ad802bc5f5ad0009014e0500050080b9150006b081121c40f4004e0800989086790802a04f31400d2085de15000048809c080029303894081e23d4e9c001e2213c000280800419017d90803249ba24000c08743cf0000ac8030080739f0018ec808402bd140058060d7400da0902cdd000038802e01b9e400505230240036d729c0009c03e15801000543a802a8080037100485880cc02f5a0007e0801843002a4480040b3fdc000608001370cbf70800c,
  0x807e9100214480102da44c000c0781140012080008b15ef28800e5ecfe400f6083ef000b2080031301c5548054080251303c95480626fb6c00396126a5400a201e55000280ee2000008080353b022d508024080abd700b3a8801008004630044e8801e03a1c400020802627001418819004561804ac4138d000061b1424001e0accda90000088010a99638005418000075f6c40801ea555a4003c02a4d400300835b6d000504801297312800f0327468002cb966f0000a028674019eae5700007e08011a700141c803073deec000203dee000246ff0680012080172302d7cc807208246a70006b080c6057a94019e08020ab0147e8804616934400aa0800b3f0022a880900aaba8015008205ab0000b8835a110f24000a5d5e20006c080090700ba188044080366d00e5408004aa4dc8001e,
  0x56d840020032cfc001e25d9c8004208000d308001d310903d003aad4150000c08007456bec98800e0800a8521043480240802f6f00d19c8022080038b00d950801205874c002601aa4000300809bdd0009e08028156c30002401e5580018121a280024080004908001334207b100180856cab000060800608063c5019c14807e08003970462a8801209db5a100000c801a01ae40001c0801cb700bd7886e6aae904000a691bd8002a0eff4c00860800ad90033988010086556f000168804809349800200ac9d8006a080095f05922c80c80800761a46014803a080118d001200822a085ddb500004c802e078390001a080082900307480060734b0000a28116c00020800265595c28800a5c1d5c000c080454905160c803808023630112c480ae0803bd7016900802409638b900002880c60804dc000a0267d8001809dc88700001880240224a0001808001a308001b7061c51003e,
  0x8002f50d3ba8805a0801d391c1c7c807a01cc4000580805a2f001b3080544e23b80036345b7c001834505400b00801709022cb4800a080037709d848800e0803b1b0063d4804e621560004608004090160448008080080556397480365db5b800640804705008c10803820f3200040084215700006080380dbd90003619b2a4019c0807a11007944808c2a6574026a39452000fc0800d01016ad8832408011ab0034a0811a0800709002ddc80160c7140002408022bd000c78800e2d3d9c00640800e3b02c79c801a12c9e000520fa1f400e40800419291bdc800202dd70001c0c049800420f054c001808001156831548024080008b05bc8c801e08004ff047a008018dbdb30007a1133d4003008007e100d184806a55579801ac080357d007db08120082b64f00023086f606bb3c001608d3b5900001880060800151080017502b9bd0030a4f0640054,
  0x9d3b4001867bb0c0042080169727f308800a08009e3005b2c80620806efb0002e0808808000530567f0806e01a17c00b4134f74002401a9b400300683b4006608024850048f880b80800eed008508804224723c00b60867bc70000388010a82b9800740e0b9001321c13bc01e4082cc2100089481e8080064d0b1574812a3fa02003b0085113100004080580814fef0001b08030080004308000c181597100720e4f24001a527c68000c0801b7f008500802824e2500014080f04f001078808e047a0c004201d9e8000c08056750129f080380803daf015ee080100800d130501c08012109d4c001a080715901e78880521eb8ec0044dbce0c001e08014b71005808054052e08000a080141b02fafc80bc080079f0038cc81ae080a63d0020d0804a087ea4900007c801816b64400fa080025700e14881040867865000110826e11f18401ee08009250a2ab88088,
  0x8009ef05cca080aa1425ac0006080015b08001fd05b101002a08005ad0032b48048245c24006608007c9003f1080280809b9f00390080aa0804c15001de4800a1d4858016210bd5c002c07c154006a080002f080005965f11940f07deae8001a08002a13f2e0c803696e048008e20100c03b408022a300069c80f002d3e4003208054550060a0800c08dee4b000028803008000ef094628805e080094d00240c80080800b1b04d47c800c05c5f4001c6bd744004a0802c090092a8809c0801237108100800a08f73c000e08fbf000120ce0f0500000480a2083e7cb000058803c0814441002410807e08002ab080036d006cad003605ae0800581065d80498041b9800181256280056c619e40060080326b009cbc80a60800fb5070bc080620800e571a28ac803c1007b40078188f24008408029e3003b24802a0b69f80070130ff800120800d2b032cf480328738500012,
  0x8002dd0060c08150081a6ab00042080ba080013308005cb0217ed004e0504f0006e156e6c000665efa800a6080123701f23c802c080b6d7000e6c831607cab8004a08039cd064a54802a56de9000f0080012500d49080360b218c000c2742dc001281fa18005e08090af00018c80aa234e1800601525a8011e0a51d0b00000c80c609891000320222c4000c179fec002208031990048908048080001f0a3200804a080010d00dec4802e0801025007cb080aa08016f9088a54800c080127300fbe480d0083d9c001e08008ad027fd886fe08003350cac4c803c080020b00940c801603628800b0081a50100008880220f2e5c001e080025109cb28804e0868e3f00003c804a080bb6d000728802e080380b000b7c800283f738002e0270cc003e083ae0004e04bc6400e81d68d40012742dd000aa0800e4b00232c8006080048b00629080a8080147100baa080a0,
  0x2a26c00360800a9f003b00806a0805fbd00624c804a023ee8004608001a308004bd01b5c500600800ab525b51c802c3e7c1c001208079b10009b080300800fad004b708010080003b05c73080546cc40800f00800a3101306884344cb3e000d008285c10000c0804408005770069288022067b6c00428016f001580259c00030346b2000640800eef018a688012080013300d5fc800e0803a31005e28804e18b24c0024b4ffac0018080422902987c807e13ff48009a02cf3401c80800be101311c825e08000e30698888014080040903ede080120800aed024adc803408001b17ee4e4802611ea08001e169904001c080233503e364803e080fb8f0000f880ba0800277483914801e0800a67041978801858d64800100804b59005358804236abfc00b0080268f000eec80b80b4a44015eb710a80024080014b21f980801c176ec8008c08074dd001d5080340604c80084,
  0x4bf0c0006080036d199ba880780803f4100145880c208000e503284c81b60800b9b00174880ea03d5ac048c0674fc003c08bafc000a08000a708001a5021cc100180b9c10001208008db286824803040ee3400180c480c003c0f9c6c001a080006d0265f0801008898b10000308006080065562af0c80b4080cec90010a48026074cf000520a187400307a2224006604b78000140509d8000c08003355e0cc08070081dc9b00042080aa0814f39000994807e08002f901a59080ae225a6c009a080184918b5808006c5904c000608004e10039a8815601c074006008457f300024c80540800e4b006f3c802640a76800580801a03144f78803c01eea0015608282a1000a14843a0d2c40000c0845ff7000328801c04b03000380920000016080106901bbac800c080016102c34c8006082296d000630808c8867c8007808572a70001e8800c081141f0007d08012,
  0x800b110630d8801e080089f289e0c800e0fc7a0003c24aaf8005813ac8800f2080663b002204807622c728002609b03c027a0806b9500094880260a367c001e0800425039a608048082d7ab00025080be14921401620d79d0018808001370ded00810c01e828001464f1c0005a0803637002d4480060886000112080452b0043d4804208016d900199880440916700048a9da400036a9b374000408000f1076bb4806c080007f02835c8036080015d17f02880060803b71027bdc80fe0800e4b039680803a099edc004e08003a119c350839c1834f8005a08013df33dc1480860806d9300e1f880541edcd000d802612001e60809f050013ac815c080059503edec802e0801253005ac0804208011ef0af47c805a086326500004880900800335351eb880327fa1740048080042700358480360800fa10011c8803a0805afb0032c4800c0800623d8564c80361428900036,
  0x2aa10015a0656f400b00806191000ba48432145598018093f0c8000c0800287021980800a0249b4003cdaa3cc005434167c005441c82c000208000b508002e30e9f21005a1fe514000c0804e17005e04803008c9e9f0000148028080006708000a3b8e8f5002a1b08d0000c0801625005c28801208002b3d28d0c8078b225f4003c08cd6070000548056383f80002808000530c5730800c080017f009678800c080100f00450080027ea744006a044c28003e080097704525c80a85373d4019804448c012c036e1401780800cf102cdfc802608cff800d0b2f9f8000e7d830c007c9388ec003c0f906c0060739b0c004e49803000f608003d1007dac8036083f85d00019880249b63d0001408081af0013b880a008010935511d880927314d4005e080059f0079c8800cb3097001a41ec198012e3b5f54003a,
  0x5b694008e08001519f7f988024080a8e5000240803213558c002a9f43b8002208000e90800137084cfd0038b7d05400360800599053198802808003cb05095880384898d8000408032f90004e0815c08004cd9ecef880aa15c6ac02562edad80026d1e63400ac080011b02709c803604e3780054041b5000021408ac00544c36ac000a037e900024080659300e088806e080050903b45c801e08005d51be0908070085bd45000030809204c58c00241df8640030039b8c0268042e3400c20802eeb000590801628557c006e080125f001418808a080d3b1003f1c836404016400620806f9b0006588070080076d0a6ba8801e2dd6ec001e08001eb009330802a09eb3ff00000c804e08000952d8160c0c208052c7004c0c80460800209080047f022e310014082ec1f00008880180800239007028800402361001141b8e68003e06609400e80fef1c0056,
  0x8cb980222080c1730008dc82dc08016b500fce4805008088cf0033f4802208187ed00271880120801af30013d4803e1a1bd80018059e58000c080405d003200800403085800b4080b5ff0008d08014113678001802277800b802fc580044080098f14bf40801e0800e4b001cac8016085c54300004880b008008271a0ee8809c080097700694083880800d00186080025902becc820a0800083080011901ce3100c808088fd0002808036081c40f00011c8036063e080136d421f4000e0c56e0009408000e501498880200840bd10000e8803c08000e90cd9408012023cbc004009db1ed00000c8014027224001c08004c7056d3c80a2329f28001e0803b7b0005ac801a0800af106de988106020f4c02b808075970177848416080b03f0036208030080092b23b4808012080220300508c80640840cbb00003c8018080072700f714804208000e30b41e080180803379000630806850ea20000c0800be900a02880d2,
  0x46cdcc044ab556e000d88180b000400923823000030803e0800251032b34803a2a8ac000080800685875e1080a803602000640800bb909595880d208001cf080046901b565000c71e74c004e08002d79c33c080b40800ceb1029d8809c2645a0000e4466e40034080027701d13c802a0800fb3005da8803206ac0400a027f1a4000c24170400bc0857a73000034813e08015b5003a488250259d58007e080005905e20c80c00357b4002002174c00dc084a61700006c8008081434003a583800001408072e300b9f880365b3b4400c61f6c60004808008c3251770815603fac4005a08025430350f0802208011c500507c80480802b8d000e4c80f0080042534155c803e080003508000ad04f6c1003c181e280058073758002cd120c00060080235300c08081cc08001150e49a8827057ceb8000e297c7400420a9a5830000088018080016f03e27880b8,
  0x19e8c001c29e7940018281c6400440801b3700390480241b698c00ca08069890086108008240e20003c080bb9d00a5888034025f80001e08003df041ba48002be9dc0003408001c93401b8804a0834dcb00004c802e080346304a38880300800f0b00163880120816055001b6c800cbdbd54003e1d08f0007c020808001a030184001c02f0c402d808011d7098e54823e080c6970015c0821033e5e000ecace6c8011e080040f0107c4805035f2340010080124742d95c802a08005776cca9880620801aab0b6b0c80300800137080015d03406500460800283050b088020080016f0800355013ad9006408045a30012c080480800f07017370800c081b5d70001088056054bb400124b0298002208008239f68f48050591044002a83c53001e44735f80002080a0570093bc809a08007550d329080ce0801e3d00781480460264a8004e080063d349674803219c62800ba,
  0x2e4400017c83bfe80066023c84006c08193970000d4808ea4e3380036082607d00015c80200281a400783f190c000c027aac001208000b301e19080520bae3400060813f610000c080060800a7b1c71fc800e080002b08000e30fb169002a0807ead00260c801c08013ff000c54803eb62c90001c1aea88014408012710f6990856a08000df08628c80060804e1d00bb5080aa0809a0f010514809a080002908003fd0e7739002c201dd0006608148d300014c8088080a4ed000c6c808c92467c000a080c22f000438803009f4cd1000018800e1a9cfc004e50a230003a21225c0002948f68007c08000b515c780801426de08006c0810cd3002380802802c3700012038cac005c2a4f640030080265300b054802a08011c3022b208034080013917dfa8801a0b0aa4003c1071ec005e087b92300003080ecce3fd8059e08015d700e49c8068a78b8c0258,
  0x8013570d25dc8020155b7c0084080009701cdec80d208223150003508018080149914c4208006080c91f00568c807c0800dc7002cac80740800c410013fc81da3b7d4000ea238cfc05fad09a18001607d1fc00320803b8901ac38800408023950025e08006025d7c000e080c72d003a8880340800e75026bb0800c01e01800a2d069440018072354005046b40400183b83ac000608009238b29b8809a080f50300192c80240e952c00186bfe8c000807f454003a04b1c8005408005ab008010801e141e94002617dba8007825d618002808002dd0246a8806cc071d0007e080022d017c9480e408000970930cc80e4dbd1ac00200808939000374801608ef8c3000018801808077cf0001f880c80338a800340800eb101761081686c1b00014c38291801240800bf503db60801e27f444000e0809d010006e8803c093bb9300001081a8,
  0x883b7801082fe998008001b568002408003010c6a00803c080041b05e958816c5089b0056c08d11fb00002880760a876fb00000c80060800cbb001aa0801e081df2700011480a425318c00180805fd5004f04801608001df014d0080240aba68005402ead0001a0bc23c00300800293008734800a0800943147588802c08001f30d6990806002b1f0001e08071150003bc802408002c502f8ac806463228c001208013d5004f2080380a793000100801f750032d0805002d25000100805215003930800e080025700b07480600801e0105eb64812408129310005c483fe05bf10002402b408008a08016f9018f7c809606ee48003c027cd0000c08001c1038018804001f5a80068689f68021c0818e330002f080be08001c119efb480061f1cb800d20655140018081d4710009b480060241c80044622a20001008021af0018c0802a08023a7003f0c8078,
  0x5a99c0026022ec800283cd788016a0802fdb000f14800c07525c000c0810933003de4810c080003b0800095257ab503780d866c005408381890003cc801a0d6330005207cb0c00206dc88c00121636a8007e08001b1009af4802e0800481007770806208024fb002eb4805208004a9330d088008080022dbaa1c8802a176b94000a0800b7b01f350801e093084700000c805653bdf8005831894800840822855000a5081ca1d1394020e080034703f12082720801ce10074a48154642b34000c02058c001413eea4004602f2c800780809b17002b088014174590000a08171f50001ec8092026fc80006080795d00091c801c0ad168b00000c802a080082902b62080926a8ca40048080b495000e84801c0680c400445e9d0c0024080035b004354805a080443f0006d0811408002570148e880400832a890000a8803c0a347000780408600024,
  0x801079001404800c08024cb0eddbc80120802f7502bc9880e420aa80008c08007e1008098839c080554f0017b08090368a5000222e6a34000c044a3c00420800925006db08020080899b011db0802a025a54002e084ae270003c0802a032ea4005a08000a308000c103f439002606575c04560382c000040803ee7004cc8809e25d1bc00060470f0001624299400ae14dee8006250692c00a8127ec400160809a5500cb58804208028db029724802a08001a59fe250801e11cc7c00aa080042d0148c081e40800b51004338806808043f10038d880b408015cd0bc8c080040707b8005c605500001c081505f0018488030080079f94c1b8800c034230000608372d70001148054c49e54001e0dd82000480425d000300c9ed000240801af300088880540800067080007123ce81002008003130fd54080c408004c1006798815802c548021a057c3c0030,
  0x1eafe0003c0800851021ac8802a08068d100039c8054163d4c000208a728004808002a554296880426436e40022080008908002410282f100da03549400488ae52403ee08002236530d082c61c08c40010037404007202a7e000c8254dd00106080006d04fe0c800e2115c8003a7f41cc002a9e47e000083262f0001e0802c93002e9c80480802f1100086c80101a5824000c087d5fd00005480560800a97001660802808014451fc05080e008004ff00ab10802a08010730b7554802e0801a03050460802a08017f301dc9480de309750024e034534010c0812ee700045c8050030d6c01ba01f4e8039e0805bb1000974801608003710676208020080068506dae0806c080015100cbf8802e080204d00bf6480500809d3d000e0c800407b98400260465c800180437a8006008211b700011880dc084a4530000f08032273c4c000a36cb58002a,
  0x81877500021c80183efcac00360d533000ce084c28f000374801c08002a508fcf48038081259f00115c800408051b903648c808a08012230863d0800c15292800321639dc006a3c9960004862b830000e08140fb000134810c2432dc006c080008b080009d08648500860804adb0374c8823803b1a801e008002c5048ee880240800139080020b02640101860800af1007e0c80d8086622d000084801e080016f03cf488014080127121c02080dc048b58000808000710563a8801c08000c5080035b014821010e186a8c006c05387400022438f80096613d84001e080a829007a80803c75ed38004608032b300297c80080800de5001f3480360801bd101b10080840814953003518807257cecc0078a02b24041e080215b000e2881a6136fac013c1284b40086080128f0063b8802234e474000e03a7080078052d18002e08002091d91e48054181a9400a808006470083f4802a,
  0x82702b000094801e02246800040801a2102142080360815adf0005c480660813d0b0021a8803202afa400281dd75c000602d16800a8080d4dd002fb8802401a250009c2042e8001408001b1dc8bb0801808001c11ba000801e0844ca700005c80f60803ba503b588801c0800b5d037b6080fc047838010403872002d008130b700140081d408001a500fec881e4085ec5500003081280805bf3004b4080420f9a04000608001e70238708048080a8050002e0801624c60c000604cd88007808025f90fead8801e080914f00a26c8072580ff8003c08001852818208036080121d0065dc801409102390000348004351d2c0026080bb270002f880a80811e1b0012b8803408018b90b5a40801208001994c56b4802c081fdf9000554808a0f7c1000dc08018c700cfa881b80d29380474080323500cb20804808009c700ea50806665323400ba084a395000230812c08000bf08001333b10c9002a0801f010dbaac801c,
  0x8009eb14caf88016168b6400560a3090037c0801127091ed8800c0800515118c20809e08001850771dc812c0a5d8400700b1984002a04ecd8001289a2dc00c8463e74001003a55400900c9f6c002a081c1ad001890804a0a4a1c0010024f6c007808c3f40074daae6c000a08002cf35ccd0802a0f3744001a0814bb70000e880960800065052294809c080024b00881c802e06d7b800f20800cf712becc81b608f138048c46a840001808329000100800757006a508014080a4930002988028081975f0015d8801e08016af01bf0c80080809f95001864804c080025901d364c00c01e654008c080217d00242c82aa080036d0042f08002828c74002808002ab7fbc9c801e08000f126dd8080420800175010464803008037f300042c800c5cbb9c007ad7437003a808002510c70408112080006b02b7ac80140802bf9008dac803a080697101c980800e,
  0x801b5501503080ec08005b30036e881e60295f400cc0801a87001d2c81502a709c00be08001af0163c880c8080187f25578880cc080142f01c91081c852fa80003a080042542a2cc800c08021af0112748014080119b004894801c0c0ec400ba081c600006080107b0012fc80120829ec700063080245b7028002c0481f000460805cbf02631c800608000d30171188120045e28001401ccd0002a0b9c3c00b8080479900545480500800c5f010f0c8046080008b08000df02aa21014632651c010c08000b3048b4c82c402484c00120808e690003f08002ae2cfc0064b1885c0062113f8000542522c800307c79c801ae08004cf008c64801808002a508003e5006a1500182e0cbc002c08023d500086c8010080582b00e8d480ce081bd79001bb8803c1bfa100040cb09700002080434f000424811a1bdef800b40807faf00059080ee080013724129c80c644ad980110,
  0x803841026fd0803c080955d00019880060803f8b001b84806e04703000ac4938d800c008428990001f880f2a1a4ac008a0802da900124081d202963402e40801997255e7480423f0af00010329970003208012b500d3f480040802e57000e1c81b60801b7f000b888014022fd000c0048230005808026c3012780803e0c4da400ee6ce3e8006653874c001a080038f013fd880a0080047f328458802005178800340800e9b0393c080625774cc0016c1b27000961724f4004a082eee50001d08034080002b080025f06583900a8080058f002bf8803805514800280828903000d6880440800815096970812a20a06c027808033a10024ec81360800f43044a6080840810ba9000198807e0805a3b00099c804802d354002008007e100cb9c801c0805381000a4480507de804006a08023c9001620807a7fa38c00463efee0003c0801e2500ab1880447357a00028,
  0x8000710800329024a2d00960804b770270d8803c0801f4902de1080540800ed569efe88056080179b01b47c800a080020900bb08816886c0b8019202985c003e0824cc1000e08807208015050039a48394086516d000024802408001072d6e64800208009350301a08024084cb050001e88010080289f001e1880380802c81005fc880824c31dc012610f698004a04d17c003608001612ba348806c08000c18aa660804808005570042b0802a023a4c001008001eb02dbf4808c058e44006c283aa4034c080770300240c806224cc50002a346bf4001608038b705439080326401b400280815a0f001d7c801808005290047dc805408041f30162b4801a0802209002f508046115c2c000208053450023008046080031301c9bc80660802d1d052218801aa3a2c4001e86a658002417afd0031e08004bd00606480e4033e14000a0800b2d002148802c09958000880815b23000c30802613643c009a,
  0x84364f000080810c6ad53800660800d69049d4c82d8081d21900017c8106054d20009c08001f7c3d1b8801a08017410c738481961943580014080b93b000320804e080009d0277dc800a08007550a5450803e0809c9d0001f48048058244003a0800397088770800c08010f3024858803261067c00580806c9700102c80cc0805c3301bf2481c208001cf029958805603cf14003691d3b0002e0309e4000208188ef00263081a23138b400800800a310028048036385d80000a028b2400140810e77000d4c806c0ae13c04e008007ed00a4cc804008051a300489c802037e10c0064105804003608003c729e3c8802c080386f001e20802e0802ba30313a4802a080049d007710802a08009fd001b548014369b3c0010084c913000054801a034de000f45d6108003813b24800cc100023300719080220801a1100327c81280e07bc001601aa90000c09ad7070000188012,
  0xf6ecc00de74885803180837f5d000058830046e30800040800bc3002ca0807e021bc40036080061707588880120803fcd00e85c804e08003ad4c92a8801e080003d0447b48084080486d003a44801a0800b1b005380800408005cf044508807a0cc08c00d008026830b583c806e080c5d70037a8801008002b3009cd8806e0807f5b00f904801008018b3004f14812c081a4ad00009c801402a154003c0839e9300037c802e080f6eb0045d8802a031bfc000809833c005e080110500a9c8804a0802b3d001634818a0809589000210803254952c002a2c25c800460cc50400e60800347005a408198203db003961431ec011a548b90001c080011505ce68800c1b8b20006208004c1c7c34c8036080254b00a270800408002f9047d188038080006502e08880100800647006e28800c0800a6789520080306644a000080800dd30069708028be7dc0004a0b21d4000c043aec008a,
  0x28390002808073ab0125a0816a0dd48c00cc40933c001c080187701044c803010e03c009e08009ad005da08004255ee800840801cb50122d080c8080026b20f14081722143a40036080da9f002430802c0800139011ab880340807621003c3080262776c4001e0271d800468c541c0030102d2c00122e3db8001e08003fb2a630c800e0812d9d0002c0801e658214003a080001f07887080b40801bc509d4b880200261e800420802b4f00297480460801f0d01606880c2080201d001b2c81d4082491f00100481600800989372aa4820008002ef03aeec800459a1ec00cc08148fd002064808a081e97f000ca88048080614b000c18802a0a59b3b00000c805a05c220000e080141b003fdc809667760800100800c95009a0880620801421005da480ba367700000c1e2738000c0804f07013df080342b52b800080801a6b0021388058080035906619880ae087fead000084811c,
  0x81909300055485da08059b101ea20801a072e3c00960824c0000c285398001e08010af2e5e8c8004083385f00051c805a299010005408016d901fa28805c091745500005080460844bb700003c800e8eac48004208020c5005ec480340802803000b34800c080017501ee7c806808004e100e20c800c095c2cf000014801e181780000c0827f71000178804e0209cc00e8cdbb64022e08003471dd8a082762095a40246080017508003fd01333900f00ab2880026080041b01ce448078149d44001808183bb00016c800408047710033b4800e08148010005f8808abe66e4000a08003b301a130800e0e40ec009001a9740048069154001c03c6b40014a14094001e19a37800840802b8d000aa0809408003df0353e8800208348c0028023424000207c4e00048114d7000780800e6b66502080180a16f000700802867005eb080e008001c904def08270,
  0x847a6b0001cc80e402edd4002e0807c7300691880ba080051b007bfc80d2080012508006c5017ac10014682d38008a0805b79000284816801cc34010e080015d1635f880180801d4b00ccb8801210b404002208000e5db6c0080540800bb70216a880240801eef0e3250803868786000ac08002bd024198807ea7b1640006080008b07ac4082e202e26c003e0854895000200821c082347f0000e8811810000170d9d8881940800a670487f080349d0d2800840800aa9025500806008030710018c080146855c8002a0800b1b259964800a080b69f0008708104080da1d0033688066775c64004e08001e7008fc08030080010108008530112a1004603a47c000c086b8c000208007c91c5b6880a676bb1c0056080041b00df40809c3667a800160800455005454800c080042d36cc3c810a080107b2352d080460420cc01c20826e0012c08001cf2403d880660801381001d7c802020caa4003a034bd8007a,
  0x8049190291bc8028afae740018156ec4009608059f5000450800608002d7024d74815608002930058f88122031bec0012087b2c9000190805a0801625002bfc800408010250d1db4801e175c9800e021bbd8005408018552667d0801008104f9002f7080d808005d1402840809c1f993800320804807015bbc80300800a970333d4825e080019900954880f00bf0c8003ad0392c01ce3f48a800380800061080006d06bbe90058080128f00cd3882fc080085d016f00800680ee5c005478fd54002e152b500056080205100d83480460805ced0017b880540225900042080240b06f6cc80620805a3b001c788028080b989001a588024c7d61000320804efb0023ec806a08f0185000048806214584c00120800c111323108030080094d00b6908028367020013a226534027408055ed004254800c523af4002608107d10056e08040083ba4f0003608050080217304568080101870e00032,
  0xa38530001c08b8480012080153d00891c817408008691dd90c8048a6a31c000e26690000422e68ec001008022f7002c4c80503d0ff4001e0802e39032c80803c0813b2b0013d8801203f76c001804ca8c00243cadbc00f608b1b0f00008082941288b8001c08003b31466a080320801af3136b3480063abeb00016080ecc900189c80e0081dce1000a9c814804940401860801d7b0da088812208a684100001c801202a940005e080010f08003c702451d001a551590003c043f580054080d709000f1081c01b9510000c0819fab000c78800e03044c001e0804ffd002b4080240a2309d000008800a282ad4000807ccdc001c080144d0215348018549504014a0801afb0a4c58813426b9900286145ddc00980800851021d7c81ba080114500234080f25ec6f400b208019490095b8801a89ba54002a08030a301c2508012d76d2c0048,
  0x823c5700098480180802c7702da44805a0801ec5000c6080a2080044300b4b4803e0802a8b001120800a0c792c00060eca00000c0a28280012080ac150001d4800c0bf52c003e78b71000300801b830009b0808e3faf4400c6088312300007880c89cbe1800be0805c75000ce4811a04c728027c082421d000c90802c08002f9012f68801e01b64c0034080018d8bdacc80aa08000ad080017505de6100c627703400be080014b080051700cca902ae0800e7d09c184805a440f1800105db5980044080c60001608016d305fde480140277b4000a1f2d08001408221470001d080100800f170dc9b0804a539654003c0a33fc009aa2edf0003e01b5e40018080c49d0002548060080047f585fac80040800a9700225c80ae25ffe000380429b00118080e93b0001808284039e4802e008183250001c8822e08019b5005a9c8060082fd9d000054804a08001eb08008db0082d9000c,
  0x80dcf90019548010038de4002c08017ff0044e4800c0800161013a7480540ada74002e0804783033630803008001910c38d0807808001bb649980807a161cb402da0802a6d0035e88122082d39b00035c807c080206902748c800eb24d80001e081a2310012bc805a5bd3900034080006b88d3588096080002908000a70588cd00c0d5c4d40008080202709275c80c00856b7900012481de0800e7d02d0f080620804ce700ab34802e3ba21000600e1ff0004401c088006a0822c3700015c805409798df000024804a080a55300080880ac9b1c60002c098cc8003c080bd5f000130801601da24006c13c314005c09940ff000014811a744ca004c2080e23d000154802836333c00301a649c003e036290001c6115c800360439d400840809e8f00f4bc800e080931f000b3881ce08103bb000ab480e48425640072104120001208008f9067b4c8016ad97300066,
  0xef7600096080894d000dbc834e0800c83020118802c0876a69000040804ca6180800060800407092acc800c360b4c000c080071357fb7c80182d090c0002085e58002ac29ccc002e080152b0e3658802a77568c00180808fc90036fc804408014cb06a5dc8402080368b001768800608012310c0b3c803c0803ae501c1fc802e08018df0044e88020151898007608012cd2966ac8020083eeb50005cc80289557ac004e3f2dc00036080022d0083dc803650425800320e0ee40024048ff400723a29080016080010d082bcc8048080177b02163c8150214dc4006608000c70fc0308008080095500f260803408058d5001158800e081f4710004648010083d1e700012c815e08000ef38aa40832e080162501245c808a06cd50037a585c44000608071f500db50803c08000e5080011b04cf49007e0801d9f0043f480960800419007390802808613f300006080541b391800780800599ca3d288032,
  0x8006bb00efc08010080158300d3e0803c08000a3061b4880120be2cc004a0cee9000120806b0f00530c800c0800a57015d54801c06ef640018080172703570c802c89090c005e080b1b90030a8800637d5bc00200c7f9c00340865d6d000024825404e964073c08018d1103efc80f00733d400020f6e8000340806b3901e79880181586b800145ceac0002e0802e39026cc48054085968d0001d4803608016ed007fb0801a08392530000a48028082629f000594801abb2f58002408004cf10955080340800d8b04036880024328a4001c0376d4005c0802507007b1480460800b8d005e08802c2579f000040446b80014080229f001ba0800a048b64003c2d44dc0014080bef3005f84804608009f777b2608038080e17f001d9080660900b1900001482e2080161300ad6080fc080074f01ad38801208000e5018634816ca79ab400b60b69c000120800a312a668c811e,
  0x8000713c90d880320804bbf00d0ac804e01d1b8000c08003f108003f5006401001c05d0a800601785780396237294011005024c002e0801b4f05ffa0803036690000140806a370026a8807c03c720000808096fd004b50804e089c9a100004480e2cbf730000e19c1e400345f420400140801279002f4481200803ff105cbdc81e60869a800cc6befa000041353d800386450680036081faab000f2c804605f2500012084496b00003c80860803fd300188080360b371c002808135fd000dec803e7240e80012b78104000415729c00d80491ac000c08811c00180800bb900291c801e56c0b8031208001c1887c6481ee0333b801e4080003b1f332082de1b905c000a0c3510004224a704000e102a30004208f5e400340800b030070bc8050081344002208006650499e0801a08001e71e5ec48036,
  0x803457009644801e555d2800040a1790004a4a7314000c08014a1001174806a33f090009e0802fed00b2dc8028080013301038c80aa08008bf0048b083ea34464403420805f5700cae8801c080281308c5e0802a0800d1f141444806027450c00a413ae04005a09b8d00072ab34c4000408028670266f4801410d80c009408002e701c23c804e66b6b800068955cc004208008db041f28803614f55c00360259b000660800ddb389fdc800c043aac00480a6044002408003b909531c802a0800101dc3680808c080006b080017506b3a90012080152509851c807c06e274006c080004704eb94841c6ef344016c053e5c013802970c003e30e4e8004e0c86a4000c0801085012e2480240805b25000dcc80048b076400b61cf2980004100001f080009d0ea001000608091bb000fcc80cc06837c000208002cf058d1880360809e2d00ca54806a,
  0x801db70490488078080071f0041c8805e0801bef0548f4809603e5b0024208165c70002ec80d80805723002924802208036e90007c8808401e030002401cae8000e08085eb00d274801e080003b4d063080f4099668d00001881562bc53c002608002590e7d908042087295300005c802e0c61b000540809b95000c7880c81ed47801480800989015918802001bfc8004c080151715c93080cc3b284800502437d800ae080021d01bb9c80520800119160878803608001333fa974805601a86001fc0801fff025128805010f4a8002a080096b00bdc4810e01b2d80034094b900140093d3f90000108258037f40019248ba2c002208006490670f8801e03036c006608000df050910802a127fa4001a0814d310029a88052104f64002a08000531ff230806c08000ef0abd3880960803275047ff4801408000610e980480280800dd33f6114801445946c00580808a2300702c8074,
  0x2b450000613f63c0052080006d1245c080620801b910047a4802801e6cc004a08a665b000068804e080d17d0002a4802e03cde0003808d14c100007080060802b1301d18c8022082cbf30003608038080051b0037f080820802047003f8480da04e7b800dc08015c100108081800808df7008b8080980c50b000f402d3180234080aba7000c00844a08001a301098c806e080116900bd1080460844d8900003c800e0800a6f0097a88006080a5e30051048018031454001211f2e800522c38a400380231a4001208047dd01b650805e08005fb005cdc803808032630005cc80c00804c15000ab4812a08000d30d6d70801808119e70019208002080df55000704801208299ad00006880240799700088080007102772080081645f00012082e5b90002e480285331e400080801d87011344819e046f90009c0863d5b0000e8823a22e07c000a0800161c41190803c024a38015e2d26b4002a,
  0x801b6b028e6080021fefec002a0a28d8004608001f705988c80c608031670014d0801a681b5c00840801e49008ee4823e04543803c88e9898001c08455d50002d080bc039b08002403a190000408000b508002a1019f990024065ee0000e8cde8c00ea080127d009e30821c0896ebd000038812c02e2e0002809142f500003080800811f7d0007d08040080a1350003f08006176b140012080286101cfe08018080004317b7d080600804291003f90801808005bf0c390080600801aad04f8c0801a38b2040040940f8c006e084d9e30000d0805e08457430004a4802a08013ed02d4208006048c240026026fa8002e052eb400ae08005a7004e3080741000097023ea8843608017cb0175bc820a2e306801b2080526100e05c8048082409d000064801c080089f37b9fc800c080195100c7748002080bdbb000b20804e08023450083cc802a0805c7500077080700802e6f00e31080360849cdb00015c801a,
  0x8003b349a730801e39cfb4000c08000ad09b2bc805008000ef029c84830a2a1fc8001a44cc3c00222d0ab0005a0800c5f006294801e080b0b10040e080780801ab9031050802c021748005805bc980360d96938004434f420005a047f14001c04158c000808088f30106fc8006080006b08000a30260190072080044f08005f30034dd002e08041210019388056080b37700274c80540800bb7015aac802e0881e5d00007880b6214dfc00a667ddf00054080004f2cf4a8803c06fd50001a01e59c001e4fed60004003f060000208023510242b4807e08001370380e0825c0800a1303f58882a2035eac0180080ab89005bdc806a0800be9076050800e92de54015a2244c001ce0232bc00684411ac0006259838004608001f300812480029a1c38000c07ade0003a087eee3000054804234bfd8003e080079d002f6c802a140548001c,
  0x478bcc002402277c00081b73640078080111501825c803c02ff740042052d08001e081167d0006748012035c68001002563800500ac8d17000008805e0803847000684810e08afc150000c0836208977f300001c80040773dc0042136a70000c08015370019c88012080bf5d0001bc804a219f20015408003a9232b788380080645d000328800608f6540072bb9e980042082b54100016c809a0803a130003f0802c080fc95000908800c6d58200010038f4000261da88c002e49cff8001e08027c5007794801a0679580016022404000608008270023d080189cf840010406845800b447173001f20805aa900394481447351840004081192f00222c8018082ea9300024c801409a694002a080059501fc308082084504300006c8012027408003c080728f0007b0800808025cd113c808040080928d004200800608003c7051d748012,
  0x80025f0fcdf08046080127134236c806613de08008008858cd000028801e0817281000604800a0d0bd800300bf6e800200808f99000398802208099cd008bd4800808021af0ff914831c0800abd003f2480ec08ab3230000d4812a0308700012087080d00003c806209d55e5000008800408002d702fe808096080319f050b44806608003b901cd5880800800463320f48804222720400de042ab800ca01be6400d408040f9000494802408023f907158480400804973001bfc800e0e6c1800a2aedb5c000a0801307009330803c0f0f7800120800e2704ed74803e080654d0025a8802a0800af108c05c80ac08075d100c1ec81b608051f5006c6082cc0806ceb0004a8800c080015b0289108070080011908002b301c95100d40808ff900546880401aaee8002a080191b03816c8018080569b00138c804ed95b88000804a768003c089bc00256813ec40060200d24009e0800d2d003838803c0800a39001e208052,
  0x80033700a1c8801625f1940006080006d03840080480809f370001b080066b44ec000e0800851005a98805208023e300228c81700b4c04000a080292107545080320800b150a9ae481061a4e4000361833cc0024a1058c00ae295d70001e08012df2a0b648068605f5c015c04dfe40432080decd003008800408006bb320100802a0802fd1012b4c80200800b57390b6c80ba0801645005df88028080163d00388880020800d55004754802a0800a6f304b10801c07d118003004cb4800180801633002dd88008081f66d000118807250d53c000a08003370235808024080015d00c738809808e58d900005880fc024f70002808007cd0165c080a827bb50001a0371740478080017b080083f00c38500560803259003b20802e08868c300009c817c07f81c006c1a153c001005f5bc005415cce4001a0fc81800100800acf00b77880420875f4300003c803075528c0002,
  0x48054001a08003d70177c8804e59317c001606e28000080817419000110807caf2b28007e08053fb00603c803e0800359019f00804608041bd0006548002027c500066080109301060c807804d81c025e08001610800301025aa9002a6a2d1c00a60802cff01edc880541fb75002420800aa901b0bc81da08c1f802ca080166f000e548006085d9c50000f8804608052e500e1cc8036080048b00c5a0801e080e6110047c4800e08016a9001a98800a049164002a0804771009c608024100008393091880661d4c9c0042080094f001cc88042080135d08b47c801208008f90b96a0804e081234d0041dc800c080b629003e4c803208016d3001678800a0845f7f0001ec803008002ab014154801408d368d000014803a29896800420977053000024800802571400ee0817f5f000528801e0803ca701683c80660801f75048b40805008c8a0000c5540c800061c02dc004e2e9ae0002e0c23040026,
  0x36d0801340800dc94e5bf08022080169f004fd4802a08028c1007728801e0800b230029ac802c047dbc001608003c7006f18802c4c8a40011e137bbc071a080229f0006f0802408016ed025ae8802c080028d015fd0801e080f2930005cc805201d010003008005ab1ca370801a059b84006008004490eb99c800c0b1fd40010080008b1b73748036080002f08006110a0a59001a0800ddb00b90c801e08034190021588006080cef500068c804e08008bf0097c080120800f31007904801e0de260007c08004090416e8803608003fd3c4f44802c06e3ec001e080b6570023f880060b9a7401501bce8c0082080624b000c7881d402c7f002d63126fc03cc08000a3019e24811a35b0c8001230735c000208043930021508096080041b02d9a48052082f1c1000060801a0800eb70016e48022080040f080079f006229002408003b309e8e08008804e500018112b20000604e86c000a08005770423008042,
  0x80ceb70009888016080115f00cc6c801e05205002900800b2901729080fa08001070156cc80cc029f6401820800cbb0048a0805eca491c002a02e6500014080580f027b18808808730f300007880080814ccf002c48807808186cb0003b880420c3c04004208051e300311080400800ddb043050800658668c008c26d19402100c9afa10000048028080138735544c80020816b170000c8800a0802351007314804808000b30908f480a8080993d00189c804ac80590024c1dea1803960815a5700017c80ca0890a4f000048802aa382f40008abed7400161fcf080024080000d080006117afc1003008005ad4520a0800672ec94004e087db330001088014080e00500301080100801093417c908038080489b000380801034986000b608029bf0007048010021edc007259235000b0080112d2c5df080042dd788005c08013910cbab08046085b1b300011480060f5208001e41be3c00d2,
  0x800b990033a0801c081bb090000a8809c860190006e08006f700496480c40800a6100318c80440806b590004fc814a55043000760801d230176c4808608012410035a8805e0804bad0046d480f00800f43096b4c803608001b1530850825408003b9a5a0b881a801b9a800128ce7f400d208007c32e4cd080320802fdd02112480700800a7b0061d48044080101f0081ec804e08212150002988070080035f0640c880b40804f3f000f00823c0946339000038803c080fe030001f0802a0c3aac004608016b5000ab080380801d75021ac0801e01e6a400127776a000180808af50003b08084080082903be18800608010c1180bb4809a0d7da80024080d6c30023a0805a324ccc002a08033eb027708804208001c100a7ac801e080042d0793c880240cfcf00038080102b44c32085084323f0002c080429d0004b880240258d0002808005030141608006089c92500009c805008050d501290480180925bb7000034800408018fd012dbc8062,
  0x8347e4002a0a0060002a085ed2700023c81080800e750101fc80060ebfd00082080020904e3b48012dc4bf800083f3e7800b22738f4011c084bbd500011c82fa080585d0044688004080035531a8e0807a080598900035c80488023e4002e190ec000741f5d28005a61708c0010080016100f4748012080283d00f3608036080092b004224806c080021d3daacc802a08056ff0018a880de0f2d0c00ae08008ad28827081740805d410027d881fe080261501926c80ea080009d02218880e40382b00002081210f0010e4803602e840002a08b9ca5000014807c080042d00453c8092082ebd700041080e808002839c9900814608145ed00013c802403eec40024080025101f93c8066100bc8001c33162000260fdedc0036cacb08000608000832b20748018b2b62c017401d20c009a08016a9000bd080022bae6c001c70cfd4000c029bbc000e,
  0x801e01001270802a36dbf4006c319a84010201b34001da2de26c0138080086905c2b4825e02062003000805ca700182080040337c8005001d348000c080077308c620805ea41d140006083761b0001088018253c680006537f9c00060801615000ff080320801ef7004ccc8018038ec4001c57bf1c000c0808927002b7480380800373044a5c8022080121d05491880b40de6f0004e080451300042c801e08027e30009488012094aac000e041fd8004008b9899000018801e03216c00900800f6703e25c8002081883b00009882f20801a4d1f085481281c4704006a080042d00375080801e9190002e080080f2dc984805a0801ad7004800801808009a30470708024037158001e67be4c009c0d032c00489deec4002408003b9035ea480aa49ca38000442f06000201f96a0013e4f6e2c01ea09df50018e,
  0x800d6901c284801a080326304268880065d549400160800e3b0074108024080065b242aa8800c183d50006808013450bc060801808283d50002508088ae09600072c1289400180800c410ecb8c80ce08015f7007e508046c1efcc00c0080041905ee8480080800281023ad48028084aa5f00009c8024025d94000806a51c002e0801e0b01f7d0800c27fee800020805a2f0003dc80961a77580136080017b07617c825e0226e001e069e520029a08108eb004b84801a1834b800460801e07003e1c808091069c002408011c3000ddc803c10be0c00a80b94dc002ea764c0000c0629580002866cb4000c06baa400306204f4004208005ab039758809a08027950253d4800805ca94002a08058a3010c308064080392900f9a880de5f93f4004a08009ad0f7d388016133d64001201d4d8000e0c62bc00420e4d28000c,
  0x811c770042bc8010080003b40914c80c619fd58014608010b10c382c8094092a6c005008015412d2b94801c080062f8b55c4808008061570070cc805a09e07800c40ef1300072080013308fb5c800e08004bd004f90801c0800fd9006e288020080546d00fda880160802b8d01f92c80322879d8006a02d21c00f20b8a5001d80802fdd01f8c080e6021884004c08014992ed2a480bc0903f4001e4feba80016080090723ec2c8170080151f0029848072be2c98001c080e5070007808048020130000c0fbf2800080800647045f2880122025c400ac080485b000ad4803c081a02f00093c80420800047ab4bf08018081c09f001b6080560800c5f0094e481780804705009bf4810a0800f5302189080182764400562080bd1900a284803c080004908652c806e084bd87000038803c080044500583080285728e0000208026590146bc80600801391393dfc801c021ccc00020807d3300b0e080b2,
  0x80040705f20480180803b9f0004fc80280800de7055b8480420816057001110806008061b500087080140800859006f6880404e3be8003c0a2630001a557a1c00040800b9900282c8120080119b0de26481500c4d1c00ae08008bf019e48806e08004c102b8dc802a08a8b6b0000b880820777b4003204ef800028213c30000e89290400603e8f4c00ee1e04980074907ff00042726c5c016801cb0400a60800b5d0ee6b0815e080ab0b0001548220077ae4002608009050198f88048d407f800040c1290005ab1c32400140804f190026cc801808001250800167215add004614b3f8008c08722a10001a081982264b000b43b9c78005808176d70020e8802c083de3d000040803408557330000a8800608102400843edcfc0032cbfaa0006611749403820530d0000c0800053080052f070cc900261e4a0c001c0a107c0068,
  0x806e9501f5448006873490006a1000017080001f192abd003e2b61c000342089f800123c84fc00b60bba48001808051a700069880540b3c500024304d68005403280001fc08007cf005f28826032591800660803379014e4c8070046e6c00420800c0710ed68800608005e7011f04804a145a1803720913f770000148130a7e62c00060848280014080006b14410080661992dc000c0802803000a248004080064d0038ac80c204c190001e02e0fc00161767d8005444f8800038080150b007a90806408d3480024080005308001750546010008080a6ff00af7080700809739000690802a08005dbd45c1480381ec8cc00ac49fdf40084052cd40038cbc46400f608004cf00ff7085f40335780036080431f0453dc802890ad340008cea6bc000a0521e80108053a18001e08000ef0667d4804e080123101026080b6,
  0x8000bf0239808010080008b068be08074465a28001eca8d340012074d58003604250c0034047fac003c080017b012504806c03b4b4005a02a3c000206fdf00007818c910011e08006850146f48012080007f6b1d50807ac3ca1c008a05b80800b808000fb0409688188080111526f85881a40820429000ca08256080016708002f901a37d02220bf7300024080300d002358801208003550c4a6480441cceec005a025dc800340802f5700b520801208002e3b550cc80320627c800781bfc38000c03f670000603149c00040b8d640056130af000160800ae708ddec80020801d7b00926080303800002755bc0c10602597401ce17197803f60800ae500e67c80540800161177dec801204e2a0000e0bbc66500000480d2081ee0003008109d500058080160801e7109a974801410ec340072080113901301880183b40c8007e,
  0x71041c00dc08008bd23f58c80300804bcb02d59480660541c80014a87fa0001608699cd0000e4801e0808c890003a880140803a1500b5f0801c08038330007f8800811e498004808041ab011918801e08037f3005d3480340b691c0002032030001e0803749006dac839608002a5080035500b5d902b20812a01002ac4826a03fc50001c08001e70cb4d880500800cc7103748803c08045a30159e0802a08002690100f4803408000ad0b789480600803b9b023a84804207cfe000aea06524000c2ff97c004e03fc9000361673dc0042100001709c4e0802408000c14f51f880320816ba90008a48018081fdf30000bc802a08001f301a59080a208011c506e984801c0800161046f8c80440802ed3001b5c80040800061094fbc801208006f70021c0808c79e208001608002515d6fe48042082df8b0000a880fc080007f03e58080021b48ac02920801e4d00214885040c4530002408079ff0027d8803208001cf03d5a48012,
  0x8217b7000584801808080d700aff4807e080592100221880f0083429b0006888072080a18d001ccc8036080022d0097a881021af55401201fd4640064080c6230006b48060c3531c0042080472f0016f88012834bac00180800577009fcc803e0269d8027c0814cc9000dc0817415f95803ae29870c00103d5fcc002a17a528000c0851d0000608008052c3e2c8054080009d080015d1598050024080120d00990c800811596c0042ae1d600058080001d1f50f080300801a7b04a5b080660817423001b3c800608000d30195d8803c0bd3000014d8dd48005e02ef4400d4080d8ad00223c807208001d30e5190801608107c3000d5c80129084c0000e4b48a4000a119850005a77b2cc0048084405900050480500c00ac01b6d65340024a0801733003cfc803c080ce2f00582c847a08017a501ee40806c080161b05e4b8801a02e0640036297c98004e,
  0x3bd0e400126b19c0003e080004f08001c140504d0096080103d005258802a0478cc008e2529a8001a01cb74003608002e704aeb880401ce0d800068584a4013a36158803300802ccb002618804ca67bb0002c1ef2780004263f10004807fda00014302ca800b40823a430009b0807808015cd06f9a0823e057a2c0224080d49300073c802403a3fc005e080043f0058c88006080051100398480480804255026fac80480c741c0020080a5a3002cd480308d9db40016a5d4a001680808a6d003ff080782e9fe0000e080002b08004eb0c359d004608195130001f8802a08018eb04a8bc8020080e3e1006cc480b208001df0ceb8081a408023f90e8c3881ec156ae00044080032b0b187880ea0807d5900109c801e0803ec3012758803c057f50002e0801d41107cdc801208032f9002250800208000fb033d4c8028080441703e97c800208a7551000088800c030fe00096,
  0x8115f10023fc801cbe7eec00500801a89032224800608079cf0044d881b4080013d0e39a0802608009d98fc14c801eafce38002e08412910003b4805a40c3080036080ae2b0037ec803e4046e0006a08072fd007ecc812e19fd9000701d56b0001a08000e908005bf020b35000c080016f01715c800a08003c70073b0802a080597b00186c80d2d50f78001802593800c208005090f8a2c81a208073610003c080da08003fb010264803c5cbd0c002a048bc0001e097cfc003a08000e301b45080140800313116b1883ae0807ed300071c8082080035900c91880368e6a9400240802507101634801412b1dc005e081d07b001bf08036409a4c001e0804531006b28803e0909dd1000014804808df4a5000044800603dab00064080013d00d158800208001b105c4f480c608036590465b8807c2327a001f205141402100996ea700000c8066080006b080089f030571002027e81000120800151014c6c8064,
  0x80807700f298800a08006470f17f4800e0233a80006bb96fc0004a6e69c001a08af8df0000408060080031d01e280801c846af800cc080062303d7d080140813a03001eb8800c3ef890003608010b100286c800c08001a32d23b48066061820002a0805e9f000fa4803608010f1017d20816c080092b08641882f608c83400120a1258009603625c000402d7ec001e08003e500d0688024080043f0303c0809208180af000ac4802e080005308009c7030fc10012080152b002514802a08061570209b8806e081199b001414803008599c900029c800c7ca074002a0801faf024da0801e12769c00a612e9e800ce0801d35003d9c827025af2c014a08004d5022238802e492aa400d808005d108005f3002b5d002a0a8618014c09ef9f50000108166069984005a05d870006c080006b0245b8807272e604002408000d354f7a481620800779042b88801a0803cc700ad5c800c080e84f0016548048,
  0x800a7f443d60803c0811791000708800c080473900aad080500800257026f30803008032a700055083180409a000160801ab101bad4803c3d55640054080052901ad0c800e088668d0000f8800a08455e10001ec807e080325d004c98800e4b6a6c00a008000c5154d94803c5685cc003208006850117508010080006502c550802a08055970030fc800822015c002821201c00b40817ec30002ac80cc0802753031014802408013ff00225c802c1511740052082d52900010880140de4f0004e0852d0b00004480600820ed90015dc8034510c8400660800a1f00cae081f29f3c240366080015d0fe970800817aaa0001608000893198cc803e0800ae5a082f88066082bc570009a4800608007c3004e208016080094f0f932480568931f80072080044901b13c80c652898800ac080071f0042008212c0ca6400a005d8ac00080801c2b1f18b48072080020b00bc38804035bcf8002c08034f1002b30800c,
  0x10acc40024080016718aaf480540ec274002c0815d1b00244c82049a5ab400340800aa9142134803c085c9e900003c80868e83b800e21310dc0036080243d003948817008065ad000868854408051f7001860804a0c4034000631a240001e08111bf00042480300806f4d0007048004081c7b100039c802a1d95c800380800779114608802208001df05d1a4803008000ef01c2cc80329be3100184080001f08000e936a129007a01c8ec00a0080017b01c1f4803e0812701001208800a38643c001a23a730001c050c88003603f5dc008a140f28019a08007f719524480ea02bab001a4071378008203f90c000807627400100b414400ba0f5160001a0803325003f5c802803537c00500806aa300076c80fc024b54001039a19400ae6bf6b80038086cd803180800ffb0064788028117fd8001e1c2bf4001e,
  0x25fb4007c08001990097d480080800301718cac805810029c07f208002230120f080020703ac000a0804d83019518800e085253100004c801e08614030001a08070080028101a040800c0802e030063788080164c9800ee08017cb002bbc8032086bf2300009880060807b1700023c800616bc500058080a1e30002a0802008008bf01cde080400805281003120804a08c0bc00180c60740010080042d3b033480020800371255ff8801c080244d004bc08002080010d7d7b5c8016081d9450000908020059050000a08001d3056d54800602535000681cb7a000580800ffd001110806619b51c036208021dd0ac3a080d608016692d03cc807402989c004e080010112f9508024080f59900213883a808107690013d8801c277f20005a080121f00942c801a0800511813db8800a361e0c0018080002b0d635c801a0806cf50010c0803008206470001a0803c0803bb70210b880340cde0000e00802b9900a5408046,
  0x8004430390d88006020db4006c08000fb147dd48060451254001a0dfa20007225ab7c005a08003292cf9a8805802f598033208000711ce1fc802839222c019430c0d40108080238f000ed480f00802513000e848016080158f00e6a0804408007db18beb8800614ae3c00301a427400a8800d0400d60feeb0003c176748002c080de7d0002e08010080c9b500150080124fa1e40030029e8c001e7209c0001208174e50005c480420516d800da080092b001c64833404dde4005008001a513d7f4806a08068b10012a883980812739000188807008002bd013128800c061c20003e08790cd00007480640800ceb03b7b4806c080902300faa480240f7104001416951400d6080085d082c9880ba991bfc00480808c0b00cf6c800e080109105b468801e080570100151c80120876c07000158803001a79800460894f8b0000b480020591080006,
  0x8d45730000548048085cf29000114803c08128d700107480240802b5500227480681c390400301c6a5c001002061c062608002cf0b55a0802802223000560bf30e90000048028080018d01b72c807a0803c5300f0a08058080091d09b97080360800d2b208ecc804e08000e508006b90163c9001e0772a4008644aee0000602c614014a0801231024e0080400f4c8000120800ae5049dc4801e0801c8d02a1e0803e26b864007208051b9020ec0800603d22c0046038058000e0b79f40022042588001279c764000c08046430023c4808a8744e8002a08653f500008480ba08002bd2920b080c008007f701ce3082ca0eabac000e08016db00fb8080be0807c19005544827c0f9e4c019408028df0020748006080138103a05880b4080023901a470801c07d628001e0800fe901641c8170080047f007094807602f610002008005d5d7acd080540de398001808011692b44c88010,
  0x80105100439880427674cc00c80800b29c0a00c802208025cd0019e080900800233b03d00800808a7345000050805203a47c001a3ced8800180e7a7800120a08ac0012080148d00fc208040066660001e080033b0b68a4801a03af1000160801ec702bb24802008054eb0056b480160803307000cd880a40e5b7000180800d03008120847207f74c00c8080469d003b748186202420023808012c1002190802480b9f8006c0800115048ed080142db1280016086f3070000fc800e08012af011560804c08013ff05bb48806803c3f800a0ade338002c080201d000ca0804262c584000a093394b000018801e0816493000ad4800608025ab07cd40801408002ef005f1880363aa0bc00240805c2901823c80360d03e8005e6c70bc00da08ae08004e2756ec003c0800829038c6c80780801d89015b2c804c0204b401d60d8d40003608014210019048004,
  0x801867074ffc80a606bdf000621a5c1c00c00281cc004e5536700072ac7884020435c0e400841f6184001c8c35a4005408012af077e2c801208003a10502f8808a0807267002394803c08142370000e480360802d4d01fd40801a01ad1c00640851d9d00024c85ca55311000020ffaf4003a0801d0908a408806c0800815d6f0e0801a082e2c00461d17e0000e0cf20c002208003b303aa408020080085f100a80806a0800a75546564802a0800abd09151880480802e9708920880c8074a38005808002410a3008816825de6800381caf78004c09fb10006208001cf0097fc80c60498e0006cb413a800be05e8cc00060800ed105d000804a02585c0178037c5c055a04acd800120812f310014e480100aeb94000c08001c900da34801e080da2300735080320818bad0001cc80a0096474003c01c41c004e,
  0x85b0a50000f0804e1b30cc00203d42940012080221b0082708004032bf800380bae98002202dccc0012080010d0800199028f51003608050e30081cc80684b9b2c001e0fa0d8001e0474ac002208006d3032fe8804e08004fd777a2c8030080169f00a7c4807e0800a3100558080380801357040b5080d00800bcf0151b080380a4000046808007c3026a5081ea0802ab9003654804e0803b210021c0817610abc401de0f76f8003e080263b0010dc803a0356b8003008001a5008ef8801e026d54003208000d32ce40880180ae3d3b000008805411ce1000220878be100006c80022cad78002873e0a8002c2824a0000c080006516a698800c075d300010080303b0027f0802a0805a1301eec4804409ba7db00001c805201b21000f27d371c001c2532e4001208375830005d081e608311e90007d482660804f6700c748807e036f7c000a080045d447c7880e6,
  0x453b800c40888f00042ad32ec004e080008b08005d101e811005c0802b97015ae8803a498da4005008118c7000784801e03e398001e0decac000ab80b48003c08004930ab3c0800809ae7000c00950900010352a1000327f6ae4006601ebe001981af3f0046c098e680066080003d08000c7136a1d002a08408a10000a8801aa42c84004810000b51c7d0481c20800305009b3080dc08008210b7fd8805608095b900baec804608003370b6700801a08013c302ef1c803a35872800020800e59015454800a1b84c0007e080067f9a5aec80200801253018f5c806c08097c30001cc80160804ccd00360080069386c4001e080103d1053a8800608002573cad6480da859bf8004c0bc460004a0801a930314bc802408009d9013c0c8126345bd801a2080806500029480860c797800060800883341d7c877a0a5a07d000008801c0b8ad000020804297001a5c802e,
  0x2c358004820560801be080c395000cac8006080a8c100923080f60802e97013d44838e153fd800320822b470008fc803aae5cd0001884630001020800e6b00567c800e080ca37002fe0803a02094c002418fe940038080124107f5d4801208008e1004990801c080006d0705a8802609fb9c00be0801613017910813879a5e0007205ed7c02420813adb001138819808009050057f8805e080af4f0002f480263cc980002e08010f3001b3c801a099b317000010802201fe54001e080fde50060f0803c1311a8001e080378d00d20c8002080074f00eb28801803c5d80022361b6c001a02d6b0018a08019db002f04805c0940b8d00001480760802db307222880488620680068055dd80090080010131c048817e10ebf4002a90dfc8006c08000fb0a965084be16d0cc001008011390497dc802a7986c0006e0b884c0024057d540072,
  0x8004e10039d0801c08075d100523880360865fbf000114800208000c1080040f0402c900060803f4103fa0c803610b6b0003a0824cc10002ac80380fcb3c002a0a8fe8002a27e4c4000c08002831f771c811245eda800501be0d800960feb7c00180800815336f04820a87d1f8026208000c1b37c9c805a0967e0008c0c7c4801ae1518e40170082218d000e0c8060488dbc00880801fa5000ef480420800d0133b4188014c75650002a08007cd002e1c8016080628d0059708006080254f0848dc800807888c000a05d1e000200800337145820807808002e70945708046019f140012d8abc0002408004c1082998801208003fda04a6c802a08000e9023b808198080b71d00039080500727d0002e080bcab00015c80fe080005303a5f8801208007794296f4800a06a0e0002008019311da46080a8080009d08001bb0eba51012a08020470ec10c811c10d794004868567c00a6,
  0x80115f3646ec8014080007f172b2cc0de06e3600034a585c80054445cb00066026b740048086078100018c801e0800f6b0041e880200801bd9000958808853b038004a2d0404011e0801fb50cb4a8806e080364d00166c861c21a134000e087142300006880480f3548001e080011909f1b480340800935003564801405962c00580816af900029480440849af500004c805a0800bcb004ee0801008de4000720800fa102ad74801408113bd000554802808344f3000354801a0802d610483b0809a0802eeb03da64802a080017f065b08808c0a0c30004e02d7f4005e0800259017b088012024edc00a2021870006008045d9022b908038088634500002080280801813002b5080566eda8400720a454000a00801f0d104b8083603a08c0031803c4b0004804890000080830869000730800408b008004a0341cc00060bf078001224f934008a,
  0x8025cf0021c08036041a0c005073964c0040080100303bbd4800c251afc003e1e0760006c08003d1058868800a0800f4701a61c804a0462a0000a0580bc001e0c4fb0007e1cda54008c02b444001633b79000061c617c005a0807859002af080423534cc000e08005d10211d08010080036d0310508042080a9df0033cc818e198fd0000a38484c00380807d450004b48022080007f080011902bc990158094298035474e270022e08019cf0a246c81c2178f1000127a3bf40004081cb0700027c8012326ca0007e02145c003208001e70800301028ac10006135e6c000a1361a0001a05bb1c000a0804f6300034880300805a7f0035b8802408000a313b3f0801208009fd00563480500803ec300119c805808027a700d764808ad4ae580060080002b17ff288014080269f001640800a059604002409278400ae0826f330007c88042,
  0x80775d001128805008149e1002df8805809af9470000188006080187703c9cc801e08002a519b060801e080148d00423c800e0801da703795880240a54400006080096b003f14805a080008308000c5027b81003a08003370b616c802a0b332800360863dc000608009d90b97c080321a7d0c000608074e1000b90813008016090671d0817008686cf00013083829180fc026008016d9003664802a0b16980054027350005833cc60002413ace8000e0821d40016080441700585080303f98d0009e0801d35009ac480180801c2d01748c8076080010d080032b0273d9006c069f0000120801d75001f4480b608982c700005080364875ac009020956c004008013ed00dc5c80123942c00008108e3000460804c0f00131480aa236c3000d60800e4b4cf85483a408005ad00a2ac819804f9b402285fc2ac0022d1c0280020080075546566880dc080092bd6c0e080aa08000ef605a048046,
  0x881e1500009c800c080011b01a814801225a7f0000602e17c005c0803bcb00466480220814347000198801e2779ec00063f1740006c0802db5060be8802a082c3090000b4809e02309800de06746c019e08000a70800101423b21006a080b105000924804e0a76d0000602520c0038407b94008289d87000f0080bc45003390818e03a63c00965fa8d8005208054a900111c8044088e22500011c8022036d38010408061870085f0801608000950e124c800e0222c800100804d65002388802408008c31618e0806c19f03800ba2bf7ac001a0e13200066081cb49001354803408016eb1e2c04844608000e308000e508d2610028080003b554d908074080028100ffe8804e052f6401181be8bc005c0802263024adc809c19894400760804285011e80808c0839b630000b880f4080135709a980805c05a41800040800265013d40800c21d9c8000e080134500d13c800a,
  0x80018d0094a480ec080023b32d31c80060802a83004358806c0807d9f0025a0800a0833cd700053480aa01bfb8006608078e500ec54800408020b10e678480306212c40024031044001808091ed0019d4811601dce0006c1598f800540801b6b07c360801208007cf0054c4805208001bb02110881e2767c3c05e008134830009e48066080062b085818801208003590089f48048740bbc003e093f38001e08003f50496cc807ed375a0000642a6cc002e08001a500eda8802002f90800460e35ec007e08012731b4fb0806e0800fa701c8d4807208003e5165770803008001c90902908034080109d0067f8802006b348004c19299001e2080026b01acec8042a4bc280004080136d000c0080149fc66800300815ae700093880906fde28018c037dc0009608013f3000b54800c08006add4d21480161b29d0008a4d712c003008007575696f480360800223250830c012,
  0x80abfd005bb4858e0501e00054080325d005128805e08001df0574148066080000b08000531d9bb1005a1cf23c00ae0800287157aa08006132dec003088896c007a08001b102d8c080340829dd100022880084b345800be159654000808ad18500007c8006080682d0008f08054151a98000608017b9001dcc802225d5f8002c080263b000e2080460902dc03c008007ed3657b4803c083a5050005c480120800061088518813808005ad008658803c8d6ff0007e08a6d5d000054805008008e100f68c8024080013d035e7c80880800ab5001be480d20801499012a98835a080e7530038ac80320803afd0194e0800c080153700e3a880780c3e38001e3ec36c000c08002ab080033b008a65000c0819d050006d480120801dc5000e68801c080946900159080266af5d40024082594900022c80ba08003290cc99880668e88bc001c4fccd4003e080b92f0005d8810e08739eb0000c48160080184d010aac80e00801cc913786c8028,
  0x58cb800242bd990003c080017f0a5788801008008ad00bb988024202290004e17742c005401ad0c0030080af75000744802a0800805055d58802a08038c5002004801e080014b08001d30d8949018c08006d343a49080803d4db000c48c9508001408000e508002d70345210004080008b080021d031ff9007e080175d024c5480300804b1f022c74800c6b847c02fc2fec040046080262704b2a08258597c90009008004e10067b080f00c2310015e08072fd001b8c800c081008d0003648042080068300e6788070021d9800bc483140001e0802c81000884807805d0ac003a93aaa0000603042c00a4080045d0070dc803c04762c005e01dc580012088dc1900012c800e080039700f8f88006129364001608035a103006080069f06e400a20806bbd000a50800e080028301801480be08093b300184881da03e4e4004a586fd0004891eca000101c58400062,
  0x80e819001bd8800e087eccd00013c80060a35800156b9594c00e8080025f008fdc818c0801343015f2485e204aa48004216da3c006608001cf21c828802408002d72b38f0806e0810c330000ec801602dac8000e08013270033ec806a08007b500afc8803e08043b500714480120800493049c288064025710000e0871ac00280803c290014ac806208000897df200809c082473d000308800c0800abd95bff080300a1d70002a0814ad30000dc8040272b2c0062bd6548005206e90400f01b40ec001a2d500000300996a0007c080007108001077716d900020805c51001abc807e080033700db8883903453e803c0080f859000188802a082012b00028481fe19f508000406e4f0001416c598004608000b30800233034345000e08e6333000020802e08065b90051fc802408001c9c21c3c805a08008bf00f198804a08004bdb9c9e4802e080015d0680e8800608000590ba05480140902a40066,
  0x8000c508001af0659010048080083f0025f0800618a19c0018080cdbb00145480120888b000540220a8002e080025118315c801203cc7800b608029e9001c8484540801fb500f11481380846f7500003c8008081986500130c8016139098000e1eac54001e0cbcb0003a08000254e12e48008249fdc006c08000b50376c481e40d9a6400b4095694001a1cc6f0004c0801b41029538806e08faf400060800779022ab08028a7184000140e61b8001208008c30445dc800c8da7fc004008c4aa1000024808a08040f9001698800c08056b1002f708060080052f1c9530829c0849980306020a7c002a080dbcb000a48804c080073709c540803c7edf3800020502fc004608abd13000018800c6bee600050101d8000280f3510004208008270060cc8026054fe0006a2d2fc40006080260b004380801402b4a800400567180018,
  0x14fdcc0008080119b0baa648012080011900cda080a00800f43001c20800e0800821180604822e080177b008498805a0800425cacc3480f00805cc9001e74814a08ae3050000808088082e25b00009080e0080521902a6d0801006b4f00018979560000c07c48801be081624f000eec82989817d40018926844000e03541000300802923000d7080727f1194006c10d7c4002805f61c001e92b548000c261bd000180800a7b078060802c0800853007228803a08012df088af4804808016e1170c948242aa9d80001c080108705aeb880b002b14800047972e0003808001a508006a1010d31003672c1f40010362eec00ea0864dc9000150803808002814f86a080dc118e7802b209bd6c031e08234b30000a8804294e6cc005a07e750002c030f68000a080759d002664800c08001f309e544800821334400600800a8510ada480ca08001df01d6288014,
  0x84aa6b0003b8801e08005c90a5c8c8024c18964004808001f3014ccc817e0800175080043f00e98901e619134c020c086e9d1000044810c097a29300000c803e023440005a199c9400940b178c01b60800599998b08802c814ee000062139140012080023b0638f08108080145900f62080100800fa3006e40802c080cd150063e88010084056d000138802a0800e3b01c7dc806c2ff5740002353e28013e08015d7025e7480c42691e4001a10000613053e0804022dbe000ce5d9db401724723e0000e03321403700800509153fcc8126068598000253bccc00707d88b40078a9c86c008c08002e30acdfc802a08094c30049b880120817d1900043c803406c6cc00305fb97400420a0cc8021e080997d00035c816008eb99f000054805608008dd0095c0800408016d3000b5880b40f0e700006080154300e34c802429a9cc008008176930008248034,
  0xc3740021a13bc6c01561054e00006a20fb400480822d6b00012c80200292dc002a08040b100065082860800a7b001c5c82660b055800100808eaf00f1688084080031d0eead0803201fdd400122826e8003a0800fd10bd0b480840802719000b04802c080100f00e26c802408007e1b490ec80780807c67009cf4801c1432ec003c08011d107e11480420800065080028702e639003810af180012c0a67c008837002c005608001b704a678801c1ed1a001fa18805c018a107178005408009f7005e508170080d1e3000550820203776400120805eaf000c48803e024d3c005808086410003cc8008080b0bf004e34803408010c103ac4482dc080069d0541a4809267c2f800300805fe70011c88004080283f031a40800208003a9007e4c801c1a92a400268610c8000a08032c9027bdc80a8080694f000234801e18a248009205c68c004e084b6710000688048,
  0x501b1c001408004930062d480040e58b4001a0234b000660805d1900ea44800a3e3c10006046869000200806a6900b590805808001a50107a0807208008152665d480ba08c07c30000188020080010d08001af0bb199002201fd340006088028d000078808684345400040803d33000774802008a9940070080004908000ef0ab385002608022e10f7508803008020510013a8802a71c4c4000c0e7c94003c0800e8f0c04e48030080a7b100ac9480660800649008768800a08c6d6f00006c827c084c5403540800b2344dfcc80620cbe7000c4080042d00fdf880120800d8b06e6ac8032479840003008006550137e08030080051b57f280800608003fb00be8481e00805453014d14813e0800f43003938815408000c1080010f1949110008081af69001180800a080c685005dfc803008003c7d2bc9480020809d550006b88072084824003cd2fbfc005e11dbd0000e495e84003c08125990009d4807e04f8a00090,
  0x5e7b00000a08058c001eb13210000e0b33cc00a20810a7500493082f4080015101f798801c080152b189150800c6f8bc8006208124750005e4801608007cd02c538801e03f69c00186e699400380800d3d00e9fc80120805e5702513880180801bd1028b9880dc080035f03f2408038093730067608005a78494448014080044f0fadec807803676400100802203077d9c8036080014b2aec40800c080e5cf004b488012080658f00093c80122464e000d202c13c00680877959000184807e08012bf3c95b080120ce5940010080025900d7ac80180800469105894803e08002e7006b808018080082304a2d0804e803564002e080121d4423c880720800029080003505daed003223f17000b208123bf00047480cc080f5db0002f4804a0811509000580800a082cb6f000054801a080025701563880040803373007e30803808000d3080010101a3c1003c080035f0e4068810203ce1400645a0e64075e0800745c5ee408016,
  0x3fa9fc0066080079d404bd8803c242b10000c51bd9801ce8ec534012a7215a8000c080149901c29084e0080036d0c98708098080c487000c20803a080004f0622a48032a566c8001c08016e124c9308050080871f0018b0804805cae0002a10c3b4008211d558002408004fd0111c080200801efd001880800608018e50321ec80660800445009218800408005d1bbf6e08006080565d00030c814a7d820000fc0800e9b0240d8805619e53c00e808002e706dc2c813413aa94002408073e700168482a60803d1b0013d08246390a24000a65b41000060800fa320187c80180512f400180800529080069d003e7d006608004eb0052f8801208004c10505bc80201893f4003c08001cf00d174804887397402bc399e94004e08029e30040388030447a98004a0805aa900c20c807022ce0c00300803f3700153c80380af544002226e290004284645c00e6,
  0x44f9a000720a2455b00000c815c0803fcd0325148008940b940042080050b4c2cb080220803ff10040d48038074ee400a8045eb4000c031aa4039c035b1c00340800287080030101467d000c08003711bf63c80245acdbc00660801583000e888008080189b024db8801e08d63ff0000448018080007f08004cd075ac5008e08001b1009e10808008005a7067e70804e0b61340030085ae400fc83307400660f03d0003017cff0000a05373c00122568d802827b456c01ec0801b6b19ceb4810e088067b00012080bc839848001c08003cb6d179080d414c288008405c8400094032a78008a0766a4015e08eb38005a105944000a080018508001cf074281009808058150037f08058080005308000a373bba1004a02e2dc000c4c069c001c04233c002608005cb0078508004540648000e1e16ac00280802f4b0175ec80f6088772d000030800e,
  0x551150006a454194001a080164f00f898801e08000d304d134803c0800f6b02ebbc802208217030003308018423b40001808001bb02bd70807408004cd0335f88040589608009208003b9422f6c80540d574c0088080d6ed000174801ea7bdd00084081aa11000258804a08001376de97c805403871c002a5b3d08005e09f8dc0074080059f01becc804608057d300e268800c0802077063a508024080183b001b7880960800ceb0013d48108081d50f00063c8260080024b05899481f603ea000062024284002208004550396a880120804bb500059481a6029f48001c08008f900a7708012080156506a2fc800e02fc30000a2855f400440800511002bdc80c6080010701d128812409c060003008000b304e840803c08137cf0001688020080094d01fd78801c621ab00044081c49500009880c4080078d1005c0816e033c84001e10fd880080146c080036080e1bb0002d4820e,
  0x8007eb0941b8802626249c00183ec6d400060800d8d06b2608016b79e640014410a4c000c32d16c004e797348004c0800035080015b986b810048080002b0f1b30803001df70005c04d1e8008e9393fc00300809f61002bd480620801fff0331b881120800b1b03b004817c080024100da8c809c0abd6c038a7bb1d0007e1f1e54011a0801337002c00800a049374004e08003291d8710803c0832e87000708805a080095f002544801e0802ce9003048800e3e0aa40022060d9800200db178003001aa980004045ae0003c5fd9d80030080033705e4e8800c0800f290012f0810208005090087b480024b78b80016080020b08003ad008f1d0024080024103609c80f8080004705eaa48246082b7ab00048883f00800581004dd8800a0810a330000fc80f00884ce300008480187032fc001a2890c0002a080999100aba48064175674000203a76000d8,
  0x3177000260801147061d3c80e4080023901a09c808e080059f02724080f0080016108004a3020b21001808004b1043830809e2be164005208005d55143b08050080ca9f000290802408fdb8001c080033506b730803e0801c27009ed480042c56a4002413f61400024e2ce0002808028f7002f10801283e5b400120435480032137bdc000647f038003a01f9d4054e080083300c7888102080224f0022fc80acbd9e94001208a0dc30000188086082a7b700055c803c039a4c005208015110f1da0808619f73c008808017330c8004801a2500d0007030195000320805b4901a9e4802886aec40012082ec6f000348806c08025f70008408002a8328400767ff650001433cc38001e18682400e208000470800119063b590006080346d025cec804e080047f00bd00826c080135d00a4a881500801ec1002c4883e290822c01ec080122b0bbfbc805a081779d000d988048,
  0x372b1400040849ea700027c80120802db300ea60802601fc1c002e0800b11008d4880e607cea4006a553188004e1000013080008bb4129d004a0aa968002ac76e1c005425a97400f4135aa40014082a575000bbc809c08135e50002ec80700fdf5c011a08001e70459f081a00800101050cb0801e081dc6f00019c847a08098bf001d208010080002f0800199092f4100960804b43002f94801429237c00580807c9300081c800e0b3da000e808487610001b081687e7e00002c0800e0901f8988036080fe9b00032c8048023d8c000a2a6018007e0806817006e64800e19bc80016c66c61800840800edb1822208054080108503322880682d734800221317cc003217008000ba07c3040106080207d001e0083740b36fcd00000880100802cdb0024188030046548002001ffb8005a080f4df0002e481541e60cc00a41d95640036082a2c5000428816c,
  0x717004000608009eb01e50080280800017080008354fab1003c23a348004e047a0c000c08103cd000ce480201319d4000a2f67300096388bcc00ec827cbc007c197c94066e0800d4f025d08802e080017f2ed2bc803008021dd00312c802408009430234b48002c780d0004608022ed06ed0c80c808030d701831c8052080c5470025508014038048003a03000c0138034efc002408000610333b4802cab1c84000c080089f0a72dc802e1cf110001e08007130041dc8002050590000684fd0400240f1894004c0800af10076d480780800653003f0c832c08210b50002b4802808048b90166748062786ba8000c08000b308001b70189510028083cdc700018080200856eed00004080180dff3002da0800bdd029e5c83620802ab9000e48801206a1540042c65d500006dc022c001008002cf076854805408013d90028d4803c0a23840012080000d080028134c981001a,
  0x806ff5000368800408002cfc78d208006080d97300225c800608450950000788072080020b57ca44805408886c7000054801e080285b00ae00800e6afb5c013814a8bc00060800c0b002eb8801c0824d0d000ed080020800419230b7c801c44651400b6080102502915881ce08000f108001b10700fd01960801b6b0063c0809808ca50012c08002690de4b8819e03cebc0268080014b01caac80980db00400420801b4f0b89d88018080335f0009b880dc08078530024f08060255c90002a0233340002140c68001008000671520288018a1c838001e11bf74001e080033b128df0801a0261d400104dd2c4001e0809c2b006de08024078e88002a0821cd100045c80746dd1dc01ec08072e30052e48282907dc000ca62570401d608009f5080d808004082d7cd0004c88032022924003c0807e41000cc480be0800095a32de0800202aa1c004e038980005e0801145050634805c,
  0xab172400040861bd30002348042052698005c081b4d90008e0804ca75d8801da08009f7036b1c80c6083a325000438805c080eb5b00367080340800d2100874884b80804f810031188304751ef000066f36b4005a402810003e07bd3400120800083057490800c03d118000607324c001e027eb000101a5e3000142dca1800040800ffb001020800201d3bc00281d5fec005008069d301d63c810e0815583000190804e0375c4002415c44c00580231b4009601ee7000301e8f700036a864ec001e18bdd8005462712001ec2d6018020608aed5b0000bc802808005bf0a1b2c8246080157d2e2de081ec032148004208013870c4adc800e08022390007b8808ed80114000e0c925000487d0320002a0207a4005a08000c508001f70366b9006a08001bb01cc5c80980f0064000408004a32438ac8032,
  0x2bf944001808015b5002f4c80084f4a74001e08000a302d220802a080571300653c80546a5bd4000408029e30048b4807e08000ef00efa0800e0801aa70025b4806c080038f0917bc811a0da068007608009d916ac4c801408001f302885c803a0800a6700bbb08066080127903e18480020800f95468760800a0374dc00120808eb10057a880080808413000658805e04692c003c0a06ec00c80800e2f0016f481ce080481300644884b6ad5804000c6ed7cc00340801fb50012b48038641a0400522c8188000c080011bdadde08092139e4400049bdc24004a08004cf4d626080220c11dc013806d4f4007e080026500d2f0804a2a0f74003c08005bf27ed34809048ac7c002a0855063000050801808000c105a5808010080007108004b10324610036083ea830000fc808a0907200002080150504505c80280801297001074801a08005c9005f78800a08000ef0800359027985003c4d88fc0014,
  0x5e268009608010f100d2dc80de080cca700193080482fe1c000060490fc00520866877000030804e02a0e400025441500034080098501e1c8804208009e3017304803c08022391037f4802ab61918003808041f9002638800a0bc184000c0804333002ea4803c08086cf003ffc808045af84006a087bd003aa03caf40232080ded70022f881fa0800eef00143c803a0306f000ea08021e505859c80920807b3700bdb8805e080010102577c808c0800059040f64802e0802573006fd880180801b651e80b8800c1c8b40000e11b834002a08006cd029090800408026270041e88044080115f003640803c02a63800420800dc901547c800417e8cc004408003d1007e2c8018081410d00025c804e080207d00b96880300832cb90000c881423c3bdc007473d98c004008ac8401f40358fc017e080009703ad88846a03a0040022209760009c0800acf0040f88006,
  0x9dec4002e08000650d77d880320b185c004c08003773fe04c80260800bc3019250806008037610005b08046077d3c000c08000890492b480140800ec30112c4801c0d74cc001e1f1e50000e3dee5c002408001e7107344804c15869401340ede0c0354075a8400301c81540366080ab9d007208801c080811d0030c0805a12c834015c080b5670033fc8078082fd590006248014080178d000ee4800c08013c300132480040801949002004803808001390441c4803a08064f1021798803e080183500f79480ac082126b0000e48002b66d200040100002f9f46e08078086af9900009080325391dc005e795150004e08008230deb34806806a774002e087258001804c4e80086154e14000a3fe658000608003f5008484804208000130d987880988c0ff80010080016f02209883f80265b800900800a990024f880b8080123105cf88806e51e74c02e2,
  0x8041110010208020080013d0acde0803a078e64000c026934001808013690017dc802c0803c0101e2ec8030db919c000a135768003c08002ef0079e0804e080049d1711748006080bdef00aea880240800db71628d0802c31416800420806157000334805e0692e8038a08001d311e5cc8018080013303b79c806e0819dab0008c8821064797803960800aed008c8c804608010f3000d2080180236100032080424300f6d4805e0806929000e70800e080317f00bf84800a08004a90071a08012080cd15002274803c081f55500012c801e08032ad000f78803608149d50002ac802ccc55b4002a080392f001630803c45b078004e06d99400963e86d0003c08032f9009278802808003131f91e880a208008bd00e9ac82285f214c005c024e5c0352080d3fd00529880c2041be401ba0802363002580808a08327d30002348066080001d08000b511fee100c2080738500905c8082080006708002cf02db8900440807d1d000770801e,
  0x3b2080024277a100020020210007609d014003c08028310078848006a78a40004e47cb5c001408002c001042a49400023746c80076080071f053244800c08004255506a4801e0515b80048c40ff8002615000400720802543000f5880f603f5fc005a080146f014ac88004080008b0becb08096035a54004e0804393004ed8808408168cb003060832608016bd00562c8096080771b000668801c08077d5002970805408056830019f8801243407c0032cfad00000a355944007261c7880008179e58000a0800641456dbc805c08514bb00002c801008002b301809c81ce4b507000320803d910004fc8006081a353000100804c08000950658c880300946d2f0000188030104208008ac6590400140807c7300ba4c8078080260f007ad4805205e5d8004a0802f2904cf6c810808e731100001c825e08011ef0039b881e602cf240106,
  0x3ca4f000240d3ec8001c111f30004a0821e89000d24801201fa6800040803d85003b70802616badc004c22f464000e080157d02551082aacfefdc01d0089234053e0805c39005a008036080002937a0f4800e1b8008000608019fd002614809a081b0dd00040880240800f5b017370801408030a902aa18800a08009ef11b614804a08296a7000260800c466ec800180801cb7001688801e08001670800a1f00a54d00400802f11001314806608016e5180510805a080265905e344805c080043f02e03480760914880036166efc0026080018500bb40809608010af15d69c801011be24001e0800377027018800c0800295007260805c080071f0037d880b20800abd00164480200801b3b0a271c878c081543f0002cc81b60804133004ac0801e08047c3000afc806408000ef039da4c0660800185080030500d1d1001a307dd4006c080181d1f04cc801603487800140804273001090800490a3680024042cc00084,
  0x803707005ce88006080fc6500276c803203b61800125c6e4c006c080682d000adc84bc034bec00420800ce56203f08022dca28c003001b77400840804c9902250c80b408074a700035480240800665003c24801e01e13800fc080ea2f0021c0800232a224000c58340c014407155400ba1111b8004e01a81c00f60ba3e0008408004eb005ca8800c08070f901e38080100bcee0001408d088002a0801a230ec1bc800a080003d12b01080960801051001c5c801e08013eb03dc9880020803af30107b4804c07e0e4002a0801e49040b7880de08037f1051fe48168718d9402e208002590ec838801e6e643c00680801a7d002df480640808c6f006bdc82c4080004f049cec8134080013d00bb9480641078a400020804a41017ca8800c087814b0000808004080011b0113588020080051b25f3288030089e37d0000988054094310006ad8aecc0024284f7c0032,
  0x80b8d5000168807aaf426c00ee6962e8019a08009fd00402484cc0af23c004a16b8a8000a081313b0015b480380571b400101d3e140006382ae800b60f6a9c002e080006d0af0e08018080033518c3f08198080075504bb40802c1918780060082083f00089880ae0801f7500881c801c10f23c0002080089f066af0805a0824b650002d4807c4f191c00ba0b5dd0001a31fe5c000c0e9ccc00f008c8797000034802a080080503b99080e2080017f02466c802a08036ad001ed880261034fc002243c818006c5438d000d481e3f8001020122804400800c9d064a488070080121d00bdd8815e08005a71d2f7c800c08eded700005c800a0800bcf059b2080500677c0001c080127302785882d808044d7000f68804008162d9000a08803c08001151c64a08020092d58500002080364c32d4005e080008b5e39f880064f542c001a8a5e880040,
  0x80065506ae00806602abc4002a080028d10f560800608011c50014dc801208029a7003f30809809628000280828caf000e10802c0800425029168813e36c94400ba0879573000158812c08007e100b8f086000800da3006cb08040080dcbd005a9080381394e000360818613000b148010284b440006080012508003770142f90014108a6000161bfc5400125ad4d00014080f9fd001108805e273f3c00120cfa680020367f78006a08583eb0001a480480815691002acc80240b61b4007e087ad2500006080240803607000528806c0ece800180162a80006e08000ad0192dc82bc08691c003808030670013f480b428cf24023a08f4a0004008052ab00bee0800c035aa8002408018b300e100802008268c1000a40807008000d306af20803214f2cc003c25cafc0004082ec8500015c8002279f9800220b85b40036971ce80074412820004c,
  0x77e84001215e9200036ac92dc00580801511009114809808029ab007c84804626aa0800b40800ce318552081c40800071d8ed28854c08003a10800653008d4101e0080003509a10080ac35197800300345a8002008127c9000608800c0801e6d01dad080400d2990001408004b106f2f8808408006859865c0801208021fb0141748010029ae40042080e54b000d9880860953b4000a01a808001ea36d7c008687a970000408028db005bc880a80800455058818807803f9a800020803feb016f04801608116fb001a288036080004704bc0c8128081198900218c82445dd2b405be0800c61005478805a093427b00000c8014085604d000124806404683c000e08eca8000401be1000327718cc00e808008690aaae4801a08002cf017638800c0800107115750801c08007db02c808800e89f54c005850f13c00260215c000280800de50107708044088576f0000f88034,
  0x80d5ef004eb8802456e0f000040801e2b0677b88056080e4310028dc801608004cf004e30802461b4680024080046313de20800e412e74003ca78714007e08001d30115708060080004308000b518b41100220803e4100162c803c113acc00781105a40056096b8ad00002880041602300014226298002408000fb012ac08004080001f0c5298800e0809e3b004ff4804c0800611002ebc827c04617c05a008004c70ea9fc8032080312d053a98801e080194900508c803409b5fe100000c802a244c50000e081809b00178c80240ba77c000408008530069fc8018080e833000d1480f80800347c21e74801808086170008cc80120806a8700065080600823bcd000250801e19e8840042a259b0000450bd5800061c2a7400140836e3f000074801804a884007e08152ff0002688042067d2c003a080135d2435d0801a08002dd05886480121df0c8001c77b6e0002c0a2d8670000088042,
  0x80031d104c70801a0bf7d8f00000480820800c910861d8812257cbe40036080425b009b38802a0aea24007008a51fd000024801e383208001e08043ed000594800c0808e63002394801a080205f02fd5080703251700078299d0000787c1f10007808006410052e0812e0802047000e548012080dc9f0075a0836c42b318023e081fce700096c80560eed2000700801f4b0189c0801e03ebd4000e080015d0657b8806408043af015ba0803808024170ad890805a0e700400d60f0ed000364a9d84000604ced800560805e450006a48046080013301bc60808c08001e70544e8805e08007610037448012080017f080018502278900620805c75023564807c080004f0569c4800e0802db30b04d0805e0801de100f86480200800d3f21dbf480d006ede400980252ac03060800b1b001e88854ca0f9a00010110940004e1f8a5c0048081714d0001a4803c0800e21012ad48054080133700372c806e,
  0x8ffdeb00001480480801ab11f4e6c804808417a700027480c405238c004a080334703d8e080b84c7b50002a0800e5900344480120800eb7002bc8800c080011b05e56080140800c071bf3c8808497c790000622318c003408092990053ac80025e5458003439b4f0001e0adb8c00540273b4016a09112e7000028809a08023f300a2b4801a080023b8a54d08004080110552d808801a0c0bfc000406f87c000e0cf6b0008208003d100abe480a402f2dc019803299c01c608001bb030348805a30d9bc0080080051700496c80ca08122ab004680816408005bf004ee882bc080006708008ad02b5c1001208000a3080015b01dba5003c08005ab004224808c14ff2c0066030ac0001c080032b080038f005749001a2664f40108080156b00250c8004080142100303c801a09fa1910000088054080bb4f0001a081fe0800d2b04ab4c80342b674c00ec080567103082c800c0813b2b00020c802a359c180004,
  0x29f538001408005d5006250801e390e5c00a856cf9c00840800679003ba4809a1d1cd8017c080251909cb90800c046028013e03617c0064080009508003f102369500cc498bc400da080038b006fb8805406f560001e1ab6b400be4162f80050080141b003a2880580741d8000c080013308001d3065941002c080044f004a9880520804193043224803c080247f03ac8c801e05ea1000501e1a90000a27e6c4003022b8c40254982b04003a09e3a0004408003ad115238815408002870375f083e0080d6a5004310801c085de23000078801425d9b000220801e0712a44c801220f6b8001e08005c932f46c809c0866040014080c03700211c80220801297001fc8801e08002692226fc815e08040eb000590800a05217c0044080021d08002f5017c3d005a0808c39005c8080960800d554b35d4801c05fd540014085faa70000348084080010d01b5448070080545f008e2c84b8,
  0x8000e508001df01078d000a0805eb701c3f8802a080071f00344480362786b8005a08000b50bf6dc806e62b688001e02bde400220800373004848802041c738003c092950000c02d4e8003408016190035d080540800b2900478880480800641341c2880800800a7f0048b8807803f608000408420230000c0800208005092e0ffc800608008330333b0802a0808f3f00034c801c0800455042b948192080014b080056501c681007808013d5009c3085ac213a38001e0801d2100089481c80bb04400d2158718000e0954e4d000034803c86bf54000408f165b000054802a08003df004b7880023dd29c001008e794003208072770003d080360805347000724800a0eebf0002623bf04003c6fd2040012084ad3b000088801e0811f7d0007ac802204168800440807dd500faa080940804b43033a98803e08086b700d7b480180801bc500149c819e0958bb100001080cc080cd930006588082080cd9f002fdc81ce,
  0x8000e501953c8012137cb8001a0828e05000d4c8082a07d9000440805dc70058a8807e06f7e4006a11950800cc08254bf0004808042080402100051c80c201d4c8007e081a2f30002148178082261b00012c84040804a870004548298082c47100027c80208dc3d40042080ba5f0005f08004080c49d0001f88014141e2000300807091003400808e04cadc0012276cc000024ca074001c7f9a640026080b6b1000b68803405f0d0001a15baac002a08070ed00651880580807f150005e880d201b174000e54eb2800a60a0d19900000c803208012af08beb8804667e2ac005408003f501d8ec800c02a08400aa080040f0973e8812a0800301008ab4808c08062a50017a4859e0819d6500096080dab0aed4000605a8e0002e01ae8c0084080027700669c8002b71658006c08096d3004360810208060ad0125fc801608006ad254f10800c080c6410002888086,
  0x8003df01793480f008058c7006d44800c287afc00d8080fd7b00030c800808000b508001190163f500fa0800dbd051438804241cfc401a408000f141496c851cd20fcc0006d74468000208001a5019b2c803008113650003148006080006b08003cb05b9b900181988780006080321500bbf48024080044598bad48064164c34000ed09d20016627f80400d8080042502c2ec802c0811e6f00023c801c73da84005408020770ef64c803008004a300870c803c15c144003e0801445003e78808aa1401c004806e16400120274d00016080b8bd00215480145618740030080a9eb0002b4806408040f70005048002082e15f0000d080a008019ab000b70801a323fd4007802128c00c61188a005560802a1303855c80e40839c5300006c803e126ad00006080afcf003d54803608096350006c88018cd5778001e822b7400ca0815907000438802c08083d5001de080400f0ae0002a,
  0x23054400021c2db8003a7c7d5400080800503026b2480820800025249b408062080218500847480040800265080033703bb750062019eb002e80803c4f02be20862a0eaba4003a14e8a800cc0801db300270080121b5844002a0955c8003608001eb080045d00eb45000e0800305458200800a089f9b50000e4802408127250000cc801e8943a80018c195d800562f2054001608003cb0e7720809808000fb0131b080060801ce117c1c4800c0806647004c048012080006504cdc88010151bd800780800b030ab9188036224f64000cda514c001ed905a8007801d358005c080080f2a4210801c080026546543880120801733003c54801e080089f9ca098800e08002a1005a9480067ba330007c059a48001e08058df01607480382772c4002ec490b0000833d220001608181db0002c48050080001f0e091480466726d8002c0b36300016080abf1000a148048,
  0xcdd8000040805a67001d2880020314d400c0083106700019c804810feec001008841790000b48012080a59d00036080b60adcb4027a08015910039c0803608031d5015f0c802c3593bc008e0800ddb50aa20826a1965840006080003d08a000803ca05d08002a2729dc00180800139016764802c0e371c002e02dd500008080092f2fc5c08012080228503bb6480c00801b23068dac80c0024674006c0ddb4c008a08002d708003fb01aef1003c05bbf8002808062ff0046c8807208005bf19c2b480c202ea0004f6d0ebc400f00800dc7003f5480aa0800a9380cc60815408004190049c8800e04163c004e0804fcf001180801e0840a41000104801608011e70e0fe88024062fd0003e54471400d20803ab701e730807623bac4001ac283d000061a6864000c028874004e0558700016080bee5001b9c807ec1c0380006085162500027c80a8,
  0xd3458002c46d810002e0800a2100462c8038080504500309480060802501006838802207805400380242fc008408000b50163ac804c26e074002408006490058bc803002e1c400780559a400080802f8100b824807c0801b9100e2ec809e0c13d800340361e000960dbc6c014a2be360000e12305c004c04463401260877507000060813a657c74003011b91c0058080025f021b1c81c4082f5a50002448124028f5c015c0322440192080243d05dbd08002c28174002208d028f000018802a0b0d9c00080952a6500002c80160830cf100052880a40800dc702e150806008006550f56908018080020b08004a30122e1004e08019a303c91c800a0800029152df08044080018508002dd017bd9003a4c3554007e08083ed006858817633d3dc0040271bfc041a1184e8006233ddbc0036081f6f90002788018430e8800247ed3700078,
  0x91d5002622657ac011c0800ab5020014808e0803d2d01042880720801e0b0083948006082830d000078800e0800dc9012134804e4309d0001208133010012348046080005359808082d8084ed990000d08018080010f219320801208129fb0001cc806c0bafbc00180cb140900000480e4080023b08005c901165d000a080800b002b98810ea38e64002a7b4278009208121750010e480060253e80060080366100d8688034681bd0006208013270297ac8016080010710ede080d8b2fd70013210790403d4080040939ec9c804e03a20801d2080ab5b00402c80384545a4000a08000710800209034861001448add8001811a80800364a548c0078083a37f0001948016080572301ae8080120ea56400960800e6b01c230808c08058bd00c74880840810e1d000970807c085c6800540265500056080bcd1001cf480ac080051500acbc812e0ab610003008024f70009b0819847e48003ac,
  0x366fe4008c080026908006a100bd7d0006080089b76ef8880a608002774a5c2c80e6080028da11ee080ae16f99c0382083e80001a080452b04b52c8340993b94005c7a516c001019b3e400b4145e6c001a08009f5002428804c08078350003c0801e0800e8f001fa4800e1296c8004e02720c0052084ac470004688006080008308005f303e45500780840a7b0005dc80026b4a48001c0801ae3003ed0802008000657ef190800c08d7309000038807c08003b9080050900a62100e6045d54000a02e440000e55e82400964cb4d8000a412c5c0078055ddc00d4080052f044fe482ac2b8f8c01da0801d5d001ac0801e0805e2701e07c8082087004300018080920801a1106307c82342be07c00640808fd50040bc801e08000b5018ff08006086427f0000cc80065c8308002408000c708000ef15f451005a0e301c006608001390bdd50801a0801279062e3480220801b83009f4880480800623002da8808c,
  0x11a220005202a1d4001e1a5a4001100802867036ca0800602afd400100802441002cf4803808004490a990c800a1691d00008080036d009be0800608000df080049d018e550040020a54002c0805585001dbc811808004cd1d64cc804e0462300188080020900c16081140b87d8000a053e740096080274d010e48800c0803119000d20802608008bd00d7448156028258001e08125b900010483de01a1d0000408001af16ae9880140801021036700805e2988cc006864f4bc002e080846100e95880249d9fb00006dc2c24000c57b9340062025aa80054057d400010080021d00ee20808608064930021c482080827c7900015c80680315a401600465b401b83ab9ac012490e18400200801bbf0056848006080f781000b90802808004bd474d208014567c280022462cfc006c08c929f000024802048850c002808000bf51c6b48018,
  0x211214003a08004d58a1d7080840800265774438801a080007108004eb0475cd00227cb750000808098dd003380807008340d300012080140802ea30407c880220d428c002c0803ae500661480c00800eb93a89948036080044f0800755004491002e0800c6101fb0c8038052c9c00789e57b4000a22a6a000960800a9300cef48036051408075e02533c002a01bdb8001ec72214000650c4d0004608056e7003ccc80024854e000b40a4b280064080006b0b5ef0c04460a35800404a20f800060562ec001a094658007edbd90400520804d05010728801e0802683001cbc8048080062b08007ed00363d0032c6dc8800760835b4b0005048006187b60003262dd84000a6c9b580054092ac0001a080011501748c816c0800eb711607c80fcd05d44015e08004cd00ec80801c0826b850001c8811002ceb8037008f08290000188144058a400050,
  0x80092f059f0c801208be880016095c2530000248036080029508002e700f8a1002008001e705366080d6080aceb00081c82660801d1b000e788024c37ea001e00802f450627e08108080023905fa708010080585d002370803808002b3080079f00604100a0036d8000300af560001e0810f69000444801a060a3000e4027908000c0800d79114f70806c04fbe8001c08001a30549c08030088a10d0000608018039a50000c0802467002a188026141c74004e1ac11000b295eb0c02b4080341301a39c8052080546d00d74080300803d6f02c6a0801208014e700309c802a8c1c480018080085d14e5a880066a0d4c008c33575c01480817ae5001314820c08137fb00074c82bc0915e4007a19e680000a080f52100017480122381e800303da478003202ed9c00840547e400060802f1105e81080840809ba1001a188004080038f004c2080060801697031344800e080384700c5d8805a,
  0x804e9500040080161124ac001279fe3000140801c2d001598802e29cf1c001202e368007e080b65f008184806e0800c9109ed508142080247d08a08480de0800be1031230803e080a229000544813c3b35bc002016037c001c0802983018e34801408983e70001048012093ea8002e0802f510069cc81440805fe70147fc8018080184300162c8042081412f0004208308097c3ab0000108204080169f087208805875766800068f7354006255d6980006080010f030394802a082d5330000c8801e23b6e40004080082347f85c8042080788b001c20800e0800fa70521cc81da0944b001b40823e43000198815808006a3006fc88064080bd410030f08002aa178400be062610001228296c002a080078d00886882100800d13111078805a081dff500015c8002021f20000a080003508000fb055e9d00266da50000061e9c44002210611000420800059080024116223501f4798d3400b4,
  0x800bc30027d8803683e5cc000876b00400480853555000134807e080033503e120804608000b305bfa48012039c300002b862bc000a08004e100b388803c08000ad022ce08260087a0d700002082400804f7b000b6081b608012b500203c8354037ed40040080ea8500072c8018080098501b00c800c083c640006080059300f16880fe034d0c00247c469c002808523c0002080c109000220805208047bf00d5248014788414000a080018500d800800608001a30f4b3c8008080891b000a6c805e08003fb0097088012080129701ba4480680804bb3001e7c8064080786d000594800609f060002a08000a7064b2480c0084b55d0001bc804e0800af300fed0804808003fd046ce0800e0806989011e3480460838fdd00010881ee888cec015c30668c02d09ac05401a808002dd015c9c8018080025108912480b008054c50013cc803add4ed001522bebfc00a2130778001c080283f0395d08008,
  0x80016116f1c481b2033920040e0805f2700044c801e08000bf01e4d8808403d6400006d17d040028082e1c5000054805008011d702dc6480100800e3b00a5fc800e081471900017880287067b8002a0807eb9002db4801811202c003008003b90775d4801e0a89d801a47a4b1000380be5e00004061128003e1679b40046372f90000e1e4f94001e9561f800e867a3b8006268594c0276097f78004608002dd08003fb005bbd000c080002b07b44480266b9bd80018081e34f000bd8806c052580014a0807aa5001324810e191f90021608058a90005bc807824c08c00180800c89027ae4806a6a6bf0002408417af000078805408001df00b64080381152b0008e7d2284001208008f900f4b080360801a7d0122ac80180808b91002d0c8066129dc8006608059990015e480a202a1f8008a09b42ad00000c802a0933cdf0000308024,
  0x80010756bd3482640ddba4002408012c1105c0c807206f9d80032080009d08000e50cca9500d8080203302510c802217cf70012c0832ee100004880440800bf5001b108024020f98004201b20c008a080013903adb08064083a6a900058880146e1f2000a2475c7c001c2aa3a4000c080023909ea6c800804cba4000608061f10003b0803607822c003a084d2030002d0805a08001e702c2a480ea08050a1000a6887b2099a5400107ecc3c000208020ff001fc08012080045d06db8c800a031a880032082467f0002bc803a080009501b75080200805d410013108046089d4c300003c808408c4cc003c0806f3d007dc480740e9c5400180808143005c5c801c4b1914005437b98400900800a970a0164803e2e74d000120acbec01422639280044082714f000b608018087e30003a6e661c005c080282106277c80ca04ff500092080390100a6f48184,
  0x48bbc000608128a10020208016080006bd4d5648066083407f0000a8801e080384b0005c480c608011470286e0802a0813f190008c4801408050d501024480060379b800105c59f8000808004cf179d68803a3f38c4001e08001df0800679008e0900360800bc30243cc80e008006850572a4803c083c60d00004483c008023ef11bf648522701210003a1c8aa400542fdb1c0060080953500030c80020802f6f000c10802a0801b65002dac80120803be1010768800a0284ac005a0803b21000d5080023dc5ec007824571c003a0800923012858802ab547fc00540800757015f9c800208043a900d228802a1c8904003a107ac000360fdfec00360a2948003c08006fd006e70803e0800cb9018ac480b4067cb4003a08021490059b8801a0800e71010994804c090adf700003c801e029e5003780e6ee000380801c4f001250804608011a50018fc805a4494f000420af0140048,
  0x800a2107622c8118080013d080032902391d004e0808b130002a080446544d800301025d8000a1c01dc006e657f2800480805855007738801c4a814002362eaeac029208007f706ec708092b1889c00700364d4000208006c50da0d8801c059d30002a0856099000054801a0801afb2054a88046c3b94c009205bbe8009408001c90147f0802408029e309aa28802006af18001e0801741089d148058081172f0004bc801a2000007ac3e58804618eb14002c035f2c028009a2e40072035a60003e08004a955f45480d808eac0d000014804008007eb00366c818e08407c90000e8842009ba38005a080026b0370ac807808022730052dc803403258c0018046d64003c0fa56c00308a3474000c1a1b4c00321dc6d80010080013d06baa8800c38ed1000ba049f14000c060b1c000c1a0334010408600530000ac803c,
  0x4364a00084082cd9b000678804408049b500449080760848d4300003c8078080a0c005c080754d00056c80d00810c3d000c6c804e080027700d38083981d269000a09e1cf00174055cf8013e338ff40018080059f086ab480200e5a8c00360800043037430800601c6b400300800b470784548024080164002a01f1080016320d9c001208025d9003c78803208609c000c081135900029c800a5e8c1800c01a275800e40800419076da081640802239034408807e080a33100ad9c80b819f23c014604c4e00244a0cb18033e080229f0017bc8082080024b2839688024080049309dad0800808000c740e880802a080019908001d3011c750052080402103ec288006080ebed000bdc804826c67c00140b55f4001c05e374006e01c1f0003608020fb0b2a148118080008308000d3be9a7d00060800d8d00ca9880140836fd90001a080b83dc3b000144498d801ce,
  0x811e2b0006c481480800061080009d046465014c08000530800185030f750036069920002e08003fb00540c81bc05ccdc060608000a708000b33a3e01006808008c342f2b080ee22b984001202ba7000180800071080007f08af01005a23d24c001e029c10001208013ff084ffc8014a9dc84000a1a11500008080040909d3a080300f9f40000a01d5d4003808028c10016b4801208018e50014a8803c08b30750000208048847cd000300800e71075b308030080033d25aad080580806c2b00eee080d4080042505b798803c23140001380a158190000108294080a09d000518822e081ce1900157c808e080346d000450800608006ad1412dc80a208001eb0140a0807208001e7a46844800e0b21e0002e99b4e4005a024b10004e080018d03c48c81880800a7f0e7db48028027a5c00381035c400dc02d2940086505d6001200800cb30f13a080060944cc007c0800a851ac5ec80144c5b0c000a,
  0x80183704e7cc801e0ec9f8000c080091d91ad70800a2153f40078179ea400363be0e0002c2464880024080232f00134080420803b81000e9c805a10ea78001c0800f4d098af08032376cb4008827a9ec001201c33800962b4fc40206080000d22e98085326cb8bc00a208000970800151130b49001a0800f5b0065ec8024083f05f0005ec8028081731100072c801a080037300863880940800527080068300381100020c6ebc001c0802b970135fc801a0800e3b0028c0803008001fd371de0804e080c31700051480040afc5c001208175f3000798800808005f3004678804808000d308000ef03906900420801e130013ac80107b48e4003c2555c4000e692a4000160800b7b1840d48002080aa3b0003d08016023fac00681ecbb4002a0805411000640801204637c002e0800515150b40803608016bd0c3c548024080224f01b44480060835a4f00078080140846e370002a8805808001eb4b89b8801a,
  0x81f13b0009e480068ab0e80002080239501d164803cd8872c004054ba84001a0372f8004608003fd3cec04806c28dd8400fc95a02400fc233d3c00c809989c00ee0fd2780062081a91b0000a480ba839630001854e780018a4c77cc03d4080017514e8f4806604c3a8001c08002f92229c0800c0822d090000a8802c080055102339080160c7c2c005008001011ab9cc8028080116923afb48096080085f08008bd00241900722e568400180807dad01068c80c234de70003408c281500001880500800ec3024718827007d8d80004080004f0fdf80801208001bb08004250123cd000e08000df03e2c0806a0800fef0075e480204d47f4006608005990d87a080e4081bee70001788058080003d080006172ce2900500c857801f2087620d00004c8214080022d032604815e20eb80005e114cb40080083109d0007cc808249c2c00006088381b00008480540702540074,
  0x800125030c0c80621a86f0000a0651e40066656af00062080d38700015480820372a800b61ce3d403d0853e84005c0800acf4ff9ac848a023f10000c08032f9000948805008ae08b000068803c0e69c00028080018d08004bd02235100500800827002c50801809d420007e080f25f000d24800a080022d33273080720292ec003808057610036ac800a39f3d800120801b59166c5c802408001eb0a3f44803c8b6c5c00360878acf0000a880265f5a3c009009a790500001c80900dae7c000608090af0002c0801e3bb8dc001253d6a00010080004f03fe4080020800dbd00b02c80340800e8f008d24801e08000e9080074f01a2f9001a5638cc0072082e4fb00010082a008006df00e3c081440800359008a6881268f0fcc02f40800c9500b22481aa225bb0001c080235903076880080809a8b000a788034067500002608001370800259019245006423c79c006c080068524ad1c8018,
  0x813373002ac080085b3670004e8710f4001c0800061031b5480a422201c000a080058f1f968084708213200124080026911c448803c0f5460002c0809a61005cc8801e08032b7000af4809a080147501447880320800293080061700596d009a08123730001808008080043f003bb0809023d85000c6080013d05365c80100800551b38b6c800e08028bb086228802e0804549020a3c80181e03b4009c24f114000e0805dd700e8488052081196f00453c801431376c00460801f970138f080300800347005f70803c651018002a0800d1f07569c87d6b28928001208048cd00f2d48004096f5400840a8abc0032115de0000402f4d8005408bef0001a0aa2f4004001f8e400560814f81000f7080040cb298002a0875ae5000024801e0804973004c98801816b5b8000c0388b0000214dab4001005edf4000c42a4dc003e080460100d0a88082,
  0x80422f000b20802e0312fc016402437c00e40b39ec0282bd067001801fc0900010080246b02c9d08024080009d080024b07ac8900120801877004c5c8002080254b056720807608035dd00054c805c08028f70017d4801c089062b00009c800208009490dcf0080a008afc0002a0800617023cdc8042531dc800f2080136d0245cc800408021d704119c8030020bec00320800f95003158800a080004f0bcde4806e0837e8b0000b8802818bf88000c080166f0017a08014080380b02990881f00532c8009e0361fc00280811a1f00024c802a0830b8000c08000fb08001250671a1009c080014b0800301060eb9023c080d9450027b0810c08056ff00a368813a0214ac000c04d9e401c0085079b00006c81c2080fe09005928800801e028000a089c2590000b48014082ddd50000dc805e08001c10157808044036788002e0800f7f01ebdc800e111380002e080066500e00480860804c99003b9880580802d4d0994088054,
  0x12c720001481407800d2080024110081c803c080db3b0002848004080236b001704807e08044230392b88056080b69b00203c802e0805219000a50808608411670004848022080009708001e71a9881009c2850480008dcbe680016080006d08003f1078bad003c080009501c7f480bc024dfc005808056230004ec80440809931008c2c8036080ecbf000fe880c4080075703c09080544b8aa801f4,
]

theorem S0 : RSFrame.seg 52999628000000 52999628998036 0x410404104110501115001154101141414414154510144105041040110105110044144141555515045044554145504445554151155514445554555545115441154541105455555555555155545555155515155515555555555555554555555555555555555555155145555555555555555155555555155555515555155555555554555555555555554555554555555555555555555555555555515555555554555554555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555515555555555554555555555555555555555555555555155555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999627991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52999628000000 52999629000000 52999628998036 0x410404104110501115001154101141414414154510144105041040110105110044144141555515045044554145504445554151155514445554555545115441154541105455555555555155545555155515155515555555555555554555555555555555555555155145555555555555555155555555155555515555155555555554555555555555554555554555555555555555555555555555515555555554555554555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555515555555555554555555555555555555555555555555155555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999628 * 1000000 ≤ n → n < 52999629 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999628000000 52999627991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999628 <= b) (hhi : b < 52999629) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999628 52999629 RSData.cov b hb hlo hhi
