-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065059
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:41.364168+00:00
-- url     : https://prove2.me/submissions/2e00df4f-40ef-4f5b-8a87-a27ce6e468c0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065059. Every even n in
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
  0x873a74014008010bb02a3ac805a49efe000a8080026b04b8f080a8671b00003408c595d0000188008081e0c5001298805a080595d00f53c80a008032b705ad5c801226d750004828b720007a5e446400b404b13c008a080027713bb9080409b1c9000260f818c002a0803a1f00085080046d951800063034d40042411798002008046f9006448800a0803bc30040d480060800abd15355880360a6763500000c844009620d70000148502027018004808005ad00aea8803608054df0002f4800c04176c002c0802ce10077fc800a082f1550007c8804a0800a810096d4800608039af00333880120842ff7000094802e141708001e08024bb05691c805405c0c400123ef940003e080281b0028ac802a08005150f3230803c062068004e8c239400c4af734c005416e6cc00122642880050031ee800340475800074080089f100e589610,
  0x80861700b370804208bffad000084807e08000c70627f0800e2fa7e4008a354160005808000673653d08032080025f01895c80c60cc5000114080119b003f58806c080099b187a00820e080655f00024c8002a8bf6000285642d0006209ab0db00001c800c0804229004c548046bf3da800ae080173300efac8038c12f6400f40800151560ebc80c61b067801462bc304021606b090019202313400220809c2b003eb88038816da800124001a4001608cc2e70000188032154d3c001208000bf01c1808094080023b1befb8801e083ee5b00021c80fe0899ca70000e0808a4775e40058198f84007808001010549fc801204cfc80020080083f18891880460800337120264802c6bacac003c0400ac0046080017508001850cc7210072080008b080055d01bad500682a9f74000a01bc480012ae801c00bc57761c0082042d0801920b41a40360,
  0x7a4b400500804bd9002744803a257c4000c008009a3057cc0804e0801df90220ec8026189b98001602d834001408052c30028b4800a08001b100e3d0800c0f0e58006c0804f49000f00800e06032c001c097f4400b00802cb308ad848172206e98033871172801de0800c1113be4c800c06e31c003208134270002c0801c080003b1c0bd880087cf8b800160861aa10001a4806e081e34f000cd080220927d5300000c81640c3e7400340364ec01e6080155f072b70802a08002e7035afc80081ba99c002e1afbb000180800641160740803e640b040012426220005e08052b100086480561cb5f800960809ce30001dc80362ad6a0002a0810f790003bc800426ce2c001a07adb0000a08000e508002ef090c85002408030ef021b4c8018080080f00f9b4802cdb59a4000c0e098400de082acad0007d880a804cf18003007ddb803ac,
  0x800fd1009b10802a0800b11004ac480180881e4100006c80f805d1ac030447a09c000e375c28001838b658006a01a5440032b158d0003c63c448000a0fb304001406c8b40052d09788002c08000e3396fa080182e1a7000c008034190045108004be6ae8000608000bf080011901782d000c140db401100fc3bc04f22000005a37a40c01c08342df0003d8801e131a24002a08034130048a8801e09dddc0032035638008408055fd0008f080a0c377d0023c146d6800d601bbf401b208fc7b70000388042080211300089c804020fb2c001e080253100a3f88012bbc2540008b06c4400880c003c0060042054000c01f2cc001270b408000208002831cf2a4801c08002b302925c802c080909500050c84ce0800d3f00203881140914b0016c0808c47000e5880d8080045d03df6880260800ce506113c8004,
  0x800eb118f54c812008003a12b9944808679d8e800780802d6107aac8802a094f6c000618f178001c08e02000023ed85c0018c35fd4002808099f10094a4809008007450037d4802a4f8558004878a308007808126710001f880ec0808cdd0047f08136b1f14400f00800a7bb5d3ac800e1a4d88003402cd00006008012c127eac08018080716300183080260800679024d0480940800a8501872c80781b077401f208000d301225881b88e1648005e1029fc00bc080017530bc2c809008005570675ec819e080396b0272a880700803c0d004a888008080344501ecc8802a090164001e080010d059e488034019da0010a2d628c002abfeb68001c019bc0000604209c006204d8d00034080010107dad880060800b5d287f94801408132cd00015480ea080259f002000800a08021af1472dc817c0800065518f8c81c6080097100376882f403ac800018,
  0x80245f0cd17080200801b55000af0803c080de6d0002f8803002841800161b2b8c00a408006fd0025f480280800f9501143c80080801c81013bbc802e0800e3b00a3c8800e08250eb000c2c8042071ba8028e0803d750006c4804e08002571fe410809405d0a8001e939d140068080010f08002bd0227b500f69cfe90019e080075100370480de08189dd0001a880400806109001488802a02f5bc004ab025b0006407a92800060804e4f001af48078080041900378c809805974c00346d3eb4010e6c2bf801040398300010da04300062065f5c005e10d6100096019bfc000614a7c8002c03fa40000c0801949007798811401b58005041a202800049c8fd000020800a81006d2480a204f89800820850c0f00005480300ceacc00140828ccd0000648028059cf4006649b480000608008411cc404801408d3feb00002c80ac,
  0x8010390488c88066081c6750001dc800a08004a300466880200804549000ab880283827b800c6089d5070000548030081f03700012c81220ffc580082082e1b90003fc801808001f707ebf4805008001bb080063d00e5b5005809491df00000c8152080001f0c5a80c0960804e2b025c4c808401d29c0058080059900b52c837489f66c009a080036d011880811a08081050004ec8054080018503561c8012080052701038080060800fd3008724804a0800445248020801c080025f1fd9e88014080c3130002808028195e10006e14da84002a080002922fa0080241531580016292e6c021c08025270006cc82941f89840002103d78004e031f9c0030092998900002c803c409ba4004c02229c014a804f18029a081762f0001a4803e19a7380012145b04007201f97000220244a40096080030537f9e0804a087648900002c802aaed388007e0804ac30006a48048069c04002e,
  0x52c4c001208009ef0115788004b1c7200014178448000c2514e0001208058f900133c802a0802c81000608803a15645c00500804d29003b8480827e30300012a8d20c006601abe0007a4e7c34001e02e010001008000430c05d080500803f370018b080120800b5d00aabc8096046e20002e080069d01f70482e4080040701935481f808010a3000f748108703d540268080189d098e74809605058000e0032440002408003770c8788802a0827b590002bc8012080134f002200804209ef14000a080009d0cc708801208079d50027b4801208000b52eed20800c0800c41005f5880265b4f3c00b40801a350e4b9c800a1a9dc00026080016108004a302f11d00426d7bf0001001df10003c08002230800281036a39018608152ff000e4c8054086e2c019a0800bdd0022d082ac16896800dc02bce0005496364800aa080083fc63aac803a0800acf0017708014,
  0x803dcf01342c808208019fd00225080063314f4002a0b4c9000aa486cc40042080a17500884880180800eed01a038801008003f59f1818800c6881700032036e5c00220801a17055038805a4e1824013208bdd0003685845c001e0800a7f0205c8809c33ba30004851c5a0013e0800be92c22fc81ee0803b71009f98828e0800493699194807008034ff008b74801e1099b0002a08003fb005bbc80ba0802abb000eb8806e071ce4004608004090060608056203bb4004e0d193800a808002834507b880040b04c0000e0801a690c17e480420801bd902c3e0808a08cb27b00002c805201ed0800300801c550b82d88008080146b014618803a638cac00d8080b7c100240c81320800eb701e8708048080258100072082120801ba7108fa4805208566ab0000a8827c080a4cb0001e083b4a271b8000208002d708968480641f9c4400200800ffb55278480127b6268001e,
  0x801837008610805001f4f00070080033b251d3080500800d8b00b330801e0803401002aec805a080676f002420804c0b5f9800c0080000b55d4a8804408080950064c0800607357400401ae86c003e08026050011f881fc0800137080045500d7410290100006d080008b03be61003a080067930b5148030080e875000474803608033fd0004e08252beef540042080c0d90003d8801483b55000ae080059f022c6c80d208000e30823908016080010708004d5019e2500360920e230000488008080008908000970bf639006c09227001420801e01001944801e08000e9072270802a63d1c40044062c5c001e43ade8000c545320002e08008ad006fcc800c0808a190005f48048083ea1d0001ec8086111bf007982db1a0002431c538000a080ff490015fc8036080a355001cc8802a06da04000608001af1ec288800eda538400289d5b64001a0800b3f6f5608808e03675c001a2c9fc801440ec8400066,
  0x80015102095882f017ce480196081dd8b0000b4805444c37c007e7e2d18000221c41c00064e62d8003c6d33d0002a08005f3115b5c814e05040000a808011631c887080080888cbd0000a080c0080007f080008904de610024080028347ca28802a0801d53137dc4801c88c2cc006602aa80003e0800f9505084c8016080003508000e910381900504d2fa800240818b4d0009b0800a08000e30249b480aea6548000c8021670000608219e30001f48052393cc000842756b8016408016e100f41080a20890ec015a08de59f000048819e08000c70a8c6c809c083d6c00060b69e8008049ded80024080078d002d108006075a3400b47b9574009a081136b000a6880a4080f0710016c0811e06017401640550c4001202ec7800284b1cc8002008005650036b8821a0808b0d000e9481ac136384000c0802e570082e4803408003a14207448006,
  0x80402500127083640800727002b6882300807e9d0057e8827a0837d4500008480080801f4b00c454802a1081d0007001d9d0000e055a5c007002af6c002c10000b5013f94807c09825c01b2089980000c08002a5080037302bfa900546794c0000408026ad0c0858805cbc3600002e080015b080035f03609d0014081ab2d0001f480400800fa71cc6148026ae12b0001c0801c130a8318803008d593d0000188024298ef0008c5c0ca8004c01c3e00438080109103ac5081920800ef904314c81381e30e400aa7e70880004080206903e7c0807a20685400160802ec30710a08002084bfef0000a480600820a4f00008c80fc080170f000de4805201f44000a8080051b0cbcd080020802ed300108480120e0d28002a08040eb000b24804e02d15800be0803b8105697c802a0c57180062080199900089c804e064f780064080064dbc3d6080f2cd0e44003c0e11b401ae,
  0x1eb364001a08005d5003fa08096080259f007334804808bee4900008c801c08000b306b70c800c6a7cdc008c3241dc001e080017508002410238c1003a08008f5002dcc8018080013708002dd02151d00e6029b10009601dcfc001e080a8c700b4f8803a080172700f29480503402c4001c080095f1ae3bc802a0800c2511c088808c08176b3000230807c0807aed007ae880240800515d5d950801408008ad004498808e03d56c00e408029830067d486201d318c00600c8984009c0beab400400819afb000c0c800848c2d40024047f9c0022247cb00032080124100119c8010085dc40020ae3224000a0803fdd006d38803604f5840054043e6c000609e0c010000188024a9a0100054080544901d3e8801e081ceb900026480900818f0500014480c0103d1c001808000ef0caf2c8014bbe56c000608001eb03fbd8803a027fcc00141e524c009608010210b3de08048,
  0x8016c3001acc80d2080008308002590c7331400408007eb002628806008009ef020c88803208014b1002bac80040800db705f4cc80360800a8b0038d0802417ad38003c6ea3300032080014b0da71c80220e0988002a08012af01aff480a21c8e10001a0800e71060e0c807e023d8000781b96500222622dfc05e808039af0006c4808e080061f7669e08060080003d04b960806c0802a89001098809001d5f8002a081db0700123c806c216da40044080028d0feeac801c086e21900017480060c5d30000603c7bc000e08011690040588060080067f013358800c0809e6f001af0803a2a7efc003e0800779b31ec0804608021130125dc803008000e909ad94803e080f95f0000f8806078cec8004608007d34ed854811c080da5900043480e80816ed7000a2c806e0802b5500c568809a5e847401320800bb90021f0856cb12248006a01bce4005415cc24002052fc94002e08005ab0090608066,
  0x8001f7007f888096080011b00eabc80240805077037c948022054900014605837c000c0eb3640060052d2400ea127e28006a08006fb013f44818808002770ab11c80700804bf10119dc8038080015d02fdf4803c08000590c3d4c806408004cd0a82c4805c039ddc007c169b9c005a080275f0005d0800e08013c3001c9c80163cee98003e088d3cd0000bc811808fd3c016e08058f9009720819227fccc002c09b504026208cb44f000060801a08003770b7f348030080049d080064d0053b500184f12c400282b14cc00380800de501b2b480224a749800560800cb90044bc80c408080db000684828a080098908a1f08198196ba0003008003fb0251c0809408c524300001880481271b8002a14d30c0002025630003a034b540006080011589db70806605d354017c080aced0012d4802808000c1105fcc808a0800529003ac8804a0597dc029e889c380062,
  0x21eebc007e080028300ac08803208011d1001054802808041ef00056480544e38940032081e8ad0001a8800408001eb8fa06080060a1eec00060804bf70008e8808c0800f4302a53080d00800b2d0bb11080966dc56c020a5615d0011a08001195163fc802a286a2800142df560004e0800cfb00d84c8006d7b91802525a8f8c0066080254f02c1e880d81548e80090203338013e04f1540028080346d000c54800601e2a0000608001c9015bdc80180805147009cfc80ba080028d1a0b50806008000d301aa90800208269ed00025c80420aa5aa1000008802408005bf036220803c21468800640905a0004409f1b80078081a6b30009e8825609117c015c4541dc002a0800925008bb0814a04f4ac0234080049d06a134819808013490e86748024081a0ff0000cc80380800115197e9c80060f6f400054080224b007d18805a0800ac1010ae480280763d4006e,
  0x8000950384f480c6681d1800120800da30952cc81200803437000d6c801814737400760800e1d0504d8801804a3b800080888e80012046fdc00521851c000126ffc8401262e8b10004408013430029c881f0a6ad780036080179b001ca480080352b4001c06350400ae0803745033f4880b60803ae5002a3485461be2a001f290b5240030063b8c003a3ca1e800480800013687978802a08043f9000a2c803c279f3c000208000df080018509ca290024594700005e080006d55335c8008396724001608001df007cc88056080006502371c80a00f6054006c0427a40032069020002a0b07d4008208003b9041028801208000ad01c11c807e0802cef004cf8800608f91c005007d80c001c193ddc004a0819e31000b5080a20822aa700046480f608ad40009a05997c00a89c26040006081297f0001b08006,
  0x8002cf03741480ba080235301937080281836c000501351a0003a0d39ec0006023160001808086d10006f0807808002c500d800803806c970002e08c604000c0c087c00b611b15000a004acd0000603b844000e7f4648001c08039250755108024113da80036a4541c004408906c00f40802d3b00c7a481e808e4f49000074830461fcbc0012071d30002a08003b3036fcc802c0802f83008e04809a08031450744908348080bd5f00138080060397a400020c1ed0000408cfc070000488018d56288006608001eb00ee5c805013f4fc00541a61a400240231a4002a092ce5d000038804803e6d8002808072c70022c8806e08016d90055fc800623ce40005a05a0dc0154058494002c09fa6c00600933640034080115f014d9c80260800ceb73863881a80805dc10013988344080009d5ad3408036,
  0x80143b087a64805a085611f00005083640203e801560802627014c1c828e0a3800003206659c007808095810085c4805401be5c011808002bd050bd4801e04cb18003c5a3f600020081ea45000aa080820707c40012080035f0ca51880360825d7b0001148020080038b3738ec801c0800a9f86ada4803203c2f000460800269012ce4801e080055106331880420804e37008274800e080076d00e0688012080062f1789b4803608044590004288096c1fcfc024c0800c73002e248114a12c7c009a03b7d800ec0800b1101fe80823a0801a2f0045ac82940b2894000c096b2c001c1001f4001e0e5488001808012af040ab8801208451c005002b44400280801cb50024cc801407c9fc009a0800685d2aae8807446a2d00028936480004810000a724c7b080080812fd700046080040800907010908802402f850003e080586d0019cc81f208014d5071ed08216,
  0xfcce40018080184917474480240841bc90001d4807a0800fe902fe90823420a628034c080076d0a8ff08048721aa0000208000a3061bbc800a10b2e8005c0b759000ae5a3ae4005a0e7b00007808327d30004f0807e08052eb01f31c801008003df080068500470500301dbb6c000622a41800380807a93001e288012530374001001acc400320853f0f0002b0804c0afb18006c08013eb001200803c39b0580048087e145000078800c0ed9600122252f94063408391d3000294810808147310004a4801e0816e41001d288008182d28002a0e282c002409757c0058080d96f000e648038613664005a546e98001e080504500c55c80f60802ba50035c0803a0a68b400020567e8001c080bfcf0008d0806006f7b00030085947300021080144cc3480076049aac001e080013d011ee0800808000d30800301034091003c44eb58002a,
  0x8000494e1d50809634405c00cc0800acf03b2c4801209e318031e080e339001a74830c84cea40046d1c328003608001390782dc801a09e6b590000088042080046300724480363ce39800160802861000dd480a40801f85017bdc804c080004908003c70fa44d0066080016f062d00807408001390d0358800c08096fd000a00803a0280d4004204b2880006080556f001464802a12ac08003c03cb10000c481f68003809e13801ba08000fb0130bc80020802a2f019130802e0803fbf0003fc80d41aa7e400d20869d3d0000b882e0080094304c69881a608046cf00044c801829cf9c007e24b030002854ba00001e14409c005a02643000bc2f1ec8000408026cb01a010801a08000ef011b6c800405763c007e053e68000c13ca40002a0800b8d5b1ebc80b608002bd0440808100080939500258080800808ed300068081080956eed00001080ee0800083275d6c815c,
  0x88490500001c81240840a2d0000b4810808526fd00009c8162082b1e30000a8817c0bb720007c080387d003bb8801e080afd500435c800804649c004e08001eb031940800c08003a100435880b20800b93031b548174080061704482c806c2c63c4007403516400181bc1cc00d60800eb7041940818e080616f0259f4805a4b2cb000cc4a7d5800e40806f0d000790803a0932c400440295ac00100800e7d02a0cc8006100002bdbb898807a0323440012080034708a89080a008010a3001b30802a0f129c00ba0813f6d0015d8802404398001ca022084004808b9abf00003480e208008bd330d388186081ed850000b483420821b4b0001c8803c08021b5000b108080080417703d4b08064081d12b0000a88006080010d01182c803c0906d15000024803c08040eb00135c800208016bd027d5880040801c8104eb4080080800c070026f080480800b89099760803c1798a800a8177ba8001c0800a5700852080f8,
  0x4a968010e08004c72760a48352080cb630007688024346d10001e035484002c0a41c400280800377005afc806008006531eb5d480f2022cb800e408003b3004ac0803651515c00d008002a10b66ac817aa02540002006bf80009a043cbc0006080025f02184080324fd60c0046080030100da708014080041905a8988016080640300fb64807e25b30000cc082285b00055880ec08001af011b90803c01d458007004b438007208005f300ebd4826a0800b5d001c8081b8098118d00001080066772fc00ea0290300028081014b00192080141c56b800420806d99004c34809ab3a900005a46662c01be175eb0000c08536630001188004086a9a9000030801808007d3007380801e08002f50c95c480201d0e8400b4081699900044c806c0854e990000c4807e0800ae7088bb8814e0862e5100009c806007352400da0802f45001be8801608004bd07617c802c,
  0x80ebb7001158803e14e81400520806785005058807e08091850021fc80860dbd4000a80824bfb000110810c0ca788008c08040f7001540807208aa1bb00001c811855fb9c00b43153fc00e03e0b6400be053a78021c76533000180800223079aa0808c080094d1287f8806a080be07009d1480b6080024b08002a1057149000c758d50037c32fe08004a092372b00004480480a4434001c21252c0006454d700024883218002c10000598b65d080beac9cec00f8080006d02155481843e376c00cc080260b0006e4806208018b3002ae0801c023118002c036370009c55ddb80016a1fc940132080977f00613880c0086cef5000168801408000490bbb2080360800b5d001eac80580800119080023b03a045009208014e31abae081e608040b10017a481de0800191040b18807a0800493134284804cc5ea0400120818d3d0001088002080145904d0e480220307e00044,
  0x85fe3700028c805e08bc233000018806603c8dc007808007edd036ec80c60849a33000090801229d3e40008ca221400ca08007270a4628806e084c72d000154813e01a9b0002226d51c002411cff400060800409005fb8808c080061713636080540812e230001288154080092b00f6f08018089f95300006080da0801d2307484c806429949c001208006df0a0bc0802a08009d900eb14806608001bb01b7e0805a02708400f20dcaf8024a09c2340026cd2a88000a080e609000114800e079e68005a0adfcc00640591cc00b4049f140032080363b000e50805a086cc3b00002c803c2eb1f401ba080236b03e97082a208006cd028fcc801046dfdc006e1a4c700018099408900002080ca92250c00360edae0004e0a69d400d408061550013ac80d60802011000d508038082901100034081a208003ad18bc7c80385c11fc0006046600004c,
  0x8029f30044d480b8a1d804002c08003cb04ed64803c0801f4b01613c800c0802e7902074c8052639690001e5c015400d80802615046ecc80c0100092300c42c82c6074888004e05739400102862b4003086f8ec004208006170283c880ce416264022c8c9394000894b4f400280197f40068080b17300112482220813633000fd08130042330003e10af84000a2dccc000240800bcf00d9f8802c186f2000ba901d0c001c0fc714001e0803b7b024dc880240808e7501299080620956971000034813c36f8c40182099eb002e8080047f20da608070102c00006e0800fad050a14801e0e5f88000c1be390003a090eac001e08004bd7a0b20801803f69000ea08005f300cb04801e080ba55002a60805ca63d080004080636d01dca08050206c80000608003473aca3c80b80800da30e6b1480260452980042,
  0x80028d29d8a080a8080016f01e4508020083493f0006d080be02ab6400da16c360001c1fbbe800c20fa19c06ac08121b10001148006080001f080003509048100aa4681f40048874a24000c0801951004da4804e19f7f8003008010250066b8800c034b70001c081aaf700037880060304ec003610a1c0007208e9cab00006c816e0800043080009d0b9701002a0e3cc4002a01c3f8000c0801c2d0066c0802c43542800240806e77001ba08024239f38000c091e40003ab67c54007a08442070000f8800c07fdc00042080325909455c80a835851c002e0299700062092790d00001c80700800bb90855cc824240ede800a6081f0f100069c80a4115a2403900800577bbd194803c279fa4001010f5cc00960800a6711ffd0802c080b9ad0008a88042080008311b0ac80300800469010fdc800a08cd1f30000608024c91818002402cf100032,
  0x146f80001602214c00420c96300068080023b02540088100804a6b001ee0802a0fc56c001e044390003423bb48007a5a4edc000a080061104eae080240800a3967a958800ec78a040042080e7fb003d1880be042234004a0808f71007478804208024c500071c802a080007103d0f0801c0805e31000348801e08176450006cc803c080121f1990ec802a099ab0003c3490c800620801df50008fc801e0802e7f0ad098803a080056521b6ac80142513d4005e1f920004da050454039c173a6c00060b8e180044080033501528080d014c3a0001e08003052ca02480260800989002998805a080180701cfc480dc21a644000cb2398c00020800d6901fb1080300820f000121d3ec400181f33cc00120802fdd000a2880120980e2d00001c804803d43c0034080aee9000cfc803e082528b000d60809a0800fa104616480b60833b690001408130,
  0x4ea6e400c407c5b4019202a210033c091a4a5000018838a08010af00a3bc8006b5042800860298ac002e63e070003e0800b8d00fa7c80060cc398003408082330007808020a883c000125d5e94001c5498ac003208089c300038080fa0801fb503fc6c8020080cfb5000c4480288a168c0002040fa8000a0801d95005ebc80020805fa10035608018b22ad000cc01e368017808006836f4f6880247eb2e0004a080025700f2b48018080b7050003c48030080007108003ad0a9aed040e0802c350030e081bc08008ad002db8829e08003130a8f54805c080442300077c80040c255c00020801e9500fd4880160e8cd4000c080d289000f0c808a132570003c084e32f0000d8801a080061119f62480061b4d68001c29bb6000c02aee200032080044f0364c480460800935002610802c3f25b80010080138103fc18808c0805b79001120801c2660280014,
  0x1d92fc004608012bf009c78801e06ab3c001208699af000078800e0800647080096b002b550054081268f00014c8016080010d080010f016969000e080e47100027480060cca6001360801ec10007448008204614007240dcc0001c08014991b1ae880260801a05003f6480061582700006639a3400780800d8d1f84348072080539f0015508004053d78005c25df50008a01c2ec00367599b0009c0800905001f78804602c76c032c080016f1844bc80ac6121d4043a034978003a0805c6f00033c804e085ba9b000078801408011c30070308016100004719764c801208eda000200800c7708f1e08096081cc9700056c803a080384b033540804e5a9c9c000690e47800363c4cbc00c808012b5000f348064180000b080004f2a177d404208000e908001391b56110012021f3c0008080041b0135c4801246c978001e082d9f5000584800a04b108001408000c5080017b02b1010024041f48004e,
  0x8000c7080014b05f2210024081267d000168825a04b9d401ba3e8cb001040800d8701971880124e83b4001608000df031d888090080dfb5000408800c08048550320a0801207616400066828900030718f50000208009d901779480368be0e0021605b71401aa8ccc2001aa09961c003a08086d70023e88024022e300036080327502b1f480380897b95000044802e08003a9005dd8801e02ab4c00ba08d475f000078800e3e16ac0036095f55f000020800a023364003c02ab9400240801d69004af48014080025928a0fc81300288b400540800bf501cc5c80d20803a6d000b2881b042abd8000e0b8b15100000480660482b0001611bd34036808806e300001c80120806305001d308006080413300bca4801e3bd7a8002408000df0e530080221994f4001a0365c8008215d83c025208006530dc26081fe1c251c000c05bb6c00d4,
  0x8007c300758480a41925d400fa0801c4f000f18801a13c84400300be2a4001608066b501def8801a080220f001f7c803c0811183003a8480de080052f094e2080102c5bc0001808032cb00081080a8602340001855bb100068080050b00dc4080e80800dd30098d084d057dab00328667b0000120801445049dac8006103050001a1ad6140034080521900987c80240800d855f0784800e08008690027d0802a5303e400641733ac002408016c30b304c80500800a6f001b1c80309b75b40064080028d021c6c801e0800649080064d002e3900420812547001674801e0848adb0001f880260800295024d94801208153e30026488054084d5eb000070806c08039410017f880060217f400280801b4f1feaa4800c080002f0a6c5c801e082a523000348800c08060bf01467080d80800a930090c0801e0809d9f006294805c03f55c001e08008ef0075d0803a080ff2b004d7c805c08008159aec64800c0886b0d00002c8016,
  0xcfe5400820802fcf0959e880b4080006b080018d036f6101e0b84ca001100800065027140810208003470147bc80340221f40156074c8801fa0802ed300125c802a078a60000c080824500e6688010c99e88000c080422f0017d080060804d9b000dbc802072649c000a0800cfb035f70802c0b6bec100000880100800e270ed468811c07b500001e31ce4c00780801a6900537481a20850a1f00033082a80202400006158edc00160801247005b688030080021d036f48800c08005cf00ed30805a08005ab005c94802648b470004008003350361b0802008003551ea810803a0803a510258e4804408e9ddd00001481ba080dc49000420802a1b129c002c9975d4003615fda800484b17c8002e03573c0078ab3024000e274af0035802ac60002a08021b31523648164a3fe8c0022c7c740003e38ff44004e081bc61000638814808084050145c880ea,
  0x800199d2d2c082e4080464501c3288046087ad402460800aa92d5760823603ef6c003a0800f4f4f4b80802408009a38d35e88030080e8a9000408800c363b40001e080007102d45c80325f15600012771a4c00a608067910003f0801e0800c7325ebf48054112884003208088eb0003588030080006d0a15b880180b42c8005a0541c40018080760300055c812604626800c4ca572001b20257b400de08126f700020081960802ccf04338c80122f0370000e16e65c00101ea2fc001808018350152f481dc0803bf5004cac81a80805a4d000f84801408000b30fd4a4801e05a428002a2ef45c0004137c64002408001bb00b93480182aa2cc0066080036d0800551007789008405595000d217732400b02d69ac00060d316000721a240c00ea3728f800888da78800d402c470003a0803ad5004fbc80060794700092,
  0x2ea8400820801d4102aea080a403fa5800249f2e70002401aba8017ec01ca400420801ad50198d8803c2839b001501553d00366c466a4006e08089d10126b8800a6eef8c000e075f28001e5e489c0004080033d009e64800808003550fbcd48030086034f0000448016080010102c178806608c1e4000603c4e00042080010d044f1c81b83df20402f4080bd190021d481740bda3ef000004820a080f8dd005ee8803a204e1c000608011a70056588014114be00006206e9c000a02a0c00030030420008c0800fd32de968809607e47c0046080352d00c630800608003592651dc80e60758f8009a080100f2639c480a80829519000564801208012d1005f7080020863bd5000064803a943b18000e01a6fc0076080280d090150800c0804d41001128806208000890800481024f05008208059ff002df080720803277008c348026b94f8000a0,
  0x1bc33800420800cf7002cec80fa08001df008ca0813808006530074d081c43992a805b208065b900056c80d008007c9007f44803017661c002c08047ed0011248006080132d2cc62080420802f4d0118fc80061687300022094d4c000ea479d000520842e5700003c801808114d3002e8c805a080016118b08880cc0803419002070806003081000242054b8000808010510372c880460801e3d001b24803ea7b930007015d2f0000208091bd00047c8060195ba40082080319f000ac880120800e87384c0c8180080288104e7d484e2080382105506082a40802027027348801408001859014f08004080319904129880020860da9000044807c01aebc000e45f110002e12b87400ea0806371000ba080022aae340010080118300a2e480080803f3b0007c4801e08059b10025f08004308088008a080007f0210fc80d2080160f1bb7f0800e080ec29002324803608051f5011f98800a1aa4440038,
  0xdbf78028a087c40f00002c81aa08009551454c0806a080052f04a31c8036080738100858080060803a310003fc8008432f94002402e1cc029e080019108003d703e8e101e6d7da5c003008013d9027c0c8108d89bc40026a45358000c0800281d79a40802a08ad64009608036ad021940805808019db010e9080322992c4005a082159f000aa8806a36fc840006af6ed800060803551001284801406e3d400be08001cd00eda880e608001370c281c8064080042d080045500846d00443848cc0016080010702fb2080e01e58600042080562f0006f4873801ee5c002479673c001c02c90400420a1778002a08002833654fc80722104b0006e080c57500196c80100299dc003e0800c910158a8800a08000710800223048c8500121a1a800084be1fe800320800b113808f480101f107c006008a84c00267805d800123be8a4001897c21c001e,
  0x1e2dc01800800d0f4de764807208002691b7a58801408001610344008012a15ff400720801d5d000e188006028424004e08088910014b081740810ec5000a28802209a884000e019b580006095794003025909c010608000650a8a5080e40801931082d2882e2080249b009114806204dec000160810133000834801ea25c88003218ab640054080289f01121c8004218f4c043808006530035f4807a0800aed0f15e08004b6b698000e08091c10002cc8010082eb4100095480380801ec70024f4807209c63800040a6140001418eb18005417c11000520835465000054804a037088005a3013c400ba088b805000070808a44a194001032811c00e06867dc00841194bc00820803209082e9080560824985000104807c0801e2b03be1480181eba9c00660645f0002a080003508000711869e5006c080082900cd8c802003ea5c002e,
  0x5a03c00324b6b08002acec5cc0048053f6c026827f72c001803ecdc001a9b12c0001c27e148007e08000a71c0e54837401b1cc00660dc708000ca8af40005285e87c000e080020900c980803414a34800200f4958004605d954002406b8a401fa037fd000b803e820000e169ea4003a08000df0eee308096bbd154000e08006cd00af58802e02c8bc002608001671d752080700803923007bc080f008067cd005be0819406fed800240800233029ef08040080130d0638108044080160f00378880f00a1ff800a008000b304e438818602d804003e08016690083c080d80804285032f508004c68da8003608c29cb00009c801a07d19801a208000f10adb8c821027a7f40080080d943000874800c08005f30800761003f35004e264a10000c140ed8000c080038f1dc62080ac0ed438001e,
  0x83a744000e08058f10003c8817408023e306e4e080362be794000c080a7d100062c801203cda8001812a058002a8ae174023a080003d080004314ccc100a608011150cf1d480a44b964c0022043e78011408001a511e44083a80807ef700069080bc08057d1000bd8806003fbf8000603f64c001c01a574001e080089b007458802c08000e301a4e0800cb8a5a80054483da000461386e40036080425b01a688801e2a34a4003c08004270a965c806e08bfd5900003880640802ecd0015f08044080caed000578805a09eaccd0000148030105f1c0004080ac4f0029dc802a080392f0004c8803c08014990163e0851c0801471047e08815c02a7b0003208008cb0498f4802808011d700e13c8026086a05b0000b080104d4c9000060a9fec004a0801a23006b90800a0802e3f00483c806202d0380052569d6c001a15068000580d6f50001409c64bf00000881f6,
  0x82551300029c84780305c400060e0550001208039ef0017c480501c2704003a0d5e58002c08021d7002f20803c03573800120802d890057f4801601acb800500807bfd0018b880120bd1fc00300805f7b009c0480040802cb7054d74801e080b893003ab080d201a22c00180d2b64001e08000537e8b20812c08c8e7b0000488014080065b0379a08016080483100792c8020b9c69c002425dd4c02aa4767d802420802b6900218c8034080059355ebdc800ec31190045408095390032b880420650c4000e28ca4800240827013000580803609209c00763ac93800180932197000018800829e588005a080e6ad00037c80060800859011bd88072080033707bab4803465e7ac00244beed4002c67f7fc00047f1874002008024b50027ec80340808fb900033c8032717b080030086559d0000288018080434f005918807c080038b004620801e,
  0x2a85400720555b00034080fd0f000f78808008a218004c125130000e0801a51003614802208415db0001b0801a08121c10002848034538464001e0679f8004e08000c702b86c80a2286338000c0dbde00014033758004e46c4a400360800095080011b02ad11003c8e9cb800280cf43800621051b400be0800065080063d02737900d808002e708007ed0081a90668080059506fe0880ea081e7ed00020c804c4c2eac009c1c9e6c00422880c000020800a39004544801008076f100a5e480060800449381930805008001eb00787080d020a090008a08030cb09ccfc80021c49f8006a08a61110000cc802a08003591bd9b0803c080758b0007f880620884083000164801e062518007c1e9a20002014f2a000300800427911b00801e02d544001006810c00cc080022302f7fc801e080002b08002f90a78b100740783f801260e8c64017e0800d55010320819a,
  0x552f6400640a5c9c007e611100001808002390131d0801e08001bb14750480660331380014080134f0027e0802810b4b0000e66e9a4000408000bf02577c806e08014bd3512f080780e3420006a080049d12123c80e008007451a956c80b20800097019ed882280896d27000018800c080009501e300809008002ab01a460807e0a81d4007e0801e0b0081d8833c08007e18393d080f6080e53f0000fc801e0479b800420f378c005a080048b02715080502ef450006c10abb8002e08006df01ce54800e0800565005860803c28cef80024452060005a33c424008a080e37d0000f880120800ae50021d4801808040210123ac801807741c007e22f478003008005cf298ca880160803af3007b3c8074081381f00224c800c080c3d100537480282fc88c00080806a91010b4480180801c3d000c2c816c0800fd925101c802c080733d000d7c81de4ceff000140801eef038158859a,
  0x4135000580800b570099c0800861195000060c652c006c0800c8900189480b22fa55802bab865ec02dc83b724002aaaf5e8000a08000a3274bfc802a021780003c08019a300595880424032240012080002f0800043489c61000c0800581008ef8804a071984002e073fc8002008291550008f8805a0807f3d0063ac823801bc9c002a080020b1d8020804212ce340072080035f009ca880080802875038248805a06ecbc004e08a758002459e0900042080cff7003ebc8076169560000c571ea8001e080010d01cc1480540804729000b1c8060080351d00083480629cf16000220800a85012c6c800cb51e8c00a404ed6c010608005d500573081b608091270097ec800e086319d00003880120829731000ba4804e0804e8b000f68843802db4802b8080595700170880100800c89009c188014079b80002809bcd00078080003515aa40803e,
  0x3bcf00042080016f01dddc81c608023590006c0807803f15000800806ceb00037082940806377000898809629534c0198080944f00034c810052f71c0006080016706324080201723000016080014b0c2c6480565b77c8001604d2d40030080113908f28c80360805f7701c470800808000c701b320803408011c502caa8806208fab1f00001c80121d4e30000c437198003a08017b304d274805c01b614001c0220ec003c019adc009607f350025a080059900a264802a1366e8007208002c500f19c809a08001a595679085520233c400c209b91d30000088018027838001c0af5000030091020000608002b30232748038a4cd4c002a552bf00058395ee0000243670c0058080016f5dbfc4803002495402a208194990006c88064080044f195600808015ef00000c0803b7b00a318801c080002508006df06a591000808049df0219e08018,
  0x802275000e14804808000b3037d0c8004082ae0f000894806208006830043c0802a0197540018089140900001c80726622a8001e32ee2c00640218dc00da08069a3018560804808058ab0009d0824c080e8db0066088090726e9800ae4e259400401116cc00241e1614001808004fd0391ec804e08016ed1c1da8801e080055d33fd74800e044e7000060808baf0009c4801c404b44001a0b61a6500000880642943f00194080a85500056880c402772000b0080015b02d8c082d0549b6001fc0800dff015c7880ea0d6f44003c0583ec00060433b000e616822c007e219688001e08002a5022d0c801c375abc003005706c000c3cd77c0030160404007a4530e8002404ef80007c08001251bf7f880020802a8300740c8058072bac0200080f70f00022480ba08005f32305a0804074f8e000060bd0240002,
  0x18fd8c00d2080a397001710801a08024f703b344803a0949bf7000018802c080015b9a53108034d5505800564879fc005a08b4e3b000028803a2c2c14000c080004f080028d096a8d00020815451000368801c080f01d0003c0800e080d7db0011b4800425d90400d408041090012d4802808002b300dfd484e608043af03be3880680863c8024a080033b04131c80c8d76d7c00c4081c4410002948086080bf39000a308012089576100003480340801f7510bc84807e03e328007808c60a3000078800890ccb8001e1015fc002e08002a500987080180d1e8000781879b00002144524003606cbe0001c02ca78001e08a8c8f0000848002061d9800280813b790001c8801a02aa6c002ab9ff90008408007cd055718801208455930003ec8024071a94007e08009e300746081720840057000084830608003a9077550800208002830e9d04803008d77c00220804e790022088056,
  0x857b5f0000d880260806d5d00556c8010080018dd823dc800c154bcc001e0720d8001e080017f14ff64803608000ef09ac2080380800a210403d0800a0fee5c011a0888efb0000a8801e22bb4c00c00991c2d00000c8006080028100db60802c211f7800180473a8000c080a65d00118080120809b590001c4807e08012531acda081f02aa080002c094708020408007bb054e20808e080e32900084c8146080a4e100785884302ebcd80012474fe4001a02aac0001c0591d8005c60125000120801645300b5c80300800edb0018c4806c0800e71001024801670b4f8000c080076d19f890800c08013eb003eb8805408016d9078750807a42944c00ee08028970011a08014486f680028080621701f3c8807227ea9c02f6030cc80174080127d174b90800c431ee80024081def300073080280800b1506a2c0800c152f88003c080025f00759080c8bf93e00016,
  0x80025700f7ec805408b6d4001a5c3908000a08005ad08be6c80240800287058614808a0800773015198804408003f100f500800408007bb015b88809c08014cb00a8c080f87263d0008e24e2bc00c208165bf000110848408005950126d88062080d7570056d480100802b4f01da54804e05c988000808119a50014c8800a080044969a35c804a08003d10088f0801208c584001e0c029000420804a5700098c84007162bc000c08043ed002fdc803608001bb080071f00ff4900060521f4001a0801e2f01fc48809a2cf61c001a080040909416080044869d8001a0804dfb0011bc801831f51c00040581dc000e0a2203d000010800a081106b00078c80380805f110239848118080001f08004cd078bad002c080043fa4ecc480340dfd34032642c9d000844667f802080800a6301dfb88074099ad0000601af74002e08023ef0009d880180e32c8000e080e41700209c8004080038f00d1048066,
  0x1fbf6c000805b3b4005a0468b000400809cc10001b080241526e80038551ff80046023c7c002429f9dc008c1bd47400762fdde0003808f593b00001081180815bd100024085d0086090d0000608066080359905c25c8024080534b0156e480627d306800366c494c001e08013693355a080f001fac0002a080b66f00018480180c1c6c00545e079c0006081a81b0015e880160862adf00003c801e243f600002035fa4008a1b1e08001e21aad4015c1975fc000a019f80001e0997ec0036080371b0006a88008174f58002a08540ad00004c801c081795900029480e608269bf00091083220800139997d4c803804544c00ba0801e2b01a1c882d003297800d803af480040080058103ade8801e080ca9d0007ec80306dbfcc0062080166907fcd8814248decc001a0800dc96a1d20800c02d0c8003a,
  0x803745007a48808801d0e80024080232f00f1e080140e1c5800120803659003154807e94cc78004608391f10002f4802c27ecbc00640802c59001344800e0fc8b0004608024c5018594813e08003134839d88036080263b00171c836c07955401e2087e81b00008080280802ba9081d508032282b74002a02e498004e0c9014008408035dd00ff448028080368b005dcc8012080fe2f000120802608000710e87ec8040081e2c900062480aa08003b30de7c08046047e74002c08ee440066080050902aad080940306780020da9af8005e080048100870c81589363d401542bc73400b60800955775768820a47968c003008000b5085afc80163ce148005019f6d8001c08028f7001590803201f5a400d008031430053dc81ee0801393009770804608003ad00a194802414f7cc0020080260f0aa384807c08003d16b7b4c81a0340814001c0c7e54000c,
  0x800bfb67236081d623ca2c001808001a306c794800c02332c001c866b74001a078b8000b80801807001b90808a080006708000e34837bd403c080008b1c27bc8048080092300428480240c7f14005a17d40801e661167c000603e760003e7ae984000608fed800060c877c001e5cd670001c0800fa702b4888002080fa9d00112c8012080033719435081c20800281005f5c820e2f3c1001ce083f3c10001a48018089cc010000248032080061f00736080d00802cb7001380800c080045d04edf88006080015da6f194803c1a4474000809df9c004086ddbc0002049870002e0803469005dfc803e080020985d5e8807e08001852b27ac818a08007cd04390882600809161001568807846e5380004251cd00036cd737c0144bd209401f4033d1c008a08042610080c0801e0aea240090209e34000a253170001e08002ab2998a4800e,
  0x1bc86c004e0cd4f00022a0203c000c080a8fd0024e4801e117e58001a080026b060cac806c07ce44002208ae82300001880bc0800265085bb080827ac22c00bc0800fa70210f4829803bb74022e0591780014080056560f400805808039bf0068d080186328e00012085245100003c800c0941d6100000c802409c0c9d00000c801e08003370581a080148a1a080054080067f003d708106069d140216080968f000a6881885ae678002817d2e800020ee744000c0800b930dfb8c800a08013df00a428802c080055100421080540800aab009568800c34711000f6085646d00024480fc019f2400fa051738010a05885c00d817d16400ba86c0e000dc0819eb300016880120286bc00541000029389a548006080008b1e0b10800608121af00384c800e08003e50794a880a2095e5f9000014806c0800dfd31b13c808e4f1cd001c221a49402a6,
  0x36bd8011e1fbce40006274890004e19d3dc00721fad90001208005c9015c0c802008066b90004b480880800295080035f02ba65004a08000c7bc4c68806c08008a590d7b08096080082100df0c830608089ff0004e88324027f5000be0697140018081108300296480f208023ef001d20806a0801b23036f24800208013eb15a7f8804e080e7cd0003d480040612cc00240803ba5022e0c806608727690001b0801254d13400b608004a3005380800c5ef8b80006080033d00cf1c8046d8d0b0003008056e70005d08066080002b2e93d480b6089488000a04e09c00240814a17002bbc800e08020ed003440804608411350004bc80fc02058c00f80356b401560800581024aa081aa08c8ef900001481660800a750c9a80801ac6d4ec00221a07780042080074f10464c80440800959003424804607b5100032216b5402bc10d79c00500322b4004604b588009e,
  0x1275d00012080079d027434802a083212f000368801008001c1015408801a294e14000408000df02f25c800e08198d3001dc080880800281398fd0802c6d8de8003a081ae27001be480960800c770025f8829c08000e3633b8084c808001bb00f710804e080491f007724805809d9f8d00000c802008001eb08002cf0131b5003a08075e5000f90809c080037702e36880246d9110001208003970229a4806008069c100c87c8006089580003e080064918a61c807660a608001806ca6800e408006a10047a0801a080183b000d1c803c08001378d7f04800608034bb0038488040080a0df000768805c080011b080017f18b87100180800fb50bbf0081fe3660bc006008004eb08005bf008085000a080003b0c6cf0806607f9ec00020800a855175a0800408000c108000d31683a900068507f4004a082a26900009880640802add0c609080720c140400d8024294005a1e718800d41d830000de0e42cc001c08000df18e30480c608050d5008b808014,
  0x9096ff000034809c1c7ccc000a06c21000180bd4e002ac091f5cd00001881320a256b300000c802c0800ed1016bc4802a08013f90bf368805ebaee140074136fc400a80805eaf000494800a1aee90000c0f2658001403d7b0001ea591e400040800f4d00216c807818fb94003208057a100b9f880780801591001bb880ae0214cc002a0800dd300c2c8833a08000b308006530205bd007208001a57c2f6080260809287000cdc800a0800167410940803e0c74740004040e9c002042d27c0018080ac6100045480040801d7518ae54801408ed07300004c80f608047e1000fd083ca080a673009684810a08000b3017908819c2a06f0014c175ad8000405d150002a08019db000bf4803c1b5db40012080010103a740800e4fd7f4001208002872b3400803a080249b0033fc80ce08003fb00ead08046080150500255c80120800e17001ec0800c080064900b5c88068080009daf93788054,
  0x8027b90eab808010186960001210a7e4003e0844ec7000140808ec9c7bc00060803a6704ae08805408009590a56f080205e03f0003c0804555001618812c0804165006ca0822608001e700848480260803703004a788024080018503b80080a6020a24002c0802363001c5480181063fc00346eaa44031e08017a5019d28812ed1e5dc01a8992cf4005c02d1f40090027fa400120a3720002804bab0001e05ce5c00120ea8d0003e08024670fdb2c803c47e4b4001c0ac4040020043ffc00240800a67001b34801e08004939122c0803408003d103eaa8801e08179fb0013ec8044080010d08001390a379d00180804e53004acc81601dd324006811f014004208002f9859790802e08001fd0800397020ae5005c080f637000284805a08024170266188238080079f007ff8809608073e700d49480181f43c4034e5adf20000e0801df507f03c80240918bd90000148030,
  0x80215f0aab8480222c47e00012138e7c006c08009ef8b104c807408002a579c66c801e5104c000640814345000678815c047ac0000807a35002e60ce454002a080b791000210800ea080c40006ac79c80018080058f73f5e8804c0520e0003008002bd316a40801208205930006cc802608020e30e729081800800137080016100e1b1007005133000260800fbb010cf4801008004a3885a8c804209bd0001320b32a4017c080052f02993c805a0839b63000050800a1cffd400540ca64400908fd264010a7d3b00008a09c994027608002330223008016080a0f30028a4801808003d120610c8006080317f00157881e80bc8d800e8051078024e089f7390000ac801808005bf1e20fc80901c57f40082080ad3f0016c88006081b03700008480661f1490007856a54000140da638002808006ad079608802a6084e400061525080074,
  0x800cb911c080800c080bbb10010b8800c019c70003c0809151001858800c080195b024740801008003e500ae6080a48cdec8002408013670041508094527b9800b6080c86b00097480c6084b0590000b0800a0af98c001e080763d0082e0803604643400020800083047c9080105cd690002a08000b5238c4480660803901010dd0802c09c5a802589a920806781a0de800420800a7f4e352c80046c1a6400067abb6000303f2700000c3f87480050034508009408001cf010e60800208052eb0336bc800c0864040034066bf400cc08000596cd9ec80540800a7b127d64800c080050b57edfc804e08005ad020838805c0806cc70004f080280805e75000660809c08005b3144858800e0802141001c6c80a6236400000c0808a0b0001f8805008006df391bf88078080014b00f548808a032fb4001c02481c00fc021da401bc080383500582c813262a6d801ca,
  0x6e9d64000608012c1001b9880a60805999003ffc8020084deb70002d4816608008ad0e1780802c0d22680004080416b01f3e0800c022308045ea989dc01b0080d3fd005b7c8036083104b000680801e178afc00a006bf64008a0b9d3000267f09cc008408007d30080e480300641a4000a0802afb0104288012082499500006c801808000df02cd3c802608063e90058e88066080649f00c574802808006492fa26480aa0800c95003208802e026a3c0018080044f4712048038080be9f0094948022080058159ef088132b1003c022208019450065d08030b55ab0004808000ad044dc0860e0800713054f34801c0800eef0021cc80020b70309000008800422176000360831cd500009c800844357c003c080058f0e7f2c802a09d538004823a1880094022860001e01d43c00140829cff00029c800c1f78640018080746b0045ac802208002f5005790800c1edd58002c,
  0x65101c004808244f10000d480fa08004a30c3cf084d00800493094490805e0808d230003cc807a0801d69009a60801c0768d8001a0802303001ab480301b12ec0094b157240014834b54003a0814f5d00099080aa080012501508c804208129070016788024080010d0163f0804e19ee2c0282080460902a490809a2dd4ac001e08449c90000608056080005915c99480460e30580002080e4010005ec803a04a1f000500800a99a8ecb0801c08319af0000a88038080056502c4f8801e249d4c00047b49ec005405226c0024059e2c0098080800f000884855c0941dc01521bb728000450b320000e08001b103d67c806a085041100003080061e812400025537e00070275dc000062af954001e0808cb100bb08801831afb8005a0820d710009cc805608004cd01d5d8805408005c9004f4080460848cbb0001bc800608001c12b2bb88030080006d0238088032,
  0xb049e4001a21b210004c080664700a48880a408440e10001f08436082773700006c80ce080062b02655880040dcbc0008c0803f65002618800a0e361c007e2fd1f80060080069d46360880500e8448004608007792349cc8012080079d1ab428801208b1dc00500801f5105003c80ca34c41001680b1a20002608ca8c000c08374b300004c806608006df00d19080100848bb70000f08020c5f51000660a8f4c003c113354006408001150133d4800e0224a80004892620015c020aa8033c6596d001741000119cf730880c2080312d03f8fc80f408011810052ec813a029818003c01c3100012081337900067c800c065f2400a80800e7100de1c8004019a1c006201f02800460800b2900647480300faa64000808009f741d57480780804d8304051c80820802b7b0010c8801e0800e5d0074ac800e08012cd04697080160858ebf0000548038,
  0x41db402ee268d7000b408100a5002598801e11a1740038080018500a8ac801e080009d03b9c0803c08000c7025c88800a08008c3002274804a1b5ba000060802acd00a5dc803008232630005e4807c27417c015205da4800de08009e300223c82ec0800e090567fc802a03c39000b0080152908bc1080822cfacc008608014e3082f4080d21a4a54005808003b308006a300756d004808002f5008fdc81100801a2d003d4c8076080fcb50008d080f8077060001c0801acf00f6a880b40801021125c4080500f03a0003c055598000a34a0f4002a0b69400044da726800c008003551dd7d8808eb9106c0116119810011860e640008008032590043c081c80803ff1002a108198042500001008002690142e0800625592400320eebd0001c080006b08004cf0294d9001e021414006c05213400a82a42cc0014181db4000c10219c0058,
  0x8c4327000018827c080038f010e308056080a42300190c80060802bf300a5c88022080016f00cd44800e2a3ab800a6971d2400741c0bec005e080039701654880c60800c890227c4800809d6ac04eac6ec28001a082cd3b0000d4801808007ed007dcc805a080015b00e7a0800c65a518001c6e1d50002c080017f04edd8802a0843f790003dc806468f7e400368c9310003212dc6c002a08104f90025a880302ba8e800220801da501c95c8030995ebc00202d46fc00a83253ac01620841ca10002e0813c08235f7001338806e080c367002314801c02ea1c001a0e276000e20800fe9002454809e084ec950001a081000800f670184e0815e08030fd0006c4811e02893802880806f3d0141d880c80800ae70058788018080293f074ea880160260040062080285d05b7388028050aa8001408016550013f080104772d00020020b70008e5d92040084,
  0x826c0002408003fd997d08811202fbbc002a08009ef2f46008042080003b08000958437bd00ae0809bcb00102081a0080003b08001fd31c5e1004808028d900dc7080a6080021d11181c80501ac344018c0211940012b5b8f8006a086cb63000054800cb8428c0030d7790c0018055b3c00127de3080018080014b19681880185f8de8003c43c890014008007cf02153080ba028124008253bab801b808002b306caa880f60da69c0004081efe500009c805a062b20004e67946401f40cbb3b7000004821a2d4128005c082c700124025998002602fc6c00103c798c002c0802185020024800636f72800ae08001cf007eac819208093a7000218803609115c0066080010f023d20800a08009f7001a04800208a6e80010080047f0560288048081133b000168801e0800e6b030da4800c080092f01d88c802408053db033b64807e046b00006c,
  0x6e1d480024064000001208001851406ec80523c6f18005a08041f300198c807882bb1c00aa0801cb7007e40801c081039f000eb8800e10ce8c000a04e558003c75a7a000f60800371021c0c800608020270113e8801808006070027788006080015d55050c8086080281b029320806a080005308000c103bab5005a08031c300472880f01280280014068390001c0802a5f081408806c0e808000020802da902eae480346a9fbc0012080007f02853080960800071059f7c8012080013d01a9a0802c08004d51661c880401275a8005613b6bc02ee038b40023a05e33c005e080071f03e010803c0810a4b0024d880660c1a3400122129e800661e5d84004e0885c000660a33a400720824ff1000ed0800e27dab4000cd1b6540034080230b010c74806208003e5080050b004011003c094d169000028805e1b122400382070c400040803865000c548062,
  0x3766e80112085fc6b00006c804a08011f500257080fc1441d8002e691554008415f33c00240801a93102f3c80360593a0000608001af120f3c80985c920c001e350a98000a080f5fb0004ec805401de1401be080150505de30845a03d07400420801837012e58804a154a54013204b8c000fa080026b006324800ed5c8500040080521f000570805408000b50f6d9880a254b5a400920800de7368120801c082e015000138802a140c1c000e52c6480030038308006a4a2c8c00320809fe50001a080181bb530001c080009d0a7f58801e0811333003f84803c13e0840030085fe7f00015c802c1bc9a400960800d810f5060819008008f900b4c0805a026a2400b0292f24008e0816685002850804e080ece900063c801e80ea8800e002c3c8061e08009ef01feac807e08281330001c080060803437008d7c802808091d9000ce4800e,
  0x8002b300b3e880fc080e3ff000db0813a08905c50000ac850a08008c3c199888126080038fc5c4ec8028081f6c0012080033d00aa288032080a987000794803a080008b08000ad16a6d1009808002ef0206c0801c08007510032588048654438000e13fad4009a08011630e9e68803608156bf0003248080080064d011bfc80540237ec006405bb0c008c082d01f000134816801fe1c016201e3e0002204b50400e4080009702001c801e08029030a5348808a08001b708001f701ed75003e06c0980036055d6c047a0d4a0800ae838904000a084c82b0000a8803616ddb4002a080018508002230149894002080201100c5a4801c080006708000a304778500140804a890259cc802208007c9159cf0808a08027190077ac803001c8cc001808013ff008e748006080585501ad60805c0800611005c38807808064f1018b08801c08000ad4d328080545713f8006e02008c006408019992020bc80260445a800940809ac70003c0802c,
  0x85d1c100012483cc022994016c834b940014080298f0076cc800c08005d511290c80820800a99038748800c0e32e00008080a7930064f0804803484000824015d400da081cb801ae0801ebb01926c800e0802aeb0045d0804c08021b504a6288014080017f919970802a2115a400641d6f940078152f94006214fc800048020930001c0801efd003b8880180800f1706e1a8803808019510138088066080adf90035cc80e20801e6d018a0880fc082d8330002d0815862d7a0009c08008dd027b7884440803e87000ee0804608000d301620c806c62082c015808139d50000ec805a080149f23009880100800469c09a68803283089c000a080029502b5c08054080020902602880240800191080028d0523510030b98d70001805f1c00014080067f6918f88034080059906e2b0802c0803dbb0063988010086d4800cc0804c57009a20809008001df06df8080027a1e2c000601f9f00034,
  0x3ba3800142085058100009c815008007ed041934807208009ad043158825e0801a89023b5c809608006cd4b0bd0804201ff74005008037030090d480ae71111000342a55f8002c08017cb0a4890803601a684000638e17800540e13d00090080013300c790801e080854f001ad480ca66ad4000600800af3026e80805c1dc9a8008463bec001fc0918ceb00001881823f9eb4004c080122b01ebc4806205cd98000a0800e27009bf480420804f8500495080fc01c548000c085eefb0000c084200806b89000d808042c53274000808001cd01d11c8058080017f08001990114550014080055703055c8096080644f0004d8800c080357107cbd08076041c1c00020c63a0007808001371bcb90801602a744001a0800bcbabeff080220800ae70026f480780801b83000aec805408003e51e6f6c8006080c7e100091880f8081b451000e988006080029301c49c801e9709d00054085e92b000038810e,
  0x80152901a8bc801ea657c800540800dd30b7120803c083a55b000048801e043e2400a8080078d999d14802a0c5dd8004e08008512fb584800e080138b00c610804e446e9400060801091043a6880041ccce000da08085db008df4803a06da58005c0800371080068300410101fe080ad3f00c38c82ce814788000c9f51f00012080337900108c805008013bb01d7bc84323de0b800d80b446f500000880040800ce30214b080505849f0001c236748003608033fd0016a480060c71a0000c28492800c69889740032a8da1800b49627100040318ed0000808011d100bde0800a5869a4001e08004eb042210803e060e54006c2fa6ec002e0845ea10003608038258290001c371c280042032ebc00662cc0b802940fb400000e0ac804002e0801e250488288020080060d165268802a0800043093b44803a0ac3800080,
  0x80280d021f00805608052bb033f74802e15c7c800960800d3f0f2f1c81200800623222b7c81440800b6f2fd09c803208018b9000a60805a3d301c00240326e400162ef42800142b93f000960468ac00a00800f6b28d4e48134166d5c00f40801085003a4481f40803aa500047c80340807d09001ecc825e0800fb34f4688802073f9e8012408005f3d7f400804a034a2c004c0801f51006e1c800e3ba2380006081f69300061c8064922af40018080ac7f000774807803fc54000208003b90049c0804005a84001141a58d8006e0a1a2c0018081c3b500019480cc090d0402080799a400e61341c8003c06e1a0043e080543700034c80ba080025f08005a7008e310058080003d08000710cd98100420802e3301914c8038080159100215c803402e52400380802c770238c480720800d3f08ff30800c08089ef008f08801c08b9800012019f140036745f500036,
  0x8016b5001274806a0800c89579ea0800c8fff28001a26dcc40034080006d13b56480080800dcd001a248036048010002808010fd005b20808008003a90055a080460800b23009ccc805c031384001201fbf8003c263680003a0832471000084821608010c103e5208026080014b011abc803a080585b001020800e080f7430005e4802e0802cb705425880060845c9100009c804e0801459004e00800608000710800557023725001a080187d03e54080040717d800142fd1700018080002f08002cf14b8e100b208112210038f4808008068ef008e4c83360802665000eb0801808000bf020960802421a0e8008a08021af00169c809c08006bb0368ec8460080250100d254801813b57c000e080dde9002740807604086c006c9c0b4c001a08177d30008a88040069e28002c0800df30054d0802808001cf01e2a08084047fe8002ca6c040001605687400308a333c000c0254040018556fec0036,
  0x3d26fc0054080010d0638dc80620806b410137e0805a0800061080011594f46d004e08000df080015d11497100341bb2c8005408003b3005400803008042c50030608096086844900015c809e0b3c6801621856cc036473626c00063ccde000861f76cc001e0282b80010b5e978004808005cf0a01b8801e06032400264935a00004cc2208000c080010708003a1036901002c08079b100cb7880641d2620003cab80e802fa080003d1e828c811a039b4000020ef44c00360800727005030800a08001cf0800209011695001402629c002802d9e40084080068306e514800218d868004c0784e000141ca3f8006a08005150ec3948036081e2800c87d0ea8002a08097870020e48102084f6970000d080061059bc0168080018d013c6c822c0800329080042700729d0012080013d1e7248800208110d7000154803a577f8000728e0e840192080064d00ac6884e2,
  0x8005d108ab4c8044051fec002e080040703d800c29c0800e570013a8829408134bf0003e081ec0807ba901584881a4080098506ef80802e080366b0030fc803c080004f0800265030e95003c0800a3d0038048062080005908006f1044331000c470ab800e4052130000c08df8f70000288028087021d0001688054080013303ee80802c08004d529e8c880400802add03520880120453e4002a08026d5054450802408000df5c73788018076ba8000cbe27e00006346b9c00320248b00064080025101786880540801a3f02604080b0637ae0003a16bc840216348cc0002a01dd5400a433515c01aa030d10041475a318000609313c00820efb9800120800fd101dacc800c09ecbef00000c804e06bc40000808002bd154910801c0803703010c68802c080166f018820801208005290042a480046e70b4010e053f5800ec696400008a119b2401380800af301070c8058,
  0x3d144004608000e308001df016c39003c2eb5d000ae06f42c00260e61f80012080026b0cb494821a08008a5005850810a08012bf00a4bc80040800c6d2f175c808401c05c003e3fe3b0011414823800346c750000183eb5f0001a0800419008ffc8036080e6ef00035080f6080013303109c826a04d2700040080080f00b7908084080011502c688806e08004a90778cc8010080164500927c80020809c5f002a38800a0a8cd4700000c806c0803d730041dc80306f35f4009008000a7096e6480380803c53008984851a09714d5000018805a08018eb001f44800678cfa8005a088d7eb0000b4805a0805d550240908002019f54004e34dd70001608207a9000084803c08444e3000414800601d22000860f1a5c0042080062f2423f0805a0800eed18311c805408001a3011174801c79b0e4006808039fb00115c80425c8988004601bfe40012080052f03c22880140250100016,
  0xaacd3300000c807a08209c30001b880349508b0001208000bf0838748032080013908001b7036359001e0fd99400ac23d90c000cbbaf4c001a08003f1115dc88018918308000608966b5000064801608006f1116b80818621737401460800fb502001882087911d80002a607d4005403dba4016cbebe4c002c7bebf400b208007551c4b98800c08005bf007380806e07372401200800e9500321480bebda8a80026262d14006408000ef06fdbc801a080a3310001a080a003276000320803215022c3c800a11c298006c05ffd0002a083b7830004a48018028e84000e0291100010080111508d03080420b89140080a33f9c00fc027c5c02f2080b46b00021080720805029008454804408a3e11000064837c08004813d9b0c801a0800cf7002f18801620e6bc00620a3c3d1000008809a08000d3022eb48024bf862c0050033cc4000c,
  0x877719000094802453f78c000a784218000e02813c00040acefc0014080bbc9000acc802e2441a000420801bef039b3480120c1e7800860806ebf008834800a0802d4d00e898805a117f5400aa05fad0010608041ef0216cc80b0019a8c00ea0802dc50004d0833008022090104f083960806dcf01696480728ff6200048660010001825f5a0001008056710063c080a80e0310001e0232d4001208634130000f0800c07774800480800dd3017628806c17181000120808bdb0003fc800e5530d0005808001c15398e0808c052ef8001c08003e530b7908030788eb0000205d67400460800cf142bb20803208002bd00a56480643eabac003c08031c306f9b482fc3ed82403c00853ff50001ac81a20803feb00f90080b008312ad0002608004080010701a17880380803a4b00b908804608002650de65480248e6a1c003808010f33ca85c801c,
  0x802be70c3dc0801c02cd1800020d8b6c007208040a3002ae0805808b676100003080563c9124002e3ea6d80018307218001a0271ac00f40800bc300248480f20884b810001188036c56e9c0040081cdf300015c80140827767000344802a18c1d0000c08aa2802220807243000574801608003a10082c880720800f9501a3dc804e0802197005dd88066081c79f000aa48018080158f00ad9481ee2405f00120082bced000730800c16c598004c056100002a0807f31000b048012080035b0049388020080009508001f301e899001ed4b4bc003a8667d800726b51f40044080013308001b10d2dad007c8d7554006808043570040648016349338014008028db001bf88022080cf1900036c801a27c040000a0806a37000474802a080010108001fd024829007408018fd08b43080ae080187f05c71c854408028d5073b5481ce063b100102082ad2100065480183182940008080eb0100050c8084,
  0x7f3e400100833bdb0001bc800642b65800240800337080059f005191001805fd0000143072c8002407fd5000ac08039bf00a248806256f05400640800287024c8480ae08000c507d4f0812850f0000532065d2402583c300c0012080d0e700316880503f0f3800220809eb300020480020800355026960808a08043bd004f0c800a45ce58006e080076d0065bc806003deec00344ffd940020da4c5c0048061b9400229905a000020369d40036080032bd478508078080812f003a4080b80800e270042f0805a0802f57003dbc80180807fcd010e8480120c73080050c207b800e4500ea000160811e91002f9480f81c061c01e42f0bec01020618780582d1fc040026080011b08002f5052029000a5417ac0002826bd0007208001250243dc801e08001cd039f7080421785a4001c279a14001a080079f2a20008060,
  0x6fef58045c0800be1178c2080448114780064020f1000240801ec1099558801a082d4af0001048048080a3b70004f4801223c620001608063eb000d8c807e08023c9042738800e0f0814000c44b96c00040805c7700ffe48078bf2e24005a0801f39009ca8800c08001c10e8800806c24f528008c1ca950003c0801e71149488801059eab8000e08000b51852c4800c080de7d000f148018083ef4d00047c803608006b9780ab8802208006231b2bd4800808083cb00fc448084128d440006080bb6900044080180807835001370804601f974004208015110f2a00802c172fa800d2b98684006c8c77c4003003b9bc007805527c04b4080065b006e9483f0044cdc013408000ad0f38ec805a081d9dd0000b8800c0579e0005a0800a9f01d72c8016080385f0097808002080d8fb000bfc8004080047f4f54ec800217bb50004008004fd00d470800808025d9000b60801e,
  0x64e7f40016080cf5f007dd08008c8dca000a80800c31079790816008000496d20908002075c8c004e080038f194bf080f428e108026c0803a13011bd0804634c6a4000808002b30ab2a4800a08000e90800649022441003c2b9248000c08056d5000570806e363a7c0094080033b01dab48084d49ba400540809fb300156c807841de4c0252700938016e0802d490007148002489388000c06f2b0003a0800059080007106741d00c00800ef9050b44800225a158006a0378fc00321800007ab7fc080961ed4bc00660800a8b00401882ce08004cf007c74805425752c00560801c190059d880124817a400d208033a1001c108004100006127d188803e029ca4003608011630041e0800c01be68000a08000c501f3ec804a080fc410011e080124c942c0082033ac80008080903b00c0f8804008002230082f88024081aa2900096080620b8cef9000004817e34cce00324,
  0x8010e70071d0803208021fb058bd4802e1c82700026080057703671c805208c2800008168c700016085a40900012c80141000071085a5c802808028bb0194c4801e23e6500068089e249000040803008047cb0003a080e40c122800340d281001201f4550029c041af803b201c1dc019406a30400040800bb702d0548056080ae61009578800c08003cb00ece0803c08654a9000028801c08000b35ab7f080200800167031510802a03f3140030080403f00a5dc80160811771000630809e080064d2ae5cc809a2b7220001a08012b50066bc8070088f4d1000024810e080100306255080240426d80024080001f25d9a0802601f2a4001cae31d4008415405c0024081a1470000fc80020801549001a18807c0c2a90000e9a0d3c004208034af001970814a0805d3d000c8c823a080a82b000ab8806c0800337013a50808402de18003608632ff0000c4801008020ed00879c80b0,
  0xef1fc012e02bae000780a2230001e59d584000a0802849001020805a097fa3100000c801a93a05800761f785c0038061e8c00d008001eb1106048114cafcd400980800a210433dc80d009b19c300000c803808002cf07d87c810c0802c1703b72480a808238670000b480140801fb50ff9c4808e4cc3380050abfd78008a841c6403ca08001bb03462080e008006d3006760810ccd86a8002a11864400260a52b3500000880421c88a400540815af1000f74801e2fcf800100079c8000a40379a8003a138b3400020803c01006440800a080253d0047dc802605c120005a02830c006c0939440070369f8400e40b7d74001ea80450001e08007c30026c482e4708844020e5cc4900062080c20300157480a00800b0306ca44813208002e757f138800e0694f400121c5ae8001603eb140066,
  0x6ed78400340325ec0060080037700819c802a080153d1ee1d8806208004d50031c4806408579d300003c8086060890001c080f8ab003438805c080bc33000740803699ebdc000c602764000c2587f400120825285000280811205bca40038080232900f4c4801208002390191d8807c0e2f5000aa080009708000e52afbe5000608146a1000110800408225c500127880bc0801607034d5080520800f4d058dc480440801b59009a4c82f8080d51f000a14800c0eb14c001404192c006a080003d080009d0617410014080fa43003bf88004080089b0032d080143a2da800420800883003ba480161966080012080b89300a32c8042080b49d0001b080d266072c001808676c0098916c84002a1ad1e800100d777800021639c400a214653000ac08018a70114d8828e09477c01d60800a8518545080240800481008df8810008002c516f788803208040b10182cc808a0864b0009a,
  0x811a4f00018881c27e1a0c01c204ee0000480800eb90120b081fc080038f0800409010cf9002001e5d8000a081297f0000cc804e08c324700004880302360b8000808064270032d880100800e0909de78800692f9640014082eca900010480182009440022bd3930000627bdcc002c03e2fc00100800ec342e07c8072164958019202f10c02c6d304c8014a080a8550001f483540801db7004714802a08e82a3000068805e3fbbd400200804fcf0086748040500cdc0018080083f05a114803208427e1000038805208013df0042548002271610007e0804679008d3480540716a40064080102b0f480c80240801af301851c800e080245f00166080160397d4000803e27c00100637140056bed128007c08008230152a0807e08085b7006d44801205bb0000300800c9502e4a080cc0801021052a28817a0800281b5e6fc817a4bbd6003360800277017ba481b8,
  0x8006410128b8810e01b77400200b7be4001e67d9e000520801ae304479c800608004cf076110801424506800700801d3901a538806216943c004e080b69f0015f880041a3dc00020080673700cb00800608003cb00733c8022082824f0003908032080031d08003c7005f6d000417f9c4007e0359e8007408000a70f316080180800517310490801001c89001e008001fd009ab0809808003770493a080e4499288027008202930003f8827004d52802e60800c2f0014dc803208003d10054388072c40fac001c02508c00aa4d11e8001c8f46c000080803095058c3080820c282c004801d7cc003208672950000288004b6dbd00026039c44001612fca8002408001b702cb50800c40ad78001e080016f1457ac801e242b20006e223784003a080015b3a6290814c2e1d580012080032b014d5c81a208002bd015930821e48286c0066,
  0x189d880010084c4570003188072080026b019ee4802408179830002c4801a08016f900da48801601cb6c005019885c05bc05bb6c03e601e1d8002a0816b1f000d0c8004080121f00bf1c801405019400060800859b3e5e88040731ad8006008001bb1985e8804e080238308b53c807213f9f80032460054000a08100510007b0800610d5140002989e00003a080980b0060e48020a72eac003a084ea3f0000d88006080017f2554ec80540804ac30005c4803206bd400022c38784002a080366b056da880bc080179f26b13081200800fa10225b0801e08005b309734c8028080078b00353480362d24a8001a08000950b127480041ae68c0008080183700102480120801af301d128801c0807b1d015570805015043000a20800f470033a482280852b3b00011c84ba093c480078100009d6b9d488008080006508000e36dd4690022035d6c00625b8aa000523618b40042,
  0xdb7ca002f80814a97000ed0800808001b70d93a085d00801b73041680808e524004000c0815aeb0000fc800c080026900d4dc800607c0380014080005916c600803a080276d00a4dc803608007c300de6080060801bd90044f4802c0803f410480f4800c0800503049aec80100801b25003f848008080097100d8bc809a08057e5000840801e081096300024c8014080085302968480ac08af03d00002480180c0f3c000e080163d009c8880700829ec10005b880680ebbc8000604e7fc004e08001a308001f302e2e1000603175c00ae023b8800a20de07c003608074a70153c881bc039bb004ba0e859c02d208151db000278804c0800f25129120801801a2b00018ad9640002a08005090092f4801203de480014084323b0002608016059b8c002c08017e10b54fc8060080051b007c24801207d8d8001808137350002688028080a63d003e88804408145bd002e9080040801607172a888038080052f02334880a8,
  0x1612880004135c300006080010108001b700f41500141a6a04003a3c0b88005c08092e700391080600ce450005a2dba04003c0843e1900024482641cd0b4014a413e7800700800097080052f02c11900060404340062080062f0028888018087538002e079d940048123fcc00500808c8f00c56c80220802479004608806c288000000812d9f0000a3451d40054081f6b5000ef4803608393dd0001988032497054002edac358001215ec3401c811e8e4020a08013670012c083c80800347080060700bff10028082563f000060803e08060ad008e6c801cb89eb40014080124102261c800a081a17d0001b0800c12a278005ac1da540026080051705bf58800c0b14400034afea68002602487400c60800e5d003e0081502cba600018080006b080026504ceb1004c080014b0dea68807811f7a8001e033564001a0418e8000c,
  0x45b880014080033501ac308004215418002004902800220b814c0078080198103bc6480145519cc01081a69e4001e080ec290002c0804208003a9028f048016080009d08001cf09777100ea0198b4001e0e1d80007e08000670800175348ce500020804e8500568080e4a10d38012c08001a50e9f2081da08011fb014f7481da076aa802222f4d6c00240800517020b0c80160805da9019ec0806c019848005008929d100002880940800c6d050e2080d8088a29f00003080789e7c00003c0800de73eb1b880605213b800f2080065b527d14801c080013d098f1c8098080694900052c801c080006103a14c80482d6c3c000c77da5c001a0cab98001e0803ed70036c4800a080002b071d18803c204ea0001e041dfc000c199884004e0386d000f00800cbb002df081da080051104f7348006065130000e08108eb00477480722a6590004608039cd0010748326,
  0x1000029aae4b0801808018f50030e0802e08002dd1e46a4803e0803b2105976880181a95a800180831bf70001d8800c029db0009008000df021fd080601d083004e4080357b00fd38818203fc74001e0800443106d08802808006d9627d088024080133701b450803676ed44001e0804fcf027ca880240801af3006ba0804a08000a708000d33e0645008801c3d4002ca2938c008e0801b47000ac880c62194bc010e03882000b63ccf1c0004080e761001ddc809e177970001c86fbc8001417845000120800065080063d0499dd00721feae8001008006fd098b68801a1ee7c4008a08009436cbc60802808000e3060b1080b40800e9500226881dc08036e9017ad080100214b00116052a2400e4080040907001c800c082daa9000184831608001390a22e8824040c93800d83c415800120803cf7000bdc800203d1c000240800617007198806408067030096f08044641d080028,
  0x800e7d1da6008030130e600048082e8410004b080660801ab116b15c80f00292740062080f60d003160800c490e6800ba37f09c039cd08b8c000a08026b3001f0880d2aa7b7c000c08005a72dcedc806808160730000bc80400800c1100a7ac803005be3c01ca08007551820f881920800853002954801c0801e710215c4803e0800a9f02071080180809257007fc0801c0823d4f0000a8805a09386cd00000c80060803cf100793880680359d8000a0802821008634806c080001f087c6c801e0801fbb001950802a08002d702ad2c802408301810000cc80201d1e9c017a08003b341b10080180800b153ea3d0801c15aba8004e02c90400ae10000492606a08212080abdd004954815a080021d3bb218803e06fd24002805c88c004e0813fff000f608084080155f0055c880ae0244bc010255c608013207e2f40060080a213000204807251e49001dc10c418002e0801c4f0030fc8026,
  0x8033d3000de480362c2d000232085f0b10001a4806e7079c0012c14d27800540800e752760408064080e9170004f88012084863d00009c802a100001d8b27808062c1817c0076080386f02b4d0800e8d1cac00d00a140c023002b47401a20800755418110806608000e50e0f94803c0811d0d0001ec80627b077800b408006ad24d100800c083029500017882e608011ef01967480c6080041b016950804430e1e8001c0801ad7023f708024693d3800080827b9500047880b20232bc001e01c908000c1413c000200896f3d000080801e3429c400044a208c00201c636c0030080969d000a3482021a0d18005c4900a00574689598003c0811bfd000780800201c72c003c0b2ec4004244a380000ca75cd800a2080004708000ad0966d501ce08004932ebec880460259ec004e08005d5011a60800c95824800140802f4b0385608010,
  0x8026dd002104800a0805551003d50801a94214c00301eb624019608cfc71000030820008004eb2a689080460800e5901188c80181d3e14001857074400b0080184d0b9234801e08243af000158800441bec0006e36c3f4001e080193301aa3880360803ae1006604800608027ef005d50807e08006b9045f3480120800527015850800c0830289000058804c0800119080015d190aa1007809867000140803b8906aa188048080b28b000a5880ee34e5f40104080ac630003d480700807dcb001a94802a0805a13011e2080c80c61300132080017b009de483e208009c7078d3880180800089080008b28a4490054028a10008008000b508001c1081bf1003a08029a703dfd4808609a0d0003c08023350083088082083f9bf0004a4808a08001b7997c8080720b6664001a08035710707d8801c0802c09034b308038080146b000bc08058080265300075080380802077039d6080524e0bc4002a0806ac900a5188008084e96d0001b8804808015d7007a4881ce,
  0xdb9928001c0801871086100808608007b5073fcc805a087e3d9000040800a29055c003c0ca26c010e26a258002608045410008cc835208006f70100c881b80800017291b38805a08018fd1774e48166080002908000b31a4d99006808069a3000958819e08034d30061648082257ce8000e054b6c000c0817eaf00086c80280622a400c80800de70815fc801c0435cc0044199c7c003c0814ae90013c4801e9e43a000a0080e9330001e0801e08130ff003624803c080247d02ff94803608046250009c08018080079f1950308066604b540266019ef801ea416a840056022b280028081773b000348802a08717070000fc8098080a9b1001304815410a46c00ea07fa8800680801369059b1880247adf100048af7a80000c08029f3050b88801e0b0474005820e5cc000c6068ac0344080f93b0008b4814208006a11be2988014081f35d0014f0801601c37400b0,
  0xa050100028080015d028bc0802c1137e800484833b80402083e7af0001cc801e095483d0000288012080b32700722c80060811861003508848c573350001608010c91738ec8012080014b915600803c137ef800ae10000673ed9548030086d47b00012c800c08001f3080047f014f7d0008071e1c00820800257229b60801e08000fb72fd448162620fa0003251b95c002807e0e4001a0800bcb004a388048c9a2580024082e2df0001a08006080134507753480940823c110002dc8060080221b05c0048272080374900050880060801f0d000f8c8004628c4400ba2b4580008001b88004a808000e50130b080262d1604000603675800040742b000d20a5a5c0072460c6800c608003710c321c8002115b280064bb2ff0002636c43c003608008e1001ad8809c0800043080017b14c801016c091518002c080079d0075108064080085100d578805401dfa00014,
  0x80166907d9b8801e07db5c004a0800455a61348837208019ab168cd4833009301c0004bd6bac00060800de5153420804e080044f30798c802408030d7005a848008080164f1016a480420593980046033e4c0048313a94002c168874000a0869e3b000060803c0814e8b0002b880540800acf23afc080200c2d80000a080031316c8e4800e212cb000280804b07000600805412dcf80002080917b006284803408006111523dc809e08013d5058d9083c40800eef010f988008275458002808003ad25f0388012a6773c002c0807e35000d1c80a6080007f0800125027601013808000a73c009083180827b3f000060800e0e57fc00a60800c5f001398801228a874002a31ab80005608bb9c9000014805208003471fda908080496e700004083178003c08017e1000db0803208069bb0085b4801c0bd7bc005008fa4c000a080d3750001208050070b40005a08161fb000184807e,
  0x1b78c0068a204ac001e080042dcf9e60804e0736f4003c2dadfc00760800821025560804808099e50002d0800c070ed8000c0214e0003c0802a0104ba98806002fe6801340802d49005e4080a60810d27000594823a080081519f2008392088a60700001c801806f8fc001008011e7027e04806e080732100ad50802a080121f002f44801645d7d0003208003771888c48028a4a06c0026082f2730007d08004081812500031880aa10c8bc009c046834000c080012504453c807808084af0007348028080082901ca1c804e08008f5005028820a40643400c8080035b0262ac81842608a4019a10fd38012a3cecdc003808025970048ec806ab797b000540802b3d05cbf8801a0800e57023884801c0823821000174800c080006b08000a38a3ded005a08005d5006bd0805a4ec30c022408006ad70f43c80d804b4f400220800745003d20803e08003df6d13d480d2080b4dd000140801c,
  0x91d94800b208007f70c7f74800e0a5098005a294fec0004ae67d400ec084c73b0000c4801c028aac00ec03d57400f63bfe7800220969eb500000c8066516eb8000832d808000a0bcc94016208a7edf00009080020800bb9081c1480400543840036258840000c080a2a90002b8808c0f14b0006a08023f300210c8090080eb090012b4819a056948018408017d512e5e081324e45fc000259b118001833c128008808036e90016088018080013d66c048808637a3ec001e0734c00004041328004e05e1dc00140801bef00265c800a08000f1030de08014088cea90000c8804e01c394006008076df00524c8244080042d003f6c8018080210d00a674803e080c41f0022d88070080009708001eb01ba69023c08004d51318d0828e08e34c000619eab800420801cb7001e14806609b218015a08701770000fc800c080325d005dfc8030,
  0x984e7802c8025b7801a608000fb02d0ec8046292b90001405e5c80078080ced700095880120803a150160dc8066065f380088027d08003004ed3800a20872af900003c803c47cf340084080546d0194ac80b00800755049f1c80fabf2bc000560801297024b3c80360806c05007688804c08000115210d08086058004006608006c502f96883ac0de120007ab0815400640809017006b7c806c080002f11b584800c0836aaf0003b4809208028750056f0801e56942c002a0800fd926db80802808021f500339080660800dcd02eb548032080f7f1003100811808069df0028b081e008d945f000030819808000e51582e08044533b88000c1d2040000c080010d261658801c100042d01df1080c6080375d00465c8032cdf100007804601001ea08027a700707481c804283401460808bbb0006e0803608000ef01498c80100858540026080008b0fb618803601e3a400d2,
  0x100000d080003d43376d0018049b9400040801181001b3c801a08026c30a23e080780802c770372b08018799fc000342777e8002c08023dd01a08080a80857bfb000070807e08002e73874b48022080062f0025508030080179f0200d0801e01d39400aa080001d41b40080e808002330afb3080080ee660005e94d634005a08003f1b8ce3080a808ca33d000060825408003cb074a9880280fd668001a19cd9c000608112eb0002a8801623b65c0002080c6b3000598810c0800859001ce0811016edc0013c028cf8030c056c7000c808005bf3a912080722461b4007208016cf0753b88046080035f078eac800652ee4000060565a4000208000b308002a102a371000ca6ded8001e08686cf00014c807c882294000208c4e710000a0808a03cd6c000a08033a300a3c8801e080254b004c74802a6972d800022d9f94002a0800d010036d080720e50f4009a08000df049fc88080,
  0x358158001208052ab000a5c8050886aa400162413c8003c0800c83029040800e0801c55006c2c807e6770c803ba0fac3c03ba271040002a080899b001f04802809eafc00500674e4002a082b3930005d8807e080138b00109c80721428f800c408165ef002f4080423d78d400321ad9880018080008374b74880040fe0a0002a08017c9000bc4801e081963900201080680907dbf000040801608006a1008a84803c065b4400020800c4109b518804c04f200000e3010dc00841c7b34011208206fb000558800c023be0000c0974e800300800185025b488014431200000c080fb0f005d588012080038f2f16c4807085bb9400e60801f7b00555885aa132fb400aacaba10002a29d764002e08006070ca44080bc0800161114398802a0802195000884817208001b702de1080980809043000a60804646b54c0012080010f028b908032,
  0x8027e300087c80360800f6b00da288014816f20003a0800d8d01647c801e080c6cd00159080e60800bcf00175c82380303e40228082738b000a1484c832a084001408151e500020c802eaadb1000020802a730213d480283a887c003c02cb5c002408000c5adadd48014876494004c07895400387ef284004e12a5b00022085b9a90000848092089c1800240f850000120800c95011ee4801e082ae050001a08024080775f0004b88006262eac004004c80c000e080204706b510806a1d4654005a0800ffb3b0d7880029832e400ee4789680140cb43e804fcaa9a30019808031ff03fd2080440476080012097eec002a08257530000a08070080006db079c080aa99417400300803071002a94801e080179b00a190804008001a311541080900dbff00014080280d00a1488016084e55300003c800e2bf7c000460819ab100048c8006,
  0x16d8f8011c0802f570176e0818608033eb0009a4814a02600003a20537d40042562628002208023dd00291c80120804c610004b0800e34048c00c40804bf7001734803c08274270001a4800c08037c9003d74801e08005f3190ce0800260850c000a0800b2d1d047880cc080313903d290802002aa30002207e95400a80802c9f00095480081298b4005e0810073000270801a055a1400fa08002f505a25880f0080c24d0096788212a5f064001605e7e8002003e2a800044cf9b0001a08184c700052c8024080008909bc4480040801b2302b74c806808001cd1085448192080067f860f38830a080014b082ecc81c20ef160000610710c003201a5300010080001d080029560b851004408024f500087880060805ca7013964804e080c473002b60806008354650001a0801608004637ea20c8002080cbff006cb0804c074bc80014243e500048104d2000160801115003d5c8060,
  0x1ff8ac000a081a08d0000c080560800095080023b018705003a0804a1d001aa080181c8a50017c8c22c800600ad091900000882040801a930020f080f604746402c8b217b400aa04ea6000880819b17000150807e1529ac006eca1fa800cc0823df50007a0801808077b30002908058080103f22e480803c8537e8000808009a9002b5880a008078dd0136088048080599f000528802a0801db3016ca4805a08000654a7de08008080089b00203080f0080116f00acd080b4179e1800ca87e364025a080030515a280813c08007e104d418804408005cb71d28080a00800e3b052a4081c26e1c9c007e0805455017940800608004a3007c7480da053600002a02eacc00c65f49e0002e03a35c001e08001c90800283007d89002403e1c0004a04328c001e1de790002208029c30076ec80060801a05003d208090080341b057f0080660801e2504f344807a080177701ef40808a63b17c012a,
  0xa5538002408274d50000e0809008004cdb2658081f60803c1700c624810a644d8000040803fcd004338804215c8040002080984100d4f081d808020ab086dc080360803373004d7c805a04dd600098d5f7f0022e0800083028f0c80420ccd900010058c500090080007110fdd0801208000f107da84803e833030002403d388000408147d1000660804e080008b08000c102e1dd0030122d0c00728e110000aa0800b9301d3cc801210617804680ef3f801f2d9e494002e27fc48001e18c1d40030856c1400600800aa9015e0480781efe1c003c02eb24001404ebb4004608000c5080023b014d010050082368d0003a080160245f4004e0801723000af88078081794b0001c8805a08001c10caa4c80a40870ec000a76af88005619d294001602a6c000d2132c84005a0801a17107c2880121ab98c00320800a3903c6208006,
  0x8fd3e4005a08005090906188024080011901443080200801f910e8a30800c0802821005468802403dd50000408000f169bef88026082742d00024480c6360e50000c08001df0655b8803c01cfc0002a816aac002808b16a900006c800c0805beb006ce48012020520001a080a17d00149c801008000c145887480181962e400180805617000fcc80de172cb002e4080248511f5b884681206b80006035024001e087b7450000b0805e0a9be40096bf7dc800260801edd10615c8300080228500100c80460802345002910802a5892240014057224003008000bf07a5f480040800ffb00195c803008006170057e4800e0fc250002811c460005a08005bf199b84801208014990086b8800c080509f01161080380d53400022080c3bf002004801208a588003008000bf08003d7017ef9003c080003b08001af0d36810066080118d09975c80068f0d78008408002e38143e0805a85a1240002,
  0x147bf8000a085bd2300006c803c0801597005bec801a5a6838004e34ae2400a0104b14012e0875dd50000a0800c0805ea50079e8803a080003504c89c800e0804dd7024b98801c080299b002640800808001c905a2308030044fb000100623100116080495500133c8544080d98100461480540801b4113b72c8038023974000a067110002c08000650232d881fc0800c9500d6808060080082700954080560801b7f00a1e48078080b345005d748004080022d00c45c801a081d4af00042880180805a13008ab8804008400b10004f880487312c8005a080051702c43c8128172bf4002a084fba100007080480807aed018dc0802e1e66e4003e08107470014f8801208008690141f4804005072400f0083c0cb0002048212080413b00044084d80803bcb000570806e08004a93e4d948054652fdc0118080067f01e81c80202263ac003405de64001e08009fd69b268803008000b50371b8801e080279d0cd4c48048,
  0x80146f0123a080641481e800120800191028c4481941fc0dc00b208001cf0175c8821c0808bdb001290805644c7c400181a50fc000a03924000240801b73000fa8802a080c6a90026ac82fc4a4d4c001c080be15000ad480260800a57002918803c08343f90002308054020cc800722d9d64009a08004bd008af080a8730aa0015e73cf94001e08017b3067408800a080041b6de08480120802fdd0a47f0801808065a100f6c08044150ba8008408001b7782b3082740806011007f08822e080091d3ec0ac800e08033a3021010800ad63194005c08029750ab1cc8030080602300c21480100800c11023cac801e08005fb009b8880145658a002620800c5b830e7482720246b800060800061072934809605bcc00004b8741800547ae71000480800043699600806e0800133019b7c803a13fb9000b0080026b025510801e086b04004605e6080030b0a8e80188,
  0x3bc18008208004ff0997148032420d6000c001d12000581e465000bc086204100024884f2069d5401da0800c0b001ba080640595680006c7ac940018080051701265480200800bb9006d4c809acb0718000e42df6400189bc524007605f1900030100006d72fdb08092096274006a03ee680020080db250014388034aef5d0001408069b5000518804214a014000a08000c7096690802a283ca4001e236760007e03675c00240b0724007e08001670126608134626d88019c022ec0000204019c008e05cd6005dcd1e99800aa08012b904ff1c801c064e3c000c0cc03c00a8406ee4000202401000127f3ad400462bac400020b8bf800030080002f077da0800c7dc3a80036080253101396c802a080139f0034a8800a08002b32ef3ec807893e34c00f2,
  0x46cb5800d0190a5800a8083b61b000078815c0b958004bc08019ab000d9880ae34ffec002c0804de100061480240811f63002ccc802e0800f59001ef08032080026501a2ac80340800611010b24802601ff18003c37532000e808000a32c20b08002080427d00077c801e08009d9033d708030080096b004a50804e045524000c080103d00130c807808f01d9000034801208134c300192880524c1ebc00480816c0f000f6c809e08001af080022d01c799002a378be400463bd8e801bc9a4fa0002a08000bf08000c528f53d0002081bf2f000e9880a20802c0f078b84804e0a7db8001e897c4400421720a800ba7ef4540292080017f042f3080980804409005fe081a20801471000f0c808a08015b514da9880c808004a9014bb8805403ad50005e0802ec100453c803e4fc9780034080028108002e700aa71004e08001b101c23c8030080010f08001bb015f25001a08000615b3f00802208022ed02228480600802f4b04ea44801a,
  0x801ce100094c801c08013df0017f48006080007102e9e0803208140db002eb4800408005d1c7917c8002162bf0005e07bfe400360800277074718802a2e575c000e14d9b8004c06bd00004e0816d39002e44801808026350010ec80060a711800180269e800143ff83000640f157800b008011ab005198809ca50350003a0800251014844805a17b338001e08005cf27fc3c8014574994006c082e4fb0003d4804808070630003bc80ee0803a6d0009608368080215f014f308552bd988400303d8be4004203411800220803edb00162c803e0800a67017d0880040800bb70d158080480804ecd000c30805406bce8003808010a3001c48805804e97800064140cc001e080003d03c8a0801808002ef004e90804a0800241080028d03dd85004608005c90f99f08044080092b0bc188811208040eb00081c80cc8b128c00140a0cdc00060811d250025188010080038f2f69588068,
  0x81673f000654800e08003770800773004ca900100829f2f000078800201e1b40060080335b04ec34802a2a84b0005e08001d308004a3017f950036020178001e0522cc002a080adcb000348800c0800a67013bc0800c080008b08001b102e1b9011c023930002a10c12400c0080eec900029c80240808b210009dc80101d8d0401e008013372e7bbc87160844a2b000068801e08005950c3284801601ffe0002a08001150d1334804809b16c00080801ab10039ac803c08000a30800ec803001f144007c0803c850079d4800608001258f29b080140c40b8003a0800407228a8c803808091ed0002a48006081477900098880163dd25c003e0800b2d06b2f080c4081ad3b001e78802c08049df001eb0802808007cd4bf1208026128c8c0076080340f03e9b8804a080050b00de4c8012055390007608008bd00998481e80829f33000a0c84b61aba1800d8677348017401d870007e71d8cc002402e24c0024,
  0x808a5b00120c80620802a83002d80800408004a323bb188032080fe03000b3c80160a7ad80030080029503e028803e083870100037c80b485e164001808005d50ea3748070080065500fa8c80143db5440016080004708000c5033e410002080295d00127c80960806ff70006d08004025338000c050730001409972800cc028c7000f0080012506fc1082d4080f87b000198828411032000100801fd30efe8080542e12980074192070001608007e1d9cac48002080004308000a703784100301234a000be081bae70013ec80e44d649c014a080d55f0007c880149a73e0002e098e44001a027f10001808000c50e17a080280643500054080e8310008b8801a1a931401840800bb903e5748008087f69f00008c801e080009d018ce08046080022300adac8048cf9264001e080033708004070187f9030c08002f500975080080800e3b01f36080a20fcd7c015c080927500292c8336028558012a,
  0x9c37e4004c0a2cb7f00000c807a6da7400082080005308fa0c801208007ed0112f8801864da780042088fb190000cc80e0084e72700014c8078080959f00047c80d0a323fc01ac080016714c6ec8016080860900f2d0850a28e90c002c081370b00046c801e080059f011798804e21589c000a08030670020e88056086df4009a040c08005c080037109b560801c092330d000048804e2fb67400c00998dc0020082925d0000c4801008007d3daf37c809013062c00120929ae10000188024045a2000b0b6c2000012080023b01cb948012080006d08000a705e17900163d788c005692d3e0004604290c01220d4bd000480804c57014c8080222e4484000608359470000f0800206d18400640804a8700956486602c4fcc0062080058100d1e0801e08020ef0024ec802a06c730002401b1e8012a08008e919e6e4804a08133cd0000e080c008051a30004a0802e,
  0x800209008d10800608077ad00dbc4800a8317b000182a432000ec02c5d8017a0801979010e7c8046080008b24e41880141b48e000a609e4ea900000c80963d69c80018b66a78008408011fb4537b0807a0e7adc03a808013ff0030148016084877f0003c0802a2c6db400020809f23001be8800408002d70a01a0804276c7f4002408000430ac5e4c0120a4a90001a75d1ec005423c3cc000c080ebb1001e14805808005cb00c26480361d8e60002a0851f4900027c803c0801e2f00107480540a1c6a100000c800c07c86c001e362838001408004cf88d510807808171e50002808004053298009c303cc004a0080fe41002500838808006ad056370817c7c05f8004208bcb4001046701c001242b8b000020da5840034087b9070000cc80443e928400040804c150265a4808c148f6c00300d301c00766416d00002,
  0x889e3900005c806a0800fb5057f30808404e678000c050a90001e08011a1202f5c80720bfdf00110083753d000050808a123cdc05fe0800f17019b60817a080850d001824803608833ef0000c080304a02200024083da800683c7f78006a08013d500905480200802cef005fb4807008818a70000548020ab5384001c028af4001e0800d87800e2080206537a0001e78f79c005a080267b001b5080b40804813000b08806c21daf0001e082737300091480967d108800161d868c000e080319108d800803608002dd08002ef0171a500b2634e30032a0800b8d00740481ec0800e870061a480025fec000006080184d1962d4800a20166000623b19440036021550002a080f7b1002c8480180bf67400220800233178e18801a20789c006008005fb01a97480246cf5840030ab1c3c00f608050c90002e081a860873000960817c2f000d44801a,
  0x1f02800104300f80048186198000c08000e908001010225010074733d68000a080128f03c8348086080a8fd000158805a1a0c8c01b40acc74001e08003d103c9608044340a18001e2f296c0064080580301224c804208002c51e9f90805a01b92400ec08032ed0072c48030080269b0aa464806608002bd017b8880d008003c7920ad8800e0b5ec4017e08016f70b5e60804a0361ac001608003471e186080c0080e1bb000360810a0802c9f007ffc828c080018500918c80e60800493004448801208000ef0800281035345007e0809ebf0008f88054080004927ade08004030bb8002a027624003608072070029e8811c0826e3d0004a0815405c1d8000208006f10067c4800602811801300801a2f070d5880380962f8002208b953100002480c208020a101f0d0804608030a900051c802a08001f7102ed0800e075e1400100819c8d00012c802008299810000948034085f2a5000084800e0801625006a708006,
  0x800d790022b4803c052cfc000a07f93800200802669094bb880120801357007834808e408df80360d6ad18000cbb46d0002608027770010fc803659fac80010042048007a0dba9c00400800dfd0a5aa48008a0a734002a080105101d9808076082b2650005ac800604a778001a17179c0076082f047000138804407a8a001180800a1f00843081ac080094d00c62883400834781000708800c0852b590000c0801e6311ac003817242c000a08001070ccc00804a080d7a100575c804e08005c910a63080820801da700a62c806e0809e95000af080340687a8015001a958000208047890036ec80640800305025d648026023f3000180814dbf0018208034080125328aaa8801a12dd7400c01d663c002e08002e309d9f8800e0802b3100127c86a094c044001a4eda0800fa0801c45043eb480080804f8700d4cc801c82bfcc00260f38f00024,
  0x38955000d2084400f0000b4803e080553d0002b080ca0eb3bc009c0285b40030089d38100006c80ae08024cb0006488008086b63b000028807808000c7080017f013179025208027b3001a0c803a08006c500321080621949d4001808009c700172480cc231b8c002e83f71800120800139080036d0265150042080006b08001750da5e1000e08012530425b4800a080024b00d23080241d3ad8006806f1e800160d8f6c049a07f1f801fc080055135610080a80800c2550313080c03c40b0003c0800cb937dfe8807a081cc790001c480520800f0b00132080d271673c004485eeb4002808e7ca10000548002080026b006ca080428609fc001e0800dd5005320805a08000fb080015b0c4d25001204bad800101793e8002c4029100006080134306c0bc80406783b4002008016c302b78c8136080a41d0035e88066dac5bc0476080757700026080288e4610001a25e3ec0054080ca37008cfc8030,
  0x800653adfa488018071538009c08211a90000f08048085c209000060800206b89c006c080671f007414806c3a2d8401124a59080074088f6170000a08054080018d023fa88018082d2ed0007d881f6080103d003ad480c60800d21002790802408011693853c8807401a36000344ccc9800420af0bc00860824a800243506200546d05ac400220804285001ad08020081b1c9000770800a08004cf02b524808c081a17d0004ac80220800bdd55e4e0802a043e54004e0804faf001d70800204c9dc002203c7680014081c277000bc080220833ebf00015c805008004c700b44c80240809e470007b4806a7cca400080068140016208010210111a4807802749400de0816699002690802e080194911bc1480cc0a3481100000c800e0366400004080634100049880060d6bfc0042137088001e027b7c00360800e9b034e00803602a63c003e0b0a380394,
  0x73f68006e30548c0106080011b244b008302d6cec400243588c4006608356db000068802a0800a39009554802e100002b4354688036080349701176c801a30b218000a033cfc004e0800599003288801e0825f7500057c8002a47428002a08008c30672f48084080015b033fac8136080017b080028d09666101ac048d5800dc1e4d70002a08016191684bc800e080058f86f7a0802a0800dbd001dec806403689400aa080018d08001d305ff51016208012fd03fadc80f64301c00112085c7b900006c800e0800061080027702470100166417fc00121265d0001836e280002a08007cd277cec806030a3a40026036320008208013c3012e048164080025f026a94807270433000480800125018e2081bc081949f000a1882bc08000bf0800239013a710104080de5b005a98804c080154101c890801403de280018080597b0027b8801008003fd041d4880480800277050358800808036af03a59881360801d1b0661d4805a,
  0x8001cd0756548078143634005601ded0032808001e708a120801208133c3000e4c80122eb888015008003290051d8800e14359c0016412350000e088871500001c802204d010001a07990c00180801f8503775c8010080521f00042c806c85c47c000608018770058c8801408000bf06578080640804031000df8809008304330001388008080038b05949881481c834803540801237015bd080201b5d700048dbae8000420802d4d0353cc801c08003e500ba848098083c43100008c818601d8a800be0801549008d54806e0801c2d08773080700804d2700297080260800d3f1c0f34802a0cf5900010050070001e0801391007ca48006608058001408005651652e0802e0803dab0022ec80a208008690535808308080306700d3d080280800e4b0cc2a08014082cc21000068800608009d900757c804e257630004652a94c01dc080009d0567bc80ca080095503c8e8803c0800059080006b02ee01000c,
  0x830b410001d4806c0800a9701083c801e08001370161b880740a1215f00001080a608000832bcd7c8012947d600026056d740028080015d018b64803c0ce52c00020800a99005018806c02201000820807dad00fa8c80de08007c3014a908002080006b3c63a4801c0804d410047c48060080d2bf0004d4806003fb640026d472d800520800959b194ec8014082ef4300005c804e08010c10051808118a7ff70003e080045d14a5ec807e0768b8007008032b3042a9881ca0801f7b02adb4853a080015156d730800602566c0072041300009c08005fb70f748801c097a10002408335e70000d880500d84880016029bbc0012080224f00bf28801e0a275c00360bc850000c080261506caf8803c062220000608005991966bc800208040870012d0800a9af44c0002523558008209e6ac007808084a90001bc80aa083279d0001f08082020afc00805f1cc40010,
  0x8045ad0032b4805a0813447002a588118065388004e32933400200800815035d048070080016106ca8c80c023fb44000e08005ab1e7ba0804c0848197000198800e0802e7f000544807c080033d0046a4800201b1f0001c0800d8b085ed88044080317300f05085f8080085f56394081140800503006468802c080138b3b0540807e9eb6cc002e08000e30382988008d2ba28000a1271c4007a080049d08f75080a208002870074b4801c2461d4003e784378003416239000c2080015b080022d07246d000425ac1c0042080b52d0002a080480800a9f34fe90806c08003cb08006550050890006080431f051ffc8032080c72d0082b880be080009508002ef017f7d003015e97c0060080dd230009fc802a08000d308000fb2d8689001410bad0005467247800241874000012080db3b0009bc800c0a5b2c006608414af0000e8804e81946c027608002bd366eb0821a0800581002c34815814d6ac03364a3ce0000a,
  0x8001c1080036d009471001e08007e15ff6548030843a6c0016907f68000205afac00880809c9d000bc48050b9353c02f408029ed004bd4813c06a554006ecbf6d8000408012bf13c050802c08207ef000dd8806408211a5000090805c080c97d000118803408005270077d0823a08010a353417480600804bdf003f6c811a08008e1006888801819f7e8001a08036ad05ec7c80542372bc00420773f8000408004fd0e98b08044277268000c3c38500072c76db40052ba31c80008080249b004eb880280805a2f00055880980d11c8001e083a247000064804008010a500351c805a0842f9d00022880f03315480258027798006ea9d01403d808000430bd5fc8088080001f2d9b04802c08140750001248036080143300c898802808000bf4c339880140801fff000740801608013571d064c8006090678012c75657000120399b4006e08204a10013d0800603419c0024,
  0xb92ee4003c84e8d400141d9474000a2d21d800323152d400ea027e90001c0208c804bc080007173d8208038097e28b00001081b4727cf8007208111a300212480b4080366100048c804a08003fb0166b880a8024bf800460824f290007bc8044a2faf40082080028707d4c080787277d0002007e950000c080020908002dd009bf9004c13a220001a0802a1d0013b4805a2837d8003a16089c00480800a6f5859fc800e080b2bd0002d8803c08002950086208016d1ee6c00a201bff000300800035080018d65a27100620827b7b000bfc802a3c660800a202d13c0058082c3a5000a14808c0800c830014b480120b9b48069a123ad40014081e205000bbc80280800a3daf0e54800c080132d17ffac80020800175021400800c0828981000a58802408002770a0fa080400805efd0002a0807e214e5402820808f9f0004e080300800a2102ae40817a080141b01794c803e,
  0xcd1940026384a58001c0805d6d0078f0805a08012790214448018512cc40060080023b35b074801e6324f0004808000d3080010f2599e1001e080055d0d98e4802a38a7b0007808002590262e0802c02004801a4080f44500020080643cf3a8006604ee1c005408002a1021e0480aa187d50004608f0f4000e190178000478c0c0009e0665e4005209f2a0001a31bd240040083e7e90000848006396060004a0800b1b25e9d4805a04bf0801d808007d307531884a6080b1c0004186da4000e080214100105880463cf2c4001a08010f30479488006080194514ea84802e02e590002a080d32b00024c800c080163d0f7e8480447073ec007008001c900ca2c80080e807c007008006d93ce27481b208088850019a8804808011a5003d18803c08002690b64e0801c286d28003e1fe42400340364bc001e080018501de688006,
  0x7731cc0014024e74002208000bf080063d01fcc900301ff06800020800a9350ed2c80463c0678001a6cca6c0096029b880016db8184008c080e6ef00526c80be080083fb660e880020801f01001a84800a0572d0001a08ee8c0048c37b5c005a0802b3104986880480216f8000c162cb0003008011c30040f0803a433974000c0d0b3c00320812cdf001ca0800a0800a2190d3d4803c679974005c3534ec0030080b69f0002d4804e0ee52000160801d5300cd5c80140801343245b3c803c38956c00c607f91800ae0800ae50c3ff4805404bf1c041a080137b0039b0822837c6c001b60b9e6c00043ec784001e08018d901d0d080780823f3f000ea08098a08d70002409c6f80028b10af800320774d4001c01fd7c000c0800af100ae9c802608002cf0a79988048080021d0eb168806405d4800036,
  0x2a6ec001c08019ed0bbddc8098020a34002e088a9a70000908020080206506bcb0801c08f7057000018803e5dd87400700824cb300006c800c081be2d00078c8044080005907f7fc801214de0800781033a800160802881005bec80140821bc300011c80304efc8c000c0801505005144804646b21001dc086177b00018886b8848748005a968e740024080427300066c8006260340006c2ae7a8002c080017f08001b103247100de089935500001c800635c398002202d024003c7565040056080269f00bae0802a1b5894000c08088eb005bb4803a082b00006c2ee618001408002f5006400807c08023dd003948803802c998001c0814e0002c040ac8003401d82000260b6f5c009cb7865c01060801583178d1083a20808acb0048e4818608001511b60c0800c0bc7a800bc0800071054970808e080008b080019901fd35009624f8b80042,
  0x8000a3041d9c80060843beb000048808c0801b4f00bce080060800ed5309b84803008001a507b004802809486c00b04104ac02a682262801240800827054930803c6c3138002c083a7ab0002e080700800293014a0080080801ec70075b08018046f4000a2adb9cc0274080629b00c90c80200202fc00a8080d55f0075ec818c08005930e78548022575ec80012ce7ffc004e08059b30022c880560802dc5007294804246e12800123ca1ec00100b07e4005608001c1009a88800408025ab06ef4080060800d210b26ec8066080003b08000ad0ab559000c072d5000364f80fc000c08000470b601c800eaeb290001e080064900b3e4881a0800f5b005340800c08000830235c8804e0891309000024801e084610b0002708032045cbc00166a89c000020d35dc005808012b90e5074804e080006d080009578a1d100f00b5fb0004208001f700caec809e0434300012604c6c000c,
  0x802c9301f0bc802c080be8b002a04805808016f9002cc48066080c0370067e08066080184d004aac812608003471084f881a0096a580022080236b00eff4818c0800251008cf4819808003f1395a3c800808007cd00512c800c97933c00840545b4001008001f31374b4803608008a502f040806208038d5011c6c8070b3b67400420802263011e68803e3bb5f4003a6cb08800860800301057ee481e6080a535001130801e027c7c005aa0fbe0000a080017f1a20d4802c1210cc008808004e101ba448014468854017202dd9800f80814e430002188022082badd00027c8030163794002c250304002208024df014658801e08430930000fc80984b8944001c0800b511839fc807e0faae800fe08008bf02bf648066080154905e240808e0800607224ff483fe083616300024880044828e0002a0800833050fdc800e068ad00004082fd890001f8804206a8b4001e08000670238388072,
  0xcea5d0009808ed600046031f140126080f4030051d880b0081962b00009880f627c0a402f8076c14017a038b68003cd72b60006805d550001603401400b01ca96c0034080011b33f174803208002d7012758806a871d0400483e7a74005a08320f30001e080264ebf4400361cf928008a01fbbc005435696c004e38f7b0003cca8da8002e08009c7046134827810e334003a03343800500815b89001148807234a14c000c0811b37000a9c8004096b9400a403f6040012080657d001ec880160801369199974801203946800440b2090007e080364d00047c813001d85c02300808bff000a6c808e0800f0725ee28800e019d9c004ec746e0012008000890e5f60805e08061130207cc813a0383500036080003b04e9ec804208009f50281c0800408006830061c8803c2b91400006,
  0x808fb3000650818c0c849801302b3308002a0bafe4010e080010d022b18815858e578006408002c50066f080ec025678006c08067310003808060080474d0009408052082255f0007bc800e024200001c08000f103f52880843b97c000260bf3cc001e0800e3b007f8880ee081642f00290480e0080116f00509c824c080458f001c1c803405343c001e01ab2000d801b5d002d2080156b10972c804e0800a578293d08004912ca800061465a40012080065300736880060800f2501cfbc804e08002230cc4b0801aacd6ec00460806409000330801a3a7b9c00240a68c40076091e8cd00001881c4080003b080021d221e61009a2b190400f6277a400048080010f01c590801a96d1b4001e6be6c000183a19500046046d9400b40801b4f0020c4805c083504b000074807866ff74001c03563400840807ced00312c818e08003d701bad88064,
  0x80095500202c800664ff0000040800a310183d880ba080099b3a24ec8032080539901f5e080a80802b3301b830805205d1ec00f2080371b0157a8805a5d2efc0030080187d00265c803c08f624700006481a804ee6400260802717047f20801eb1934401a25c0b2000aa080374900229c80220801f9d08ac4880060800167025e54800808026c90fac04804608002dd41a4208002080b38700076c801208013ed003c0880b40897feb00007080548a7a68012c080397900377080820c4d1c00a208099bf0001c881e608011a518278482c008009f500640480b201ff380030039af8002a01bfb400120800277122a00802613ecd400ba5d94c0005808000bf019590803e0c80641000004801808122d5000e84800408016f701f08c8032164bd8005806cc7801160816d71000fc4818a08115070000d8803e080eadf000634800a0816f93001fc88008c0173800f006cfc8002e08005170099cc800e,
  0x238880030331dc8001c1d62b000420804e17000e348012080010d010398803c080461302349080021a5a44001002952c000208015910026f880700836fd90007c88072143fdc007e087586b000048815808000a30754d8858809587800280800dcd0623e8809c0800397a172a08002089a2c003403cc5400142bc5ac002230d998001e2db82c001e080122309d410811c080044503e438800a083c62f00005480060802c9f004b4880200d02c8001c08001390293408020080004f04088080460803ae5001f2c808a04d820000c25834800300800f470ba91880aa08071690007b48130080008308000890f42fd011a087dc0f0001808008135df0003004a6f0009a0801d7b013cec80188dff3c005448147c0014063364005a042f580030080697100df48803a0801d1b0a200c802a080b5df000f00801e034e5400ae5ba508039608002937797548098,
  0x695600010d557c00038080061f649a5080d20bf7ec01ea776778007e0659dc018001b38400bcd079cc00f60803a510185488138264c380168615e18001c08062ad009000809623847c006e0801a0317d6e8800c0801faf000be0805a082e1390002448018d7d31c007c0813d930005f4801a08069430029b08040094da8b00003080380274a0000a02cf94004408531c00280b79cc001e0800905335b68808a08008e11e227480809368140384081825300023c805e01c260004e320e7400360802f6f09b1788024080015b08003d102733100fc080244d001758803e02296c0342079ef8001005a5b8005a583a1c00420800409006cc080180800355004c50801a0800977001b448040080410b000aa48018027ce400380800dd3001d6c806008003a110aeb4806408136f100189c80300246b40060081686d0003cc80183e136c000e,
  0x80109302911480280805a95000a5c80180804adb02067c8002100001711b7c880300806377000458808808005170ac18880ce0881e21000104800408026cb010404809c080addb0069b4806c398c7c001808030590990b480800519dc00041c502401080804f9100207c803c10a37c00069aa4a800c6081cc13000084801e038ee000d203f6e400e408000fb080021d041fdd069c0255b40026083c1010000508036138f8c00060279e800a8027c38000a0805fc5000b6480020800cb5006b3080460802275039864804a080eac7001e70808a0897f400160801f0d187e30804e080b07d0001bc80441312e400280801b2f021bc4800e23e2a000a808006cd07fff0800608005ad12ffc48028080399501a9f480b6080006d156e6880785ff168000c080e8bd001c408006cec42c00048e6dac0024080041907d52c80744f95ec0018080f5510063a4800405a1d40002a473400030,
  0x865d59000084804a0805f3b025cf0806641308c001e0801dd7039bd880100803dc1005e38800c21fbd00024080a6bb00274880200802ac50042b880d00819cb10000d881280838280006080d81100017c8004081315d000b1c8030081f471000234803808022f7016b1c82700801c810015dc81de085ae8003c081c5910001e08008081fe7f0000b080402323b001280800c31010780800c081b6a9000758801858ed88000405a090008408495cb00007880720d38cc00560815e350021e8800408003f10b895080260802ec3007ec4804208002c500b140813617f9f400980801f850029cc823e08d4680012080393d0006e48042080281301fb0080cc05ffe800920800e57006f34802e2157d8000e10000c50366bc801e0390b0007c080035f20998880bc080147101112082ac080615500113881f80da7380010272ef8000e0808f9f003de480060808b93012a3080100800425047c70800e0813cbb000214803c,
  0x863cf100002480502ffaec00d2033a7000180698800072080020b00ff4480f608013ff11cb70816267c48403ea0800af109e888807622b27c0008080092f0077ec803008000f1080026901e9450016324ab00144081a91b0010388096081d71f0001d480504ae88c006a0800d01001c9880e608003fb012994807c2dc27c002c08001df0daf54800608000b501b8c080600800607002a80808e08077b900045c805a08001eb7e64b08012080389902bfd480364172a0000e7b62ec0016080050b06d128801808026350132a880cc1340d000d456c458040e08267ef0006ac801008001a34f299c8026048b60003a05501400203d7474006a08011ef001098803608013872bf7c480380bef857000004801e0800c2500d94081ba46bdec00c208028c1001d48806c22d750002808004450092a0805a080afb700647480d4080123700bb5482bc0812db50010748014190f7c002208008690068a0801e,
  0x80de5900539081cc0bc7180090028d88010a0cc50c045a0804c01001470800221dfc400122b09e800a2080931900057480dc58d9040060080007f086de480180e556c001441171c0018c31214000c082c06b00008c800a08003e502aa08802a080127d00351c8026080b63900174880e42a9110004008006651f173080ce081c0c3001ebc80a691e0480032356714004c0801337012cb480360801327003d8080740803191017728805e361fec00066e1bd0003c08000d35d6df881400800f47003fe882da080030502754c806842635c0190080556f01ad5480300800cbb0045fc80600337a402162ddd280008080038b0041c8803008028bd00095880520801ebb02d8ac800e0228680054083a33d0007108024080424300e608800a08017f506275480180c90fc00f20801a6b0150e080285c8b90001e08008db5b0914803e080e4af004bf8802a083784700034c8028,
  0x3f82c0112082facd00030080966e183404aa0800481005b808230db5fe0006008444b3000160805e080285b00ef34801a054cd0001006063000ea0e68ec0008080a6cf00172c8070080e6cb0001d480264b6bc00030081e7690000a0803c080c8e30011f880340800029080007f080401000c38eb78004208001bb1ed50c80485908d400440800ef94682b4805410466c003a9618f001040376480006080bf5f003f4c80f609edd000780287c0006a08002ef055e9c81da0804b0d002bc8818e08027c10020fc831c080052f05ae9481e608004c10cf5b88012258144007e080357b001ed8801e037d94002c0800c6d001ec48042080003d098320804808237d1000cd08040080b4130001b08018080d0cd000ba0806e525614001802ef840084080742d0016248024081ac15001e14803c7c50c400340abffc001208006a10e3940802c08025730095f880b20800aa94985dc801a,
  0x88f8d3000124827642fad000f60807af90027ec800a080038b00591080300802cff0025b08024080475d00e4a8801e081c0fd0000e480060d8ea00050080009d0785008004080159100799880a80adb08001a081dd050014cc8060080020b00ac7c80284ff58400540801d530b7a8c80200ffbcc0040080010d08001af062ba500240802c390026ac8072111630004e080076d0062c480022ae8d00072080055d7a3d74802802d5f40020080099b426364802801a1e4002a2df7980030b4a0c8002c080876b000920806431fc3804a6080004307d9fc80ae893cb0024613bfdc001c082a3470002f4812608007cd010920811002c440004001e8400006080606b000eac8018023664002a108330004a0802303002e2480880800f29131244804802bfa4001a42ac28000c08072c701117080480802c0f06256080124c140400360800515002d70804c226cf800aa,
  0x800da3412db480340817f0900141c837801b24c0090081ce19000c5481aa256f9800200816547000ba8802408339e90006508006080ba530013848072080029307e50080a0188dc0000e01f65400341c0eb400126b779800140803899006550801208353510003ac807002a4bc003228c8b80154129ea001be648b1401a808018df0028bc80421c0fb0001a08035330013cc80ae0d9a00002a08001390800251056be5004008022ed01cbb480ec1520fc004e2f7338000418b010001408308690000e8804e224c8c005e08017cb09f7b080bc080132700b82880be08011f50f11ac822208020a10014e880140826d11000790802a0a1844f00001480360801c8b0bd6d0801c02ed280048081a0b9000378807408213af0000a080b41c4be8000a0800241080069d007045001e080022d02e6f8800c056190008c1f2a88011a05fbb4003005f1ec036c336a3c01c8,
  0x7856f400120800db71e6a50802c0809881002bb880100800d8d003bb8803e0332fc007601fdd0000c5503980008bf7308004208005fb00f0bc80901fb14c00a208000b399a520801c0800f4d45c82880061c9b3c017c0877dc500002c804021a254002c0801367082754820405d70c000a34d6100048080009d0866a0805c2ab768061e2eb7f400220ca518001214bb6c000e08f8bb7000038801c0800137080033d010fb1000628ae1400420623a000600801d41000d208002080022300b69c8034080312104da84800608011e7074658802a27a50c009c08089b900062480240801163420564800e080043f0094888114060850002e080015b050154800e080a6910008f8803c028ba0000a0a377c005a080003b085c988018925848006e676f94005e080457d000330805a01c9ec007a08007db03281881ea080099b0036e480f0080051500c7d48038,
  0x16bf40001008003e50046e0800c7c2d3800202ec1a8002436368000900800059080006b7fa861004c0802309004548821c0802f4100309080ae01bffc05ba080a3c70010c080e8080094300393080900802605001e30800608005d52e377c80082d529c00040800aed0015b480080805f5d00053c80c608007eb007e70803608001df00d7a480280807e6b00054c8026160e68003c0801e8f0009108012080046336f73480c0256bec000a08019db1df7188050840aa80078322af8003c080716300023080185099e000780801a0500b170806c0800067027868800a07ed5c005c124b7c00241df524002208000d30df08080380816849000370801808052c70048a080c408168c5002418815e0cc7f4009a08008ddbb9668802672dc84004208001e7009e088036080138100135480be080b8270025508102080035f096294837e085980100003082100ac4d00032082ca8900007c80061228a00016,
  0x88ad7b000128801608086a7001f8c80080fc40c002a08113170011488006316d840016025a70002601ce9400780802225142e7c806404fb3c001408002dd1f25d4801208036b901fb408042040f94008a01a1c8002a15ef9c000607e928002a0bf3e29000004801e01d908001c0f0780003008005d100c36080500805f9900dd80800c054308005425cdc0002811961000440800a9f13dc68801009311170000188032080059906512c80460809581003b58803c0374a00006170a6c0044154b4401480805219004524820a09dc9800020a8bfc002492b454001e100003b3dbda08234080015b080021d0117e90330081b3e9001e28801c08007c302c9a080cc081a9a10005e8805a08000c70554348020080254f06413c80820804357016650805a01ca4c0054083d5790001ec800e0800bb900d6588024413f50004208155c30000d4806a045df8005c,
  0x8002f5c74f948008080c6b300735480302e642c001c0801591000d44800e0846a11000098804608089db0005c48044080009d61180480ea08002a11082c08018a58b30005a15df54007208534800c03567280082080109d001944845208003df5ce8b084741874c80016ab2c1c006e099fa11000020802808034e10009f0802a02f424001e5dff0000120857fc7000084801a091ee1f00003880220800107100f74800c01ce9c00420806dcd012a98802a08001331bbcf4801a080024110d84080240bd15800120802e7f000eb4801c084804d00003c801208028d9001308802c08000bf08000c10127610070082aed5000840807208003cb01e2648104560f7400066698c800283b1d680060080033703a728801e17585401b007d5d401681f6a4c00a25c35680474080000d080010132e6e100560802e0d0005b4808406046c007808001fd009bcc801e149fc0008a12f4e4002a,
  0x80042d03e7d880780830c8300007880200805f77000f388016381b6400260800bfb0e4440808468964800580810c1f0000d880422fdaec00e00803e11004a14808202e7400114080215f004c9880c2080055709cb9c81de08259d9000f78800e01df3c009a95266800c8087ac030000888114081df7500047080040284e800140802fb30015208024080f2a7000ec8803c0ceaa0000a080232700354c81040802e6f00aa54823a0800107080037304f451001c0804717001ed88084b6aa50003008016f90094b080200801079019f108036080015d080017502677500526c0a20001201bb1c0050024c2c001013ba2c00620800cf707daf8825844a7a8029e15c7bc01a4658df4004e1e83b80044075e600088083254900057080901f6e300054085a4bb000048801e080118d01a85c80241ca2bc0032c13ba0000c1d8eb80040080076d038ad880380800d8160038880d6,
  0x114fcc00120801ee30db2e8804807f008009808087dd0033e880060803e1d0271c4806a080872f001278800808277cd000088801e95962c0024ab25c400460812289000b28803c5b98600038019db000fa080009585b3fc800808003fd11ea8c8016077b80005a0810e2b00401480aa04539802580801b3b1b812883a20800be90040cc80401807bc003c0800d4f0014ac80180805a11001f8c8006080585501af10800e0edfec002e197d48000603345c0014366f34009a11c07000480800dbd005fa080203e2ca0001c047838006c088eb53000030800c16843800a8080064d016c0880ae082481100107480140e4ddc0034081b16700192c806e059120002e5c29d4000c2ade5400921c0558000a08017cb0010bc80900f2d0c006e13cb2800e429527001720800c9d1aca84803e084addd0002908088080017f00c780800c,
  0x39a060011e080085f15fe1c80080823c5f0004ac801c08261cd00012c8036023df003f25297e4034801b55c004208007ed15ffb8801c08013ed05ae40800c0806fb5000f788104080156505bd60801c0807d75008f2880141beb40002e7392fc00122bb6c0005c0803775024ae880100426a800660801999005b74804e08006b9241800800211935400a8136e740016080079d03dc808030c43ce000080803f65037d508010542af0006033879000a48eae78002208032ed0245ac80b005303c000a1000049499a10801a080008b08000f1a1e1a5005e081830b0009c08030450120009e080312705aab480a007c2540086563f6800067f3dfc00be4cd7900044080fe7b000aa8819c0811bc30040b0817c747e08030a08151c007408137f5001354802e0800b5d16a940803c0800175018ee8800e080470503df648028092ead100000c8182080002908003970ebd4901ae,
  0x87665700002481ac0db2d4005a0802605010eb881320fd66c01d80801307001464803e13d168003c07c19000160800e6b6b97cc801a080c3d3003110805a0c71b4005204e0780038310e88003408009d903ab6080d2080ac57000fb480140815233001e64801c02424c003e0be820002a020c440012282c88001c0800fd10018f0802001fbd00064080121d0271c8812c04f650006639ca1401920803d0d00066085b208000670b84dc803c2b01f40038080509f00109c800c0803fad00512c800c080348104a7dc801e08004a30060f880467931f40080081a8cf000104804e08000530ead00801008020fb001ce08012607cbc009608064c1023850806e080279d000cac806008005b30227e4802a076a20003c01b0080004038520007810dbb00068,
]

theorem S0 : RSFrame.seg 52065059000000 52065059997190 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104104010411505105540011145100014154150555105545450104505104455104045141405040054005445505555004151105104455145105105145015555115145545114554141155540545045155455105055144145151544055145144144005055545114151004045544145555545054155555155544155544155555515555455155555504155555155155545555554555555105155555555555545555555545555545155555555555555555545155555155555555555555555155555155555555555555555555555555555555555555555555555555555555155545555555555155555555555555555555555555555555555555555555555545555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065058991808 0x0 D0 7492 = true := by decide +kernel

theorem F : RSFrame.finOK 52065059000000 52065060000000 52065059997190 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104104010411505105540011145100014154150555105545450104505104455104045141405040054005445505555004151105104455145105105145015555115145545114554141155540545045155455105055144145151544055145144144005055545114151004045544145555545054155555155544155544155555515555455155555504155555155155545555554555555105155555555555545555555545555545155555555555555555545155555155555555555555555155555155555555555555555555555555555555555555555555555555555555155545555555555155555555555555555555555555555555555555555555555545555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065059 * 1000000 ≤ n → n < 52065060 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065059000000 52065058991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065059 <= b) (hhi : b < 52065060) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065059 52065060 RSData.cov b hb hlo hhi
