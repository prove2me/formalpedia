-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999928
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:12.78133+00:00
-- url     : https://prove2.me/submissions/17e9126a-57ff-4125-a615-c8097ededc00

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999928. Every even n in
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
  0x802285007da0805c080a5530002d88006080094303536c802808024cb04110c8002080185500bc4880183da5d8000a080064d019134807e08009e3589f088014125de0002a53770c004ca9aa0c001e1e81a800203ead7800a20238c400b20800a931871d080e60800f95009c7c86120c0c20002408bdc0500002880221aefd40024080009d080074b0223bd0032080611301a97880184a5898021010c378001c130ce000084bd3700022080298f0007d480321e36c80006080aba7001d8c8040274d4c005a080de29000ee880060809505000324800e08000530572008030080010d080011b06a221000a080017f04d6ac8054080015101968c8012080024103edc0804403699800040e8470000608003cb0de60c804a0880adf0000b0805e083ff1d0005048002080271700b9f0805806d3e0001808000e91abf508006858834007e08b3299000018802408001fd03a3e0803069d4401624,
  0xa6b224001c01ef8400145d5344008e08001a52120288018209208001a0c0cec005221c2700038b4b6e0004c045fa8020637566400300800029064f64803a0812a63002e38802c1e80f000340808bf70003a8801e0800959002e5c80081fa35c011e0863f23000120826c75b99800cc08005b3005350821c285f0800420a4cec0022080364d02e0b0803801bb800052ca8654001808156fb00044480063c05a0006609bf44b00000c80260803121014de880dc365b50003c02e7e8005008022670016a881da03592c012c291e0c00042caa44005c5c03b40034a2bd0c000624fd68001822a1a80012080008b080028703f1750036080297501276880f61946dc002a0800c1100bb6880d21267140012080082909b370843809f9c0006ca2916800143900400046080065308d4d4802a,
  0x8008bf0cb770802e087131b00018c800e08032590018f8806408007131a50508044a7e5b800fc08006cd0268d0803a04e354005008010f101794484fe080013d08002e700d6a1029a097810f00001c8006080020b007120805808093190034508032080040f4410ac800a114288000c01bc60007201f26c004225b5e80068c89008007808026dd02513880420ae22c007c09303c0018033a8c00680804d1b01416480700813b9500309c801a07f82800340813df9000a80807e5a9444000e0800a93006b6880300802c2301d038801c0800bb900b07080361c250400380804f85012b6c800a0818ebf0002a080360821d67000354807408076730195f4808e25d550012608079cd010e24833c08001510234e481400801b2f0035148024093c7c007802627c00be08007e10287b8838434dc10004208030fd00858c801a0800199bd75b8801208856cd00002c803c0432a40042110c180042,
  0x84ca4800480801c8d0296688292080a05700023484ca10a1a0003c1a3068009008017b322be988064080032b17dfc080320e8564002e0826875000a80801a3f2c3c0028191a840008080023313c15c80100349d4005a080fd9f0036a8805620c95400120805d3d011078805a0556e4001c08004d50595748018aa3154001208022390c86288008029b58008a0432ac001808055ed0004f480a608158e1000c18802a08006dfc4046480a4033d84004e08029f3000cb080e208030b9000684826403ba9c04b80800425351c5c804010a31c0080b38724000c02dfd4001e0990d59000020801608007bb040bcc80380242d400a825c5dc010e080006d172c28800a0801a0500b514800608003476340f8801e08001390836f48044be1b04001c0dbc54004e03c7e00086082b54f00040c804c081e30500045c800630c75000382672800048,
  0x8db25d00005c8022080b50f0028988006ac806c000c1f75d4003e080031305bee8805a1b2e4c001208ce600034133428003c051fc00060080159b001500808c08a240300003880dc06bbb0004a0803f3d0597d480fa0801a890fb14880483607c8001a080118d3155748070080864d00330c80480243cc01985da404048608225e500016880d408071f501d8f0808a4755a4008a0800af3701c688048707b78002808028db0008e8804a08011c3001f6480040803f7d00081c802c080694f000944802a8684c0001203b6fc000a08001af7058e8806608042530109bc801208062950033d881100c5f38002408003f52d1310808408024b50d6aa880060802615006cdc800c08010930043948018080268100110c80424fb910000a53bf7400800a919c00460800071033990800e080007f0251cc801c080121d0d17cc800e0801a6b0016c080120c3964002406cacc0036,
  0x879888003c08001e76a389080cc080017b3bb5a8808408006417ce4b0808608220c1000574808e08019b120b728804e034d94000c0800bcb00201c807202e0500068c348e002e0099ba000e04e0760001051cf0000560202c400be080151700b388803003160800480800ab5020f588012080022d007e6c836c0b18f4006e080191b003490804e3f5074001e0365c8003c0846bb900004080420801163000ea4802a039b4800be081966f00047480540d05e400b408052b10105e480a40801ec701069c801008846e900011480aa08113e30016a0804cc5cda8002c0800f7f01bc70801e091cd5f00001c80060212c800762b49ac011a08000970800265158bc9006e0812ab700196480580801a0309b3f481a60e4890017401b188049846a798000c080602f0035c0800a081ec4300030c800c081159300053480bc09c1e4003a0814bd3000228806e08089230037fc8078,
  0x56650005e080075701a334803208040bd001b1080040fd5a8002657952c001208067190028e8804c08004c70e6f40800808043a9007150801c2414b800440801cb50022f0800c0815a430022d8800a047874001808f94c016208e4521000030802a47fe8c00144507f4004e56576800160807e0500434480141525ac0034039024001208000b50d86a88014046870004e14d95c0078038b0c000c08783590000648004080e1cb00054c8032086bb9f0001a082d0a1800004a4021c8800a808000bf080042504959900283f1d58003c08041f30005a0801e080020900d5fc8002232820007e13dd94001608016f9001d88805a0801f4b00821480120805381010aa0800608001cf0a2f84801a0800029b2d8608066080327708bd14803a080095f33306080bc08008dd2256b88048081c50d000118803a7856c400420801ead01d760808ad179fc000608004493897c0803c,
  0x808119000a10801e058ed40034080dc6f000294802c080001308001b132e4a504783d1664002c123254002e089f7ff000030808c08186d100080880160801b6b015b1c802a08003ad27fbb8803e088eb71000094801801a21c002a080808d015ba8801608df4930000248006081909f0000c0802a12f624000c01e75c003c0801bf701862480b602d4f0004c08035bf000708802013a4c8005a0801cf31d2c6c81ae034f98007808011e700193881a44426b0029c0240b8004e5d6b240048024464016c12b4cc019408124b10003bc811e058410001a04e4e400a8596e0c000a039ac800060a799f700000c80260557c00016074f6400080807f63001244803c0c7b72f000004801c0831d690000b4800cc0ad940002022378005e08024b505829c804802100c001e688530000e0802f4d05ecdc807e4533c8016c0206400668,
  0x80e833004dd0800e02062c00a00f951c002691ef58008209b9ac00140806b2300a01c809602c4d00010080010735217080660b26740008080566b003e5c80640b448c00506ddedc01d82d9e34005044299c0016080026501c7d0803e080bb970006dc805e0800b5101a9588126082ea3300093c803030e3dc006e08009350091f0801c0860dbd0000d880320807b3b00c154817208006df002f70802c74019800ee2d42cc03180877fed000024813208000ad01cb48802c0801b3b004b10802a306f5c002408007edc9f70c8018037cb400e459a25c000a080bcf30004f8800c8f559000aa112b340010090984006c080065501356c804a08cdd0001c0800493c6d338800c0801eef001620806c025698003c0800611012cf0803205b57c0054080ac39002654801208847e50000e0800c08010fd0169a8807e080205100599c836a01b7c800a4,
  0x62eac001c0878fe50000b48026081228d0009408052169dc40080089345100002c80b40800d8701405c80840800b114f5f4c80a00800d3f0788ac803e0824551000130804204288c000c03d3c400220bdb70005a0802af10005f4804e080003d0800655099241002a084274b00054c801e0800a3d05dd5080600fe1f0008c033ab8000a0804a5d00468c800c0800a6364298480300800029080006b15b63500960e1960014c0573e800dcd543b00066028134017009b56f900001c8390922b5c009c078424001e0805597021430804e080bac1003d24800a0cdce0007a7648b40028080006d080009dbbe6e500a40801fbb009ba4807c085698100006c803608001150417f080a8080074b016620802a3a790400141c10440052080006d02fe80802cc27e1801002f4b88006008023a70bbc3880c01500a8004802764800620816bcb001d14800a080919d000d80817c542a3801fc,
  0x801fd3000cb080ca045edc01bc141d8c03680800c7745595c80b40809ac70036ec801c080025f1bfa74805c090b073000014802a08139c900032880100804739000888800c080019911be3080480800425587880805a527d3c005c08003f52bfe748012022ff0000ac782f401aa0804723001218800608001254d64b48006080017500fa5080360800fb50078cc80b41f1c94004408008db01c3ac80d802a61c0354085d45500017c81ec8aed34016e0dc79800a208d1aa300008c807c1cc6440090080ddfb0025a480c00b688c0008ca047400520800101073cf8800c0800bc36692a0803c0813241002d18803008008c3015018801e086a240026080006d14c000800608043af03066480780800d690014a480b20826fdb000060800c6061f80042080012514526c80180817dfd00036c802c0c63bc50000048046053a9000b00800f250076f0812c080092b0d71e88454021630003c080163d03817880aa,
  0x803661016960820a08119a700472c806c08014750883f480420802285000ef0802e080048b060144800c0c9474002a21433800140802d49016240804e2b463c003a02d8700012082179d00033c807e08080ff00edf080360d1034005608016691242c88030320be8040c8c6a0000180800d0f00aad0805a0801db30c414c802a05e7e800300800199082128800202af0400060805d55000a2880040800c31018810807e3805a400368f3418023a08004bd08005bf00572502409f540c004e0875bb3000048801408086c50146508054157ee8004627933c00066ae630005c04ba78000c080089b0081e0801218f1dc001e08028df0035c08012080bea900261480287469dc00563b03e0002417ebe80004080bb5b0094b08032084901500004c8004080468b02814c80b6080062b81a588806c08218c50004a080600e77a0002408535e50000c88216d0ccdc004e,
  0x800ef900ade4801608745e70000c0803808042e301c390802808026c90078008014227d38005a08019511a8ed4800c0802f4b00197c8010080e80f00048c800e0800b6f065cb0805808008cb3019208008080a49300031082020801b3700177c82b257850800600800e270109f8800e31d81c002e2320b000320805dd3000fd48048080417704c144801e0800551002bc0805a822d3c008a042328006a0e9a3c02fc8d2204001608000ad080064702418100260a654c000608033b9009b08801208596c50000ec80160815bed0033d8801a0802e25018de480d0030ec4004a034cd00006080064146108c80600639f4000a0800cb3085cb080140749d8001c080022d11d3f0803202a8a400fa0805399003fd8808a08004070340bc84820800095049b40803a556254010208345bf00007880140eb5a0001e08000ef011e7c802822b21c000c080091d05925c806018303c00242f9ebc022a,
  0x168928007c080031d004c20804a08004b1005464803a0800883b93ef8803008005db00bfe8809c1c08c0001e02be24000e08009550038488010024a38001e08015c5004ddc800e6d59b000ea11b4a4000c1de204001c022adc007e3afef0013a08bf1610000448046089b97100003080960803b81022764800c08667db00005480ec195b54004e4e6c98003603781c0486080002528cb20800a293a9c00301cae5c000c15fcfc00480817ee100027c800c080064100771c80960f6e40000e08013d901e2d4802a082e77b000050800a08058df01523480540800d0319755c8122086cd330001f082f4035ae8004e0db2d4002208000c5287e98800c080119b005d308030080015100c810c03274d7fc0064af8b7c002462ec8c007803750c0086080276b0011e080d00800529a4268080a216647c023a0800d3d2f8cc8801a07009c0054,
  0x800f3100961c81920805cc9004130809c080071f08c70881680805bfd0016a8815c08000f17803b08088080286108616080a802e350000c085526b0000d8806c852ae0001201b1d4008408052130286d480da0800761050c8081b08df260001e080684500244480524a3640003608008a5067614803608017e900f5b8807e080169f009bc4804808007b50550148036080448f001c5080b40836881000648804e080020b1316dc801e080134302faf0800c0807af90057d8806857a1c800068f67dc005e0800fb5026280802415472800bcdcccc0000c08017bf121438800a45930c008a550f800030a3bf6000120801d710017f48060080160f01d9c48024376f2c008a0800bcb06b8e0803613e4a40038123d94014a6416b00240080c1ff003050814e080061f08948483f80899191000034801008000f104aed48122080181d000a00800407b82800060802fd1006f54803c0ba054000e,
  0x8181f9001a1c8014080013d209e948048080134333ece48076a06c50013808210190009608072080553900b73c868a08003cb003e2880180283f800320802e7900317c80060494680010b6f8f80050072418005e02cc3400560833ddf000260803c7221e8001c2f9af0003c080360500a51880260801c0906460480400804f070053c480ce057350001c080052904ad78801a08314bf00013c805e0803b9f003a68805008000c151ebd8801e080139f0029bc802a91dd68002209995ef00000c80620810d89002110802aafa41c006c080085d01a9cc81ce205c48001008007eb01ed9883ec080088305ba508204096946f0000288046080147509db0c8002186658002e0db42c00540805395004014804808016cf004fd4801e01e738001a1084ac004008088a5002964801e08027af009f7880260c9e331000004801008eb85f00006c804a080dd6f0005d8810608037f70196ec807e08020ff00a9b0803e,
  0x9c5b5c001817eb9c000c08001fd01f11c805408009f70029ac806008001f3009f9c804a08001bb20849880360800283007ccc800408065ff003dec803e7bcc8800822235fc010e1dbc980006c53e740086301df00088080002b08005db0796810054081bec30015a8806e0493ac003c080b3030004f4801008084cd00191480140ddfa400642ba55c000c10896c00120d29d800540862297000150821871ff20035ed195a4005a078e70005c1b5f68002e080ce2f00029480664ad57000120805527003f84800e043db0002e08008db2054f4800e08000fb08001cd031e39011408001a5094cf0809a080289f000d448054080007120db34815864e4e40048b0342c004e080017f22cd78803a080570b00a35c8020080977f00264480a2080017b00b98080280f46b0001e4c14840026081702d00299880420815c410011b48070080685d01d9ac803c080421f0039e4806c,
  0x83989f00005881080829b310000588262366e34016e080015ba9cff8809c254a90002a08002950cbcac802008005cf2dcfdc80220801d4b0064388006db159c00321e1988001e08af64b00001c818450745c01560878971000048816808036b901f2a8800e0800683364324802808023a70064d48068080a9bb000554801274a608000a99c4ec00c2080100327305080120803a5b000ac4809408003fd00558c82b2260700003241f08c00040497040038080393d02b3cc801e086b0ab0000288048080056503be8880640897f0005c01e728006c08280fd0001008066080305b000a9c803c76dd6400540808981001ce480220810e7700021080500805f27002f9080ba07093c026423d58400ae0846e890000e8803608009a901ed9480100806b9500393c805a08007c947f3e8801805c538000c08021af007350828a3e1fd4035208049d300c1988062080badd007ec4803c0800c7700272c8010,
  0x1db4000102da1a0003202125c003c0801e1700084480a6080003d278058802628d0a4002e0809527007ef0800808028c10014c080120803acd06d45c80220801613002ef880066a3b3c00de07b8d00150080008935c9d0801e0809a0f0030cc82dc5aab54018608001b78bc950809806ebc000840428f800067aef5400180c690bd000004803c0800595067fc4800608000e363dbe8823e08019a900225c8240080085f001c5c80022efbc8006a33c5f400060aca880012d898c40026080375d006f688030072688001e06397c0028084064f00048c800209dd78000c08007c900ba20804813c1f0000608a6481000064806608000df0242f8809c5f6f0003d808013d900985080462e062c004e342498004a0800a13002c14804ccd3494008c08f626f00001480ca08009f50039f08012080009d9a9e6c80200800fad0023248012080377f0168288018,
  0x3ebb700094782aa8007208017e1000ad4802c26e7fc0016080002b0800083345e410002080e4c00587140e4006e21cb900004080632f001638808c07c210009c080098900e67880460800151044fac8020080035faeaf54801e08006550029b080160800ac100b97c8026080bce10001a8801022bd68005a60477c012e08009d9497bb880de29cdd400fa080008303ee08806c08001612830208174118458014c0805e4502966080d001f98001aa08015d700e184822201e198008608020a1000b6c800c081045d000f1480220800d3d001380806e0801b9d013d8480360b6128000408004a9009cf080249bd67800380800067080006b0343a900300b0157d000008808a08005b331063c800c080f2db003e0c80160803a6700084080080811eed002a7080340800373024258807408014e300f0a080d608008691d6f1c80262e125800e20816d290001bc80741811e4005e08012b3007b0082c08b68800060,
  0x80143b006630805c0802ce300a568801e12391c00060800dd3188c908006080571f01ac748006024f680004080f0470014108038080048b00a46080160302c4008008006d302047c80dc080094f004ac483020807721002af881080800277008038804008020c5016f68801401cf00001802e190010208000c736e23c8156096468d000020803a1a8f74008c86536c00580888f2d00006c80d2080055d00d2c08042080624b026904800e01d5a000ba080eb630002cc8042080016f3e5e68809a080f4750032f480540abc24003608002c5d180e0805008000df045ac08030145be0002208004a9004104802c08016930b242c80c4084a70b000054805003c934000ac9f0a800bc030f10002a081008d0000ec8292038e68001e0802753000f6c808008106730000dc80284b4efc00e00800089027a0c802e080006b08001a30548d1005a1a915400a4080de830005fc837008004eb08400c802433cf0c003e,
  0x25b38002a0cdfd77000004811846b8ac029a0800599006360835698951c000406e184005a080285b006d0880c0080119b094f98803008642f7000228802c2f68c00078a67170008208006850a6f7480022bf2e80024021e80001e5dfc14004e08100fd000628807208004eb1092ec801e8b0f2800108f686800480878e7500016881bc19f920001e080c90500413480749160f4005a0b6788010c080127d3bc6708144049ed80408080ede500079880081d7c2800ac08001fd08b41080240228a80068062698001e5124ac000608023c5000910805e08007eb0047dc800e080017b012328804211e4a4001c705e1c00620800685002d28803c04aec0005408002a5096838805a08043e700862c802408000430ab11c806623beb000060800f250053448016024f180002092f3fb00002c801c0814b4b0024cc805a080b1e5000258803c,
  0x823b3f00107c843608175f900012080184f86300002080268300228480b8080082302c16c800e01c420001e04d0b4003ccbd404007ed62fd000663be91c00c60b72a8002a271b2c00128a33a0000408a062b0000188030080079d004128802a08002f5012234801e01df28002a21fc2400320801253081eb080c6082a31d00016c809c085920d000034803408000654e4d64802a0801537000b108060085d6e50002108192080038b0095c4846a1b4dd8001c080051b998e808048080d6c700177080d20844f150000b480086c616c011808021b3012ccc80480805abb003ffc80c808db431000014801808002ab00a18c802809e7b4f00000c800808010a5005944802802b614001a1ca9480004080463301299080620225ec0018080499700043c80580800653003a8c802029fbfc0058080006b08005e702e68d0002080a4c30030b880d210937c00dc1350b4003c0246240026,
  0x2ee120000c7442e8018c0c5df0011008046810003d0806a0801f91006a5c80380808ac700aef48018118054005a029d58002208105e900051c80060b02f80078632f280020085c28011803f048024203801400180d30fc007e06c24800dc08013ff00cbd08014081f7410011c8800641c3ec001008002a1012804800c081b1b700216c800608095bd000ee880500807a57000368800c080006b08001390a36610070157bc0006c063a3804dc0800445223c90805e080373f00078c806e08001cd0105e88118080010f012588802a0800d8b0065048044080ad810005d480040813447000e1c800c08017630bcb2c80620819e910022a8802808012cd003e2880201d21d800420b827c00ea2be7400006082e067000104803c08250db00044c801266bc38000408001991ba4708012259cd4000e08000ad03e510808a081230b0007dc80be08001cf0800283007ec101740ab6780146,
  0x275b5800100805bf300d698804808003290520088090080002b2eb8b880e6082c68300005c800601ddd0008a070e1400340800cb50013ec805a08019c70050a0803208000650800335029d750082072948001e08000fb03d284802622fc100018057e80001cb70e5800181dc8c8001208042830005f4814a0802cdb004fe0801a08045130064cc813c081f0a30003cc80c874ff5c003020ba44000613ba18025c0800049184800816408010fd3061a881ea0800b890045b4806e227d08009a080af5d0001bc80028f3cf0000668ca0400120800977468e6080480802f4b001f9080467f9194000c96d44c00a8caf5e4001e945a20003208008f5002a94800c080d5b500068c8076578a7800aa0800d81028e4c800a133350005a041d84012e06698000760800f53021ad480f20803ed701453081b6080040f00a154816012c6fc006c0808c27000d5c8066,
  0x8004ff00437c8624080078d08009eb001f550016b787300078080006508003f50b1c01002462b0f8000e04ee1400a803370c00120800fbb0031788022086990700018c80242db6f400480800ce3003a5c8026766fc000160800f9502b854804831a3ac00080d8eb400660ab7d0d00000880840e0fe000040807edf0032e8800c0ea600005008035b700046080220800f6b005e14805429472c006603dab80054080006d080023b074701003c0c2b380080080582b026c0881f65ab5bc00140805aef0016048028080094f025f8c80140800209600d1c8058081136b0036cc80e408015cd0014dc81b8058e1c003c119be400700802cb7011b2c801208001af4e44b8803017aa6800500d70380138507b48050211c3f4003e6021b800180803821000ba880340889f410000f0804e0548ac0002c584b0004003fc30008608002b30e197c800c7f3474002a,
  0x9ffec000a1769e800300807a9f0003a8802008060d900255880160801df5001c8c80c6020b2000500807ebb0017c08426080061703a7d480120800493007850829408004cf0337488004080179b066f60803001bfc0000220f54c00465c6c700062080062301b05c803a023b6800e408002510146108024080159702a9d880060800e3506084c8014087c5b30001548036080193101e7d8800a0807ef7000204800608003df122c58801201bb04004808080ad00a4c4805a0c24c0005408fd48003c02f160006c0800ab50053b88026087e10900017c8040067f44001e14e8c000360800af362c1b4802a08000131f2c0080aa0800e211f9514800a080d20d00214880200800aab002ea8800a08013d90012548038ab5a9400160800c0b009948800c14f310006c22b258006e0ce6e4000402bd4c006001da24000c0800859007cbc8078d1b41c006614634001ee,
  0x37678400f40800b5101ee64818208005cf00656881a283702400500ff2a40046024f48001e22b264002c0495c4002808001bb1a1c0c823c327ac40076093cb11000030815c080076d00d63880bc45ac60004c0c5958001208008690468b48014043f7c000c0802b6d0010fc80103db0e40012080531d000c608036080326f04a814807429011400cc100004796b4f48024080128f00682c802832f2d4000e0803b710004c0800c080092f011ab881200804fbb0017f8807e4c1cfc009a294888001208001eb1ba0bc802a0800f291d4e40803008003ad005fa0800c080081568ce38814009e1af50000088118141d68004208c641900009c806803ca5401a20cdc80011a0800277210654812208003fd008d88802808001750179e8804e443d24004a06378800061c84dc001e080094d004c40800a0802263001f2c820608000e90390a0801e0800ffb4c8454800c,
  0x1dd2180274080006b20244080480801ad5006ff081760ab38c01ba080b3c5003cf0811a0800053549ce4806e08185d10002c0804605f5ec00ba08000c51f1c4080200801a2f000a00804605346c0050082956100008c800c080f2ff00022c803c44ee4c0010b9b494008608007c30175a8803c0b6360003a0807b3b00279c812e08014b101439080066bfdc4000608040eb022e5880a062e7580036080187f00098481440802c0900225c8080080069d006e8c8028080018d080031d00a6a5046208024af0006f080b493b748001e080503f00ba9c808008003f5003d54800c0816ba10001fc80061f1c480078a1f5e80010080122b03e2088050081ad2300060880780804be90013188046c2bc14000808000a30246c480066ad620002a12118c004802ecc400100802ed300078c800608ca90001a0801da70a936c800c08011fb00f3a4800a3b6130009844564000120801d7d019ea481d4,
  0x802da90111508016082eb6d0000b4811a08006f100f3f0803808068b100176080040801459008c58806c08001a50c7b0080de0803fcd0138cc800c085abb10001448008312094001c181f8c00ea080035901aaf0801a01bd3c0052090dc8004e0821b9f000dd4800e068a8000181555f0005e08053ef02c4b481280802f810009048006081014b000278803a0533ac004808003fb0071dc836e080a2d70005d8826408072b3002b90805a080094d001d5c8132080305b00084880161dcb8c011408007c300303c80140788b4005a250208000c08006d906f3b0800abcd7d400120802bf905242880060d206c004e0311d0006c08057d3010c98804408037df010b70800a080061f010f5c806608011810278d0800e09e83c01aa04c7200016080268100c9fc801408003cb027e2c801208001370274e8800a08128150016bc807a95cc6000821c27140006080e2d30002108042028f5c0032,
  0x210180090938da8003e8341cc04f8080033704456c801ed7ebb000d001df10002a080096b02bddc801208003fb00ead8807808000b316f3c8800e080766f00194c8010080018508f3f480140798ec00160804513000b28802aa46ae400180817e4f0001148006080022d015cd880780958bb100001880686bd958007c080004f08001374895110044080701f000488803a08033ad001c8c80c02243040012080003b12fc30806008003e5434bb08072d4c3c40038209314006408002bd005d3c8036080009d1b337880f20800745059efc80700837e2f0000cc800c080125303e3ac802c086370300002c800608034910069e8804608f1840006082a485000c3080860801369015884809c2cff7403ac08024cd0fcf6c8314081d2ff0001648060080a057002b94801e08001d304441080240804be3003cc8801c01e7b0009808005d102260080340a0ab8003807ba780004084720001208000d3011bd48026,
  0x80002b080021d3f9cb1071a36353c00221f97280012080020b006d74800c19d85c000c083dcc00120815c730019e0803008029ab005dc0804a86fbc400104cd664001e17133000621d0cb4001625fda0003619a6340078a81c4400069a32d8000c0803c8905ee608006c1c674007473909400940420e40002147d40001e591cc4004e44ea38006608091f300101c8028080003d080009d0a4a8500381000049058d54803a08000bf125268800e59e7a4008a11af0800ae081e3b50000ac8478071f940144081e2e30000e481524ca2c001ce1f5ddc00300804603001f048022a66200003008007f72a77a080a210000179ec214801a0b1b980054080008b021580801ca163e8002a01aeec002408006ad00f65480200499340060d01294003641d4c00016080b27b0007ec801808003a10241d48006,
  0x8d02c100003c80fe0809809000da080a80dbcd0003411ca4800120821f7100006c801a059f3000220803b89005e4480200732dc0018080267b005804802e0da880008c080d9f700360880dc080045501035080189efb80011c080983b00717880708c45e80072080501b00a524803c0800aab1e1164804827b0dc005c080478700281c82fa1d5f7002740802f4b0189d882220801b8300e0ac8056080eb61001558803008025810319588012080232f002044800a080002f4691a0801e080078d02493c80080833fc005208006a105c0d080140801bbf0a0618805ab9d1c4003c08018b902cc548058080dd1500483c8020033d9c005259aeb8004409bf0000220804b0b00123c803209cf849000008805479a7d000840811f390002a8808e2b8ad400560940b2b0000208084081e8dd0011a8803a0908085000054804808000ef0d5804801e0802da10081d8800e08b9dc008808003ad00a8fc806e,
  0x7c46080012080aa590002e480b4344c0c0082cfb688014a080348105fba480c80800089080008b2c89f5002a0803d030040008028080cc1d007a10809208030fd0070cc807809d38400f0080020900cb9c807208005cf009de8800a22dd54001e29fc28038a035e2c010a136720001e08100a30004b480040fc36c00320479180090080006b03ffb8802e0800c110391ec80240800029080008b0ca59d00500ccdac000a080052900d1408006296cc400800319f4000c30406c003a08001bb024a0880021c6ed40066124bc8004e080244d000dac817e080002f08000c10f804101ca07835c0130888684004a08005175abb88809a0324e4002063b1440064b7810c000808260cb0000c4801e081068b0006508024080cb710018c880fc0800eb162e2b0842c080259d00081880529dfc7400303da4540056080043f1e1258800a37f3ec00803043f4001c,
  0x8002093b9f4c8006090810001802b6e0000c080c0d9000918803807d578012c0803341014b4081f8080046902d8f08004080280d0034388014035120002211fa54002608004ff030890802208003d10049ec812608008f90ac380803e249d8400040819fc10006b4800813942c002e0800907377d30802a8fcdfc003c0800bfb002db480440c7ba401a40802c23028754814e080009d0bafd8803c0801ef703906084f40806c6700714881da4a0a140012075320003a07a634009673488000080462b0007c01a268004e08000ef9ef82c80020800be1095338803c080033b0363a0800a0800cb30012b480120800061036ee8800e067b94009a080043f025de8801a4c97a40042080074f1296208022081b64f001434804208000b5080018d127ed90252a79ebc0272080080f0046f08070080101f29b4d0805c0848a9d0000e8809a0389ac0042239e80004208009c7247e6c807a,
  0x8010c9003fbc8078080074f8784c4803608145d9000d788022080187100c7bc802432a7a4000608005f34d97908078cd572000680b4a10004668b6bc001408001010c4d4480660819bdd0002308012058c5400166e5140000c0800ddb026178805a0807c37002d6c8002094b3a90000108028080082100daa080783decf0022212a23c03980801cb702321c8190080002b080002f6add6d021e08d430b0000208034080006508005ab04192900260802c570122a4801e05aa30002408015bb0472d8802a080366b00139c801604d928003c1b74d0002698d6a400160c7c980026073c94007208025f9012158802e6278ac00120669d80024c929400114080030100c648818803b54800c6121eac00700801645005fc480240800e950ea4ec80780a733400140acfcc00420805beb00080880880809113000ca88108060378029c080006555cbe080163bfb44006c,
  0x7b83800b808012d10022f8805606784400ea08134b700041880160805b9700300c8014689fd4001c494c94002a080373f064398802a08001990ebaac801203f9300030080085f0047108006081731700015c8074466b9400b808032e9000b9480501d8c7c00309b99140024084999300032c8340080307d023f64811c080460100091c80762af84002126784cc004207d998002404327000240802291020d2880225c6ed400720f7ce001740544980020b2ecf8001c0c990000cc08002ab00be9880c8037c180058080cf3b0006a880063fcffc00320839293000058803c216640005a3bd674005e080166f02577082600858dbf000190848608009770051ec80180cb59c003071f264000a0637e0003c251fe8002a080774b0047c4809c01af6401d0ce6a34003408006071f17cc801e88e94800aa,
  0x8006df2cd5b48004082a95f0004a4809c18a0d40026c664d0003a0639fc005008001df8c120c8072080465d0027c8803609629f500001c8018080280d016d548096080004708c5908016080541100231c80363752b800240527d0003808004c133a180805225bb340044a51ff400120800dd5003970800a080d59100066c803808001b70800419033b2d00cc08a2cc7000094805401dd4c007607b4800230d4de60017408073210154b8810208b1fe3000064811a08000df080015b030b01010632d1d400ec080041b9d90cc8094080166d0b484c80420851269000030800e01f37c008e08269bd000bb880080800d0101487880ac0857d430000f08020080c24b000890803402a618004e08006a3041f4c801e7920f0005a084415f0002ac81fe08ff95300006080ba080004f080007f0e2e0d0362037d18003008334330001a8803408004931aa66080e05136e0002a080004738453c801802671c00960812e6b000250803c,
  0x8eb798005001b898059e080061120e62c801e089be9d0000308006080614b0140c4800645b0e8000808001b70093688006b0e25c002e080003b080010103c901000808021af000d9080520814b0f002cac8030080bb97006f6c82d2080100f0018c8805a0809e17000afc80f008000ad080023302041d004614cda8002402d1e00018080edbb003e7080060800097412a9480080af03400ae050108002e0254640006083bc6b00021080247e1d28003208015c10134fc80d2948b80039a08036e30085bc8002092ff3b00003882b808003e50d8ce8806c0805c29007900803c04dbb80010045e88000608000e301bb348048081e3ef00162c806018b1b400480803e1d043ddc80440800bdd00ec148018318d340028080070901db2c801e022bd800060803d8500dca48086080094f509ea080e23561840182205e98000a08df9c700006c803c75363c0536080055d14caa0820208129d90009fc8020,
  0x8001f30099308006080149f35a624805403666c00380697940070080004329c8ec802a3308280030378df80048c0fee8003c080728f00d05080241ec918001e08006a11bd35c8032431458005808003b302c32880b00849201000158809c54f38000280ab45000542060280042080001f0b598c8054928cd40030aafbec0012080161b0d117880780800b9b178608812c08505810000f08596166e1c004608001b7018ee8808c0801639012d40800c0800f2900a8c880880807a590002b8801803a068001e0c246c0006080024108002f90068a1003e047e64000c16b9c4001e0800d69106f108058024ae0001218885c002415dd6400440225bc002e080276d00099080360b580c00d402b5a400820800cf11244e8807808c3d63000018800e088ff290000a4800c081e4eb00116c8004174b64008608002810ee00081fe1fe044002e,
  0x8035bd002e58828c08008bd078de081be08129c700193c81561f53c80328084b9d1000078803e0803f91061304800a090408008496e910003208000470ecca480060800d81002120803c0363f800166769bc003e0816cbb001ac0802e0810a830001a4803c0800e9b0ce0f480485d3eac0026080a67300019080520806b2700660c80204b2cfc0018080064901738c804608009ef00ce108006080441700ad6480920ab04000164170240026081984f000cf8802aa0a52400120430300022080183500761480240801c4f010a048032058de0048c080c8f9002a2884e6080085f1a3774800a08007e1008178805408077210069c080140801a1104df7880100800a3937e2e88020059a88001c080007fbe9800801a077b840018080204d0013dc80521f74a80032080025117b484801e729ea8000c60bcc0003a11c04c00200c8c01d000004805810d5ec000e03e7400028,
  0x81cc7b00021480060a519000160879fe7000054800c080031d0c50ac808602c9e000520c993c00ae0800ceb0043e0836c0858867000078808a03c9e4000266f7100018084155d00038080300805efd001a60802e080020904307480243ffd5c000e099860000c0800371005078800a37b66c000c080420700284483320dd97802e608031610470ac80320be508001208003370a4eac8034081181b0034ec8006080008304d1908072080057709a644803e0805189000c70805e0801ae30151ec805c0805d6d02443c805aa7fe18004e044a74002aa64578001208663fd0000348036484e08003c08124cf001010803c5338e800120801949012034814808026c90678e480060bf688007208010c901b6b48042080026500a3b080180800161013f20803208000c728eaf4802e0cd4a0004408027e300c24880340817ba30007b0800601dcf40036da7af800423b400c003e,
  0x853099000074806a08000e908001f301c45901040802ce308ee4081ae08002a121a05c805408007613d81bc804401b6c4001004e66c001e08188050003188098081a4e30007a8800408010f3013aa0800e2a9484002408058d302b954801008002c5009f2480124608a8005a03c7d40078080122305307c805638606800120800a49001e7c801208000957d636080828dd614003208011392dc238805a02e0f402e60800af10ad71881d6036c4c00249dccfc007e0800de5005fa8801808740bf0001a88004083c00b00021080b0625630027c08087c7005e28812003f03800460800119476784803c08002dd008ba480060846ca5000378804203309c0054085da27000084803e1c1b00001208078a100029c8028080017b2a8cc4804808052a50318e481ce0800ad92206e0801a83c1d400c00802dc504e9bc807208020c50191088100080236b001f6880c6097f36b00000c81222d6f280034080134933c390804a,
  0x80050951f16c80181b9574002801d0940050192a4c007e080051b055730807008001f3080062300d0b1000c08000c52284c8804a080dbb900027480524e3cc0001808000e5105930805003aab0006a51ec1c07d40800e8f2ffd848042080092500e97080024f141c00060803f0d0008e080047891f80096dd5a64003e1a40100012a8baf4006c08016b50040c48052060c900008080008b26930080181fedd000420807063000ba48016602fa00008ab4370000c09098800a80842d80012080302300890c800c080155f0080d4807c9a256400080e022400460800d0f0108a8801e0809f8f00ec4c8050080857b0004948028080153d000e1c80560801b25124f0080364f0ce400ca0800223045f0080300bc3a0006208001cf159dac8442081911700205881580800ec3001cb8813208499af0000dc800408002b301d3c4803608025bd002a90800c7a7df8000e,
  0x100004f3b439c8006035640000608efa400300aa10c0008100017f10497480dc080059525e39c804a08178c30002488012809bf4001e08037ab012f08801208005f39eb89481a82182bc03780832a890000cc802401be1c0002080124748005880541f09c00060232d00003408004071386788012083729d00030c80120803d3f055110801e08001250f02f48050031dfc00360d54e8006a080030100abe481269a0278007a12ee4c0150080007f080009d02f8b500300b9c2c0016080051700520880ea0805ad3004d4c80b0080015b048bfc801e080033500480880220662ac005a48d1a0000808004253caf108078080064102ea20804e0803f7905765c8072845660027a02bfec031a8d33e800120801b55000adc801c90204c003c080068300ca8c80500800af3003ddc804008004430cce4c801a066b900084064168004609cb9400d27497a800e6,
  0x8017b30e71b080600800c6d06da10801e1a18dc003008015c1009fe480d8267f6c02340813283002f048042080073710ea68804a08035410006c480ac3aaafc002068014400b2dad6a8000208005fb1c1ce480060f6808000a2064b4000c0800b1101e5dc800803853c006652cc900016271ddc0002080774b0129408090c5b7200054ad8d680042080049301916c80780804f87019264803c67d6b4002405f6bc001e0802d4d02ec58801e01fd3c000a1f0ae800747657f0018a080009705435481dc035aac005e04c008003c1b71100030080368f006e7080620802e850012d480180ecfd40024083ecf9000604806c080526100050c801614cfd0005a0800167113b2c80e605f5f0048c03bc380010084a08003e3f4d24002e080007f188220802c7af63800280805d170005b8800c080dac3001260808a,
  0x14f9e40078db665c00520800101080080f00e8810438080078b0ee4d0803608023e3017c34801a208a5000120804fa50017bc80180f2e84010e16c7000010080065585ea2081040802d1d000568801e080683b0002ec802408008693ff94c805e08003290103f8804808000ef12121880c0080083f7ba39880841a0580003c4621680012097344003803cfbc0006066a88007e080079f00dcdc8030a53e2400360807207000d6080342d7de800ea0a811400b4038214009208062dd0042f881b6080098f00271480e40cf81402820809de70043a08166080156b00387c811604aa680028080199303ec58802002ae68006c08001e70091c0801008001f7339de080da09ee7c0006b60f20005e0800185b03c348006060648000e08b44630000bc805854bfdc003208000e9bc0ea8809a1c584c005408005f3604f2c80320803d6f00d64880042986e00048,
  0x10bf5c007002cfc4008a01ebe80002920dec00842256040006080797300034080160835b3700021c80bc07685c00a2080ae1300039880840943d0012c90f50800b2141c84003005d1140006080044504d568801e08511510001d48018080187101a3f480c2152cd8011808040b100f0d8844a080017f042c84803c42d0ec003c080015da7603480481933140002080189d008b7080060816baf0008d48022180000b653520804408562df0002d8803c0897e00078080284900f5b0810208002c58cac1c81246cf7a400080801c33039274801608dd98006208000491b4874818408016b500ee8c800e08741bf0001c0808a03cc9400a8b75d1c00160800d21216ab08066190a0400124257c0001e08001e70123cc802a0205b0001e01a9ac031e523c0800fec8258c00040a5e06700000c800e8ff5180016080006d08000df02cb2d002c,
  0x31aa300018ce4a8000180800da325d9708012297ffc001e05523000660800b57014ed4802a08000a3080010d0268b1003c080aa830002b88050b1d3b8004003de1805a2080006b07aecc81ae08aa98000e08344710004fc800608001751d5d3080a83687e0002e08c17d10000848032080240b001c608040080351705f8e0800c09be3800181f6398001a08013f300cd64801e08003730a4b78809003fa28001c08000d30c2f708062080170f1d171c802808117f70001a4803c0801e2b128e148054114bac000e08593b10000808010086194b0001208024080003b09ba78801248a10400b00a80bc003a08056e70017a080d40802ba5000e08810c080076100246080de68972400440978b6b00001c834008009493b2f5c82debf74a00070165300000e08001850192dc8006098675700002880229a68b400421000067366e10800c038598002408036110095d0800ec1c97c0024,
  0x8002830098d0807a0804e35007a9c809c08012af000e44851436dac4010e03dc80020001e2800016080089b00450c8038080b45b000a8480240800061080009519caa500b4080892700f64c806a18ace000200800a9902eca080660b528c00d6089d26b000018800c8ee0900066080178d0c95c480140809a8b00070480840800139b0153c8040034944001e080202700073880180803f79016098800602786400020812211000398802808008710dae08806e0800e35000fdc80341a8eb400420802cad062b8082c61287a4010864018401d4080329907c0248186091818900005081f8080033508006cd00a5410042080023905e81c800a0800cf70017e880660804b3100efdc809c21572400960800b03a2088880062a0b0400062558a0005a08073570003fc804a05a658002808132cd001038803808002692b61c8802801fe7800200243c800120801c990037b4800a0d98f0013a03c56c0136,
  0x800fd9012f60867a632e4c000a622728004202baf4002a080109100d5c080c8080038f017a70803608007f7009494802208018d1026d00802a08010af27e0348098b0749c006008050ed00036480340804adb012ad48072031110004409590800582f06e8000c08033790433e0802008010690017e080180384b000240800fb30643d8809633cbcc00120801ca317c45880241cbbb000522c237400322191e80052848afc003e031028004e1f6edc00dc1dc40c00840a316b300000c8206080148d21c040818c0a78d2b00000882bc080b08d0001b0826c0d71280082080c3bf0009e4806808024bb02f30c802a0bbc90003c080025936dbf8801e0800eb9001afc801008047e10071ac8014080179500260c805e2a34c8000608003a10048e48012080040f008718802008010210924c8800aaae074004e08001916edca88078035568000214a60400fa,
  0x19bd40014e0584ac012e08003c71b8c0881445067400018083a48700011080040801a87001bd8809e020f6c000a0800f6b32a8e881220800269267e9c809a08000971a7b40804a0478cc0070088c7c500003c8030bb8624001a0800d0f0b25f880060599fc00120805ebb01adb880220800a97001fbc801e178908004408176b9000c8080a80800377024c10820e08495c100015c80ae0d23180068126b68010c40000034e95d0803c07762805343623d0003808001bb45b480802801d2b00038937b400082080002b08005d50672cd001a3274b80016171a5c004e08001cf08004430227410002080071f012e54801201e89800ca0826cdd000084805c083a49b00004480300802cef00bb3c8006081572d0001a080480354d000220803cf7000624802c08000e37e5f44801e4e837800662efb4400d0080199901e3b48038458c8400640802597002acc8044086bf230000ec8016,
  0x80016700bc588006080007f0222b48014198d4c004608015b50308288006080075100378c80140800d8d08c9ec80300806fe30048dc80600800133020e34801c080c09b00024c80740800dbd03788c80340811c03002c4c801208076690035b880a40800115038000827c0811e730001d8809a096d8c004408933c04140c74e4025808457cf00004c808810d04c001208043930011408072080c99d0026f4802a08aa2d900001880120bf64c003c0804b65007e84801a080012508007c9015d790010080266900ef58801a02533c0040080083f007eb4800e05ef180024068800007c124548001808008bf04a328801a074adc00040800cfb00ae0c8042080cdfd007218805a0800455473964819e0f5a18004408008bd1320e080120800337009a548070080201b044cdc80ae08000a7059dc0804408091c1004ca8801008163750003d8806e080440b001444801001d1cc002408000674883ac81da08055ed01b5a081701c324000c0,
  0x8b57a5000040801606075c00020800eb70014908006761a5c000a874d10001e08047510045fc80b40823471000084801a061b6800040800e8f1c70d080360800a130391bc80b004439c002a0800cf15b3c90804608001a301656c802c03f65c010e11c930008808000e902ac60803c08022e1000ac881b217005405145622fc01b83b98ac006008011473d147c800a6045780062034c7c001008025b100075c80260a75f590000088024080017b090be080040c9258004e08001d3080055100b70d0018027c3c001e049fb0000e34c7b4001006369c00320800cb30d7290802e278ea40026080011900f328802a0e683400be0800199009df8804e3cc0cc016e080006518618081ee084a6a700004c814208002ef01c020806e54590c000c1d1fbc0168080031300f2cc804c70d88c03b008003f509947c801208000fb0800293027ec100040803ec50132488018,
  0x802d1f011b4480180ee044002c0891c8d0000c480300bfb1c003c0acbac000a080002f1e0f00805a0b232c0002092707f000038800a08002cf022e548006080a70f008ce88098050758001c08000ef0800137041f41002008a980001e02218c00220800167080048100ae01004e080b40b00689481c801fee40006080114700bad883d80e80c803bc08001bb05de60800a080aa1700275480240a062c002a25f0b00014085e7ad0001288030aa49e80012225034002a0f7d50000a01d13c00200801183000ee480be0805e2d003720801e3d7eec001a070d9000880ab2a00008060af0000692404c00060802a5f0008c8802808006d9028f9880f8202078001e0d9d2c01c009890401440fc05405240800be15d9724807005ac9c001208026530007f8802c4351d00054b956880024083f04f0000e08054ad81d8003c,
  0x8008e94ab62c80aa0800241078af08040080013700e910804a0806d7300031c802e2471a0006003fde00168042db000e01dc3f005220803a15000aac804659ac00002a0801c5503ef94800201ad68001006f918010e1628ac01560800ddb120fc08002081b2170011d480120493b8005a08006fd005b048016c421c80032a7eb5c00060d8b9800280c49f800320800823006ee4804c40521c0018080289f0744e480360801fa503486080a80807d1b00b4f080860838b0f00005c804e080b105000fe880c40ad760002c072098000c080477d002b9080460802ec1000d14811cd5193c02340802fb3006a8485ca059d700010080332b008610804a080694f000254800608003d7009470803c085b8800401095480062080089f005df480300ffadc00d60800755003a08800609feac000c08007cd40395c8030080008905402480120226800006,
  0xb01fc00de01c938016808045d9001c08814419b24002660855bcb000044801008058d30093fc802c08006c5002c2c809c8fa76c004609470b3000018806e0807aa1003a94800a0803b8100418880020822fb700094c800408003b9010a9480240800ce30022ec808608037f1003b98806008588410000c882803fa9f8015e0764bc009a34a6b800120800dff0052748026041488000c8a24d000060802d07005cd4800c708dfc031008052c3000894824208014a12a4318801c47a8100030087b03d0000308020080008b08002ab0340d1005e610e8400bc03b374001608001cf012e10801e0800db717880c800608004fd022e48803608000f1013e3c806c08003fb818a9c8050d08b3c002e08002f5080033b029b69004a0835e63000374813202761001c8080048b003a6080120815dd900293c803a080040707e97880187b38b8001a02c45c001608029a705c65880300804633005d488014027a100046,
  0x1efe240016081d2850012608150026640010a08004a9206524807c0800aab00363c8036d548180002080d4e7001174808a39af900066092d7c000605a118000c080008b08003f101cf4100a00800f0b03888080020480340004080076d0ddebc8108275334007e323dd800480800827025e18800c08085fd0039c082be1a3ebc000801cbac003408000ad08000e50d16f5009608002f50680a0818c08004a90ab0188068d7aea8003603b6e400220801f01002a78804408000f104718080300807e73000fe08054cde42800280a2a980006093cf7300000c80864b2db0002a083471b00004c81c608006a10058b080c80f2de0002a0805ea5001e1480a808091f1003074800c11e43c00de08032b3004b38803a08378cd0006cc835c8e565c003605a5b000723728740034b073540002080023b00644080102edca000d40c848800226c57fc0030,
  0x2bf180010080098f157ab8801e08007bb017c04802c02cef400540809d1500019c80ca080013d00bcb8801408008050022708088080007108000a30299a1006e0800d79007abc805a0833b9b00019080780672a00034024cd800440800a6300e6f080180a93400054080008308002a107ade9007c08001bb11a720819a0255ac00420800599027418801e085fdc03360803e570044c080b8080035f052950803c060ca80018080076102d1988084083d60000e0623fc00ea080004908603080641000035d8b628800e0800773053864801c08000b531e80480de080018507b2b88060080b9f9006be8803e08062fb002b0c803008bc0b900004480663188f0000a0801f390067d48078125ebc0080078f04000a08080ab001008805407ca7000620802bfd00e0ec81b01395dc00ac08181f70018b481640de83c042408046d3010e3c800c081780300072c8002080033d1080f880286f32e8003605b5e40020,
  0x8038e303d5c080140802beb000538800406b190002a09cb7c007208042730025c880d808009a301177881860864bdf000024807e07512002d2080055d2845e4810c02754c001e11dac8002c9b0d50009a398e14001a0807a9b001f48802e080c56b0021fc80ae0800449003bd08026080835700246480c008069e300146c8028771c540026033d78004c080f5350003908054346c38004e080095500353480080802851002b048042054a48002e2de394002c0830a2b00019c8078056c14002e082e3b10007088032080425b054d6c80760800db77d491880a2093052300003c80081089ec006a0801a0500ca20804a08143c300020c816c0801f850041ac83c6093858000e08016bd00363480d828811c016c2fca0c011a080fe930019b0803208088f30007dc806a0801aff0131288050073a78009a0801df9004674802408019c002608096c1007d90809c08732290000888018,
  0x8072c7000298837c9831900026023704006a08003730080d08092080813b00058c80760800f4d0036c080240800e8f0bf988811c08158c50001c080220802bf901eb1c803c08052090056dc803038b38c00120829f99000300803e08001150a7ef4800c1e04b4001623cdc0000609018c0018060ccc00084d4814000a08000b505d420803246e2e4004e0808acd00226080ae12bb0c02f408006a30bece480b85e0dc405f00803bb70014e480060800617094ac080160d5a140006a9e588001a08189dd0002a480222f9730001e08020c50179c4800c0800301009c5480120faba800024789840040080768b007fd4800608000e9013038801808003711d58488086305a94002e080070977c250800e162ba4003402d12c008402c28c001a08008ad001a30804207bae4015009fcf4005a08006ad663cf8801c78d86000b40803565004968803c,
  0x8000c50e74c0805a081bdf7001ba480429d45d8000c517d9000340800b9b089ef880bc7540900090085a9550002f0809c2d1298001e022024004608057b5010d10800e080033d0c03bc805e094543b00001880fe0800a1300fd3c81200cdf3c002809d04400260800f5b025840800c08029c3031088801c08011390024f08066085d53f0000b4806659cb980032180644028608018ad00c4c880f60803631003b3481a40c1eb400fe0888e310000e8812408016f92035508048080003b0b3b20801e08011f5001ddc80ec080c8290013f4800608016a914894080b208052eb00063c810208005f300f8e8812c080146b011580803008178c9000420800608238e50002c4800e08164f500023880040837e31000150800204375c003c2099ec000a251760003207058c004e08059450006a0802a0bf56c00100762b4000808013d916d9b48072080472f002b7880a608002c52239ec80b62a1340042c,
  0x4d61400700b28b4019a02a6f801f00800821005028828808000d30800557024c1900ba1f13ac0050080894d00c70c801c09c243f00000c80968ebb400024081b6cb0009188050080075704c3b8800c08049e500c440801e06101c004e080092f03a5688018409f18000a1000025831d2c803808156a7000cec80060767f8000608005cf006e3c8016034830000607d7b400ec0801db7001ce480b20d93f8002a0801b6503704480140802c41000db48042080e46d0001188018085a3800e44d4d700184173a18020a03060c0096055218003e08005db00356c803c02c7ac00400807741002d9c80200853cc00a80800a490050fc800c04d4a40460084bac000c08000fb13b8dc800c15fe1c00088e1c54007608088fd002b208002b5df1400060801997016b108018080025fd3c3a080700801a2f0087c0803c080024b0c37c88024080002b080003d6ff9010020,
  0x815799000318800211267c002208017cb00d800800c080affd000ac880ae09dbbe900000c8024d32b4c004e0718c800840800ffb132ea0806c0801319015918830e02103400640800397012f0c80120800dab2e0bc080540833ba10001c8807408023d500077080480800a850037a080540a8898003c080007121cb80805e080003b10503c80020800be924b6c080c64de6540018086c9d700005c8034b8302c00780399e400540804297002a9c803c972f6c023401dcc401ec067a1c00860803b9f000440811a0801e25009f74823402f71c0028027264000e6b7a28005e5aa5e4004825d5a40038080187d00169480460800eb70379b0804e08002e3037a4c806e510968001612fda400fe0b71f0007e096b2c002a08000ef04e500800a08074b700fa4481d608053ef001640800a080e90f0002f4801408005770034c480a8024644002206609000da,
  0x2c4b0001008007514574d0809c080028708004cf0084a9009608077b3000564809e0a0174300001081d2080074f01fb54801208155d5000498805a45c12c001a0bdc80022cb7a668006e08000fb515ca4806a270678000805fe18002215a79400200800871d1984c801c081961b00009c802608015c1044de0804e0800683004dfc8022080032b004680806e8c7aac00643a59fc0210080348b0218f48012022368003c0825183000c60802008000711af3608084080146b23f1888264037810021c0801e950a25c8800401bf9000c2080424300523c804e08029030007d0809008063ef0179b08046080022d01af1c8074080402b00d91c801c8ef6bc00180a128c001ed6fe780074080035502ef1080289b7840002c08114c50019e8803a271c44001808000611015a48090020994007a073cd0026a02de8400d60801ddb002d90802408014b7021588804808001cf087ca88048,
  0x49541400367265d0002a080010701d6dc80720806e4500496880d208025e1065f348026027ba8001008a69310000a880180800a13113268803c080003b08001b106d6e100060ca7ac000e0b6bb8006a08001610800199015ad5002c08023dd002d9480a20800e17001438800a05b83c002601f3780052080006b080017f0337ed0042040380009008019ed007b60803c080ddc500094880a47e6820004c084d20300013880180800a3100493880a408010b11bbb9080b4be37a800e8ddc268010801a17800ec0c859004d41450780018084e080046080188f00f3cc809008006a100a524801808029d507a0ac803c0807f3101407c80065a76c80042080036d00b4fc80120800137080030103b1910014c9c838001e0801f7b038714802408000c7011e9c80040e751c0026080356f0007d0810c0834fc30001f8806e6dbcec00cc15146c023a05e0f00016083ef6f00008480f0a4b47c004a,
  0x80110b000ea480284cf16401d00832d0b0000948064080033504e32480300804423002b5c80e67b25a00028080084104bff08026dc2b14002a080042702ec708052080012572b73c800c219c3c001a080004f0d66008028080006703bf1080142f316800300db3280168038f780156b9dd04010c08008f900decc801a11e6a0002419a758006c0803055003bc080a69b937c01a00fa2bc00343aa0f403deda775000c0a3c3b000540b64a8000c4524f0000808030370014c0800c080002f21b4e8806c0db310000c080ef4d00098880a8080023900aee880403a40b800320801543012f04801c08fe1d900003c80c6748bc0007205205c00423f1f98004a3841b4011a0a67b5d000010816e583874030c1691e4025856f7d4002a0800dab010cd8800608044ad0092d480167b3360000208008e9a8265c8070,
  0x8006ad08008ef00229d000a08002e312813080180899a000363d248c00ae08276530001c8802655a8ac004014accc005610856000700df6800290129e60000a080016708001f706bff5007808296770000fc803e085f0b70000a080286fab30000c08cbfb7000018806e096f08b00001c81b4b6ba9400ec4929440060080024b00a60481c60814ced001f5080c609e405700000c80626f34c0004e03da3c003404266c003208001250c09b880720801ead00578c800408474fd0001bc80200b74e400124cf61800100800175009af880260f0e54002e1ec3c0012c192888002c0fdff00048128f00007e0af58c0082080365902fd0080a8b7fb7004260802ff900533481208a2544005c0802b3100a2bc803c0804e3d03da2c800a080010731ea208008089853900007080360801b8307c714800c170be4001c01dcdc00b008006f7082d248078,
  0x80063d00354c81200800191207ef4801205ed58008c082a01100014080480415d00028bd9ea0007a08001bb0e323480220800f4700178880920802065011f3c801ea394d8003a08005db016df4802007a834006c196c4c00b2083645500007880800d5448013808170e90002a8801e08000290aee0c80ca0818aa3000408808c8ec28003a0080043f0a10408020080044500610080160866ee70000fc800608003f1009768803208003b305210c800408009550049148054b9f90400c208198eb000a30829e15954c001e080189b000a388026080a2d7004b648012064928008e53e404002a08001330dd028802a082187d000abc802c01cf7c00a24707980022030774000e0805c6f02a388803c08001d3019430809c40efb80078080009d08002771421a9029e0800d2d5632d4801837fecc00720bc478007402b2b0000a0ba63c002a080406101aec8801208143fb0002348020,
  0x20e360019c080692f009dc880a83cd2780008080085f0833f8806a0de8940044080287500640481dedb3b70001208008cb005cf480b00c349400d60802d4900540080b408046030016988086032f7400281c308c001e0805cbf001b00800c0800305080044900f0a9006e06bbcc00361000047389920c08e41328c00080c33740010080ebdf0041ac8276427cf803920800a3d00988c80480813b1100076c80284c359c000c13c7f400020808867008fc8807c0801b59016b90803819cba0017a148b140226a5c3600006d488e400660800ef90237a8800e08010fd00147480540a9c1c0006082a08006c141aa00010080188500a2008018080006d08000df08cd9100440812f830002a8803608051b90073fc813602dc9001523bea6c007010049400540de87c001829befc012808bd7400547b10e4039a1102f80096,
  0x3402fc007406a534001008004d502748c80083744dc003a08003010086108054670cf8001e10ddfc005a6c2a480024080023908fd90804e08ea34002c0803541001a24804213115800102bcae80030080049d20b96880020801afb0ece1c800a080258d01ec00805475c7f8002a514974043a0804f19014ad0805a080173300130480281f82c40006080037311fb80803c155f8800924eae7c003c08003df2a9d7c818a08001af248c8882544630d000d860d600005208067e5008e5c8002055af800224da36c002c081d107000b5c801e08016e5018b808028658d700038080011b00d940801623420400267c340800180800a81baf99880784b6f380076080109100111c800c035754002408650b700009c803e080005903b92082460809b59001424803a4475a000840806d3f0060d8800808eca11000028809408002bd0259208020,
  0x830fa10000c0800e36060400ee080015101bcd8801e0839f1f0000b4800e080dc75006f708102048074013e0801acf0029908048b5ed6000100801aff007d40801a488644002e080048b009e70805a08005cb03096c801e707c4002b43735c802bc0f3960007a4021340126080023909f3e080100bb38000600800035080035505ab410098082656d0004d0800a11f1cc00120803d330044e88036080dabd0046bc80682f078c0028048534000c57204c009808015bb0ad2fc807e04e1180004045a80004408031b1001b58801c100000b08000294c83c1005003db20004605a69c0024250fd400b402016c0032080063d01cd80804e0800c95264554841a080a4630018d0801c175f98006833ea080064080006b06e8e080440800755002458804611814c002408240650001d480360801147007c9880f20b553401f8ad914c01e003c70c0004,
  0x80071300328080c40800e5d00331881e2029e1c005acd7d80024c69c05800cc9589d00028027300005408032cb0038288002080075518dea4802870ef54000c0d224c007e04011001269dbb6400260800d810093f880dc08006474c7ca0800e085d87b000074804c0802ed303c83480440800e750012dc8024b86e140118232a34000e0804b3b007870816c080160f1d8fc881aa0802a1300057c8038026824003a03dec0005a0a4082300000c801e1573b0000808002e32ff4408084716d3800240800bcf054230801e0809b9500a87c802e0800db700337881b208007bb068464838808546ad00024c80507f49bc003a08027af011c10803e01f87c001630e29800320800bdd001bc480060cf698001e080036d0378ac803a0802f41019c6880a20800fbb06093c80120800611833820802a08146b9002274800e0801da501523084500800b510056b080040d19280024,
  0x80a5f700a03c800426fbd4003608019c7003b40819e2a4b5401f4080907300276481f008003a11a801481e2057f58004608001850322bc808c080b39b005f3c81c6027048000e0817e150009d4802e08001f7080020b01b271002c5ad56800542e7cb0003a22b99c000c080d6c70026c4800817fd7c005a080b1b9000c808012088ded500005c800608011590aff30802202db4c00c008000352002ec80120801279353778801a0800b570065b4811208003d101977080c0025ad0021c08010254b4d588384028b90005c155c68000c0800125080015126018100b208007cd00528c802408001b743b9cc801a0bf1200190082bd0f000180815c063a680062084c74004e046d780006021adc001004077c0012080037100b7a880200800b89008ae8801c080011901386080380800d2d04f1b08028427ce0001408004e10149488030873008001e08222550002b4805a04e0880174,
  0x25fec00ea0800ddb0025688276075f0c007e0801e4f023310818608bde0900009c81f208001c100d08081ca50e04c00d2080161b0afc58800cb618f000120800119080032b010505001e080279b006c708036756c5c001c08099d7000324803208009c70389a8800608000b3017b7c801e07588000240202b8004c267d20000c10b2b800322de3d4001e28f6a8001e0d536401de1dc1300078050a00000808000e9080025701687100de0ef7a4003a0800841726fc0808678c55c0250080025f465c5481fa080640300fe60810808006c5454090805e0800a6378b72480420800851082a10800e080b599006164803c0803469002a8c80d2080123724d378811432a95000063baed40016d11b28001208108d9000ec4803e02df88000a122a9c00080b92e4007205147000d619527c00480455c4001e2479f8002a0800e3b04ded48008,
  0x805a1f009338801e0806f85001834803cb69614004c98a42c00080c9bcc0004080226300243c80487e11f400140800e350025fc8088080102b089b5c804808002dd12156c8012080f02f001608807a0fb864013e0800b110178b8829807309800f8086b63b00018883d003ceb80038050d580022d7013c000c8616cc00360800b93003d208024081259f002c88800808000830256b880661ff93c00be0800053080005914a78100c608000a702577c806e180000d20c9d88022080083f327f3c801408aefef00007c80120821f71000118822805271803c68673440052c130680048080264b000b88805c0b654000060800f95036074808408378cb0002548030080031d4fed048040080090700587480440801d53035c5c8064080228500c7bc80380803acd0009ac801023f19c001808031b100501c801408025ab018e6c8064080033b0392ac80320804453023ba88066db5b64001c08325010004d4809c,
  0x802b310155c88024080d03d00877080420804b1f004e34805a08119890020f8801209127c0022080178d1a65b0802611f5e40036461d5800f60800347033f7c80460801e0700b9a08002c234dc005a0808c9f000a188084473d2000789d231002f808000c71341008044080006b080010102d0590010080003b204d98c0d401a27001020912dc009a08010bb4692d880b0035a08010620e554000c0e35a4001a0800ed128094080100800e17009a208060080138b15bee0801817b9b0005059d130001236497c001c0802753008afc80680825dbd00007c807e0801ab103c208802a6955cc00b466890c0016080021d06c00083baa271c400ea08a52800f0085b1db0002e881fa2796ac020e084dbf90000a880443769c0001c082d205000168800e0800e2f0026b480120800f6700c368809c08001f72e9850804818a600001c0800cf1018618808c0800c910368508024,
  0x8010af002358800c08003370c8a008008323e70001e0ba0f19000004805205a87000d4048a180102bc3914004e080094f3150e8807e08092bf00dccc801c08001373b32bc80b02646c400160800095080014b1308a9001e080708d00288c844c8d99ec00e808077e90001ec81040800eb9005024802e08000890800137223b01001a0802d070022e4800a08058d301c06880420804ed10083f4804a146620004608a6e2f000084800e080205101238880101f9c68000808014b10018f8807e03544c004608994f90000c0803e08004a90042f48040080860900480c80ba07dcd00030a9e810000203ea94000c080106901e704804208053e90057b08016080004908a6248032080191b031c408046080dc490001a4806e080010f08002f5010839001e08004690d8bbc80043a020c0270200f34010e0809bb1002778838a104c04017a08000832a8d30800208000c7020734802e083b4010004b0801819c20000447284080060,
  0xa8e0c001e273fc80024080229f003a708016208af400ce0813c2100014880481536280022399b04000e4c262800c45fdc90003c0233b803e428e15000a21b05c4005608012b32fcc20805aca51f40006030460007e1cc85c009608039290003e8801c51d5c0000604f794000ecfb348001e6c0e2400669c0770002210f704003808e69950000148012b1ebe800281f5dc800560804bad03c4cc802208000f1066c188038113be8008a0800955001d14802a080c6b900016080300800071080011b022641005a08215f500025c8094081da610002948662080476f0005e080b2087ccbb00002480568b0990006002f1b0001c174c48001e4352f40038028f1c001e2db210004608180670001d4802a080007f01ce30806c08003a1120108802a0cfe0400020803275011ba0802a52d7a4009a,
  0x805abb010e2c80ca080012501231880c6b80194002001f8ec0012080975d000a48800404d7300096081306d0036cc80200235c40024047194003608001f7007a5080224a8554000e01e3b0001c095bc8000e27e09c00720dd70800160801a0316d49c800808ab0d3000094800abbe4f8008608020690ab76480760800bcf03e49081ca24e95c019c08072550023dc803e08272570000e881ba4f55340056080ab89000f288096080213500553c8384080021d0141f480400807d7700231c801e080049dae65b880aa0fc20c003a0941d0007401c6e80018081ccc70019e8802409cb50002e02a72c00308eb4d40002049030004014d450001809ed600060084b04d0002a0801808011c3002af0802008032b70012d080a60bccdc015c3e5cbc00e605cb6000be41e2e40156023a7801b00800883130b488002,
  0x8009f7001c088156080fabb00015c80060ed21000083b77a00034080cb29003228813a02cabc012608032e9074938819e0807741012e74800a09a338008c0804771000e30801c0414d8005008003fb008728802277688c00180800e5713305c800e08011d70017d880c6080179b0aeac4805e080187f001aa080120801933216f3c801e080051b00c0c0803008052eb01086080bc957f380132081d471000a9c82c20814cff000780827e083814f000364809a080392300d350800c080dcf90062888038021188002209da6d300000c80800802eb7010de4803c276db4003a080046387b568803663b22c004e4115100024097a439000018801a88e27400044537bc001a096f6800300845377000058809419f410002008001eb422210801c08000f12d86888020033e08004208121b70024748016080033db3ac18801808009851a69e88276150bac031a234188022011ed2801be,
  0x802737015798805488dac000a8ae86100218281d4003de01f51c02d608d448002208006d9026a6c80fc059e5c006c08008532690ac802c08008410932848084080612d0003f48004074f6400180263c40008084873100008c8046081f2670013b0801201e08400060803d91053220800608007eb496d94806208002d700691080284dde40003e080009708001c122863500341797e4005c08091db00f2cc8022108120000c080020934627880021b64ac00ac08a827b0000248012178ae80030025c38004408001373d8fa080460800ceb01fa4c800625330800860800233bdfe14805e029d00005a041f34001208012df0027d88008080478300d62880040809a4b0066f08026080f0a30002bc80282fbaac00b408001399aef0c80ae080083f3e133080180811d250001808020080003d08003b30eeac10034080024b008e98802a0800a9f152de4806e0fbb1800e408018130009a0849c,
  0x800959334b4080a0023a00006e5c955400761b24a8010408037d50018d0801008008a500b610801409de033000008801eb456fc005402891c00c00901b4000408242ef0001d4807e071e80004e08008f501c134800608005fb008da8806c08014cb33870080aa2a1ec4002801f1340692b5b0c8002425c790005808050ed0027c080660802861034fbc802a0801ebb07c6e0802a080065b08006fb003aed004a0806187001438801e10e364001e01a5c0000a03ce1c003c0839ffb00039c8018080164f036e4c803c7bd1dc002a65f26800060800071080007f03ad0500440802803000ecc8024177df400cc08000a301f6648052080cee70001e0802a60792c001e08015831ef210809e0800463016e2c801cafd5bc003e089306d0000a080120802cb70042ac8042c0f17800240800aabd37110800408043a90011b880180815647000108801e0dfd4c002408020ed0e22248006,
  0x805ae5000648800e01ae040006052750001ecbc404002423dc5c00300802c0f0013e480a60ba78000020307dc0012daa538000aa2da040048074cac00ea080faab000420806c75709800140807a270018a080280800a390025b0802008000670343308004080074f0027a8806e091f105000034815405d8ac0476080035f00638881ec080009d0cb800804608000e3080011b268e8501f408303dd0000748006058d8000420804207000524803a0ee878000c1fdfd0001216ebac0006080044318a5c0801e119c7c00b0082746f000274807838c56c001007524c003608000a3037a88802c07397000be0800c4100654c806608000a7023e38801488e4600016080d013000444800203d3f0006067ee9000b86c4e0002e408002d7080032b0060e90100142c38002c08071830003a080360809cbb002344800a080160f1b3ea0806808eda9300001080a8,
  0x8037030053ac803008005650129848014083f10d000044800408aa8af00006c804202ad08002c080009708002a10e18f10178080586f000360820c489ae80042080d933000134801008006ad11a4ec80180800067080008907557d00200dc06400c606bb58001e05414c002269136800243dc6e0003808004e1149090807c080055d0146e8812c0aa5e0005c08025bd008548832e085100100009c80120804b3b00154880421690bc002436ba9c005021d51c0010080007108001f7034045005a0801b37002d788050080015b00ed5880360cc21a50000048076084f6df00003080fc0837b5500058881f20801b3b0233c4800808001bb08002a10107fd00541ef73400b419f51c001e0805e690154a88018080136d017678800409c000003e068e9c009c01c78c0046160bc0048c0801faf000b8881c80801aab00f258800208022e1002b1c800c288514003c08033f100739c803608003c75163988028021d980078,
  0x80585d00401c80180804f81006164802e081245b000450800c08054370004388014080393d00b81080480c2c60005208187f700035480060801505036ab0802ab6294400321a438800640803aa9000db0803808002650772c08052080022d05c5bc85f04acd74001e210e80030c0800c77231bf881060a77e9500000c804e0806dc10003c080440ac7751000008801008004090050588030080035b2d8088801e84c2dc001a084b6190000f8802402c8000024285848000c08de5630000208064082f543000888800608038c90023ac80060812b870006c08006082aa91000294800208256bd0003d080ac0800115011b3880080800a7b016ad8804208cb90900001c800a092b36b0000308048100004f082320803e08080bd00b01480a6080288100de1880380800da3004cd88012020e4c004c08005091b249c822a6cb018021c184e2000580803d970004b0807802490001620d754400360808957004050801808046e502f2e08012,
  0x177b7000380835cf30001608058080046303a650803c0364f8008a08000a308001f30215ad0002080b7ef0033208076080150b00a884815605a2b80336080f01700098480c6081b9eb00141080081d18c0005abc0e9400460800209014a008044080771d0015388018080307d000fb88066080159702179c800412e61c00021a9870001808019311e43c0803cd8d898033a08001b701692c81804bfc24004402cdec00160800f0b22c9e0800e08065ad000944800a627bd0003c802338001401ae900022080003508002693865ed002006221c00366cb260009608026dd0b1afc811e0801139001de88068080061700a1f8806603749c032848d524001ec0d710002c08104390008a8800c080480b02e52080180d9c7000c4465cd8000625542c0012080009709b328800e0855f310002b480304d4eb4001c080018d0644f480900800859086e2c805062e7b40024,
  0x3cd580001008000a708002e7068a61003208027af0009ec8022089b1730000488012080023b18d1048056832918022828f98801a80800bcb00199880620800f31180cd480de0807d4d000388812c0839dfd000670801008013f300267080140510680052080009d02163c800622627800500b3978004608061f10025ec813206ebc80008080247d01889880940458d0006808bbe0700002080300801297043d80801202d8fc01f633327000a23749dc00f6080020b07e54083b0080223102cfe0803008006a3002980800c2953a8004c080052923e0b0802a08001b708003f5031465001e1a8bc00098070a50004e082324b0000bc806c08000591173bc8046157a700032080121f104474802a02eda800b22d04ec013408215ad00050c80ea08008ef05766881d20c300c0018124074007a080ab4d000530807e0804609048184800a08000fb094f20804808003ad10d250804812a7400018,
  0x80074f02e194818008017e900c96c8074c4958c019e08002590b5ac08012080396b00226480de0816eaf0005e0810c080d67b001fc880980802b3f00a55880720809043003454808808286af00059481941acbdc000c073ce40064021cb4009008037a90085748036b18a90001e1662fc002008006fdc9393480c01186c400fa034aa00030080109d00fb40802a0a06d404a60800a63002ea080280801529001d7080b016865000523a0d040014021ee4000c50839c00ca0802573059b6880320809b5100040c805401b52c002a080078b0a67488054085008f000070809ace64fc0020080562f02632c801808078fb0165c4805e1fcbf0003212cebc004c0803b210003cc8072bf8a70002c4cfee8003a08000470508d48008082ab3500083c80160800e7d002f58808a08006cd14b35c807437982c01a2080010fb923f8824c08008590843f0805c4d1c58000c,
  0x10e6bc00b208002cf8532488002082ec49000a0c801cc7e1ec000e0518e0002409c65801806e1d7800dc080065b2612a081a01824a000120803c0d034fc482dcc539ec0030080d55f00037c8016043f0800180bd348007e099174006c04ba2c00660800089bb744880d408027b9001d00803a0c2fc4003003e16c004a08013c310e78880600802da10008c880061dfbe4006a080003b080028119b79900fc0800a13038a00802a05bbcc003c08331c01040a91a401fe067990007e0c731c040e0806f4d004f2880280825a800388c4fe800880802e3f000618800cbbdf7000200806b9f011870806c08009fd0042c8802e08005b3131034804a3361d80024a2e1e0007223e364002e08046000d20803b8901e7d4807265d9a8005c08002ab0093e0803075bf00003408005ab01174881320284c40168,
  0x51ba0005a09c0ff300000c814a0800e7100bc288248081e9670003888424080003d7aaf00800c08014b10201488002077ecc006608043a50014d8802e03e544005434557c000e25aca8000a08006fda915bc804a3e0ff00024081294700042880100801247005e98806c0800c258f0a9081b813cca0003a080005308001010ee7dd002019b1fc0012080553900f848809608003fd07925c80d608014332e20908018023f4000c008001a314c940802008008f5350000801208000290800515153fc500660805aef000a7080520800aa903d83c83623901e8000a036aec00ea080954b00624080300800209358ce0805c9a4c6800820227c401c80804c99001b6c806c080010f24abfc806e0221e001540d7628003207504c004ca2744c00a40d8a0c002204ad900002091c2ab00003480121cc768001cd73f70001e29f694004808062ff00039c800208000d304a8008012,
  0x41c2a4003c027654008c02c2e4009004eb8c02e653365800320800dff01a3ec8030080134f01231480403f426c00480800209080024b040be5018c04a9ac000805aeb4007e06c280001c080103d013ff8800609678c0068a89f040042adaf280034028c80002002a34000d80800e2700a9d080400801c990012f080f60639b4045808024a1024874803408674b9000084805608005cfc0d2a0801e019e7c00180800a490ac94c800a08002cf044fa08024081aba9001128801408001eb08003f100c3b10006032c2c00365fdd8800040878d6f00003080420802b33005964809802489c00b437b7fc000c47f9bc004c0804dcf00314481a40a407c00380867d4b00002c801805a674001e08001f307bd008042083577100007480c6080a91300a210803c080792b0008388024080043f01ed30801611fa6c00180804813010e0c802c081027d004244802e,
  0x80001d080006b46bc3100240806ac90048a8802a0802c9300057c80300cb034000c0802fb3000bdc80020eefb800100800dbd019848800c080062b04770080780806ee30006f08048b66580001a0804eb500170c80400819e4003c080035530b7e4803c08008bd04368c800e08006491888c0801e01dbf4001e08373270007e880b408045610021a08018080118d011630809408010bb002e688036528a7400420809cbf0003488030bafbb80368509038012ccd02d000a2588c740016088d8ad00006080360d8714000203ad90003408006650026b8806c0801885005910801808006fd08008270033c1005408227d5000108802a0800241019b5480c20a16c000720805281009e9c81142b4eb40094021474003c080016708001f300ed3d00144d3354002808032350006848080445034000a01c638013e0b97cc00600234e4002608011fb00148083844b5008011e0802d0701125c8024,
  0x85fdfb0000cc80060800edb001e1880060804c7300300c80180818239001f8c800e2349e000820803b7b0026048036080079f006cf0808c080011900e2d880ca080109101beac82580800527265d6483c018a9bc001a08007ed0028a080b832c37000aa0cdcf4000602bb100016080444b006f3c801208000431e5280800e0809ebd0018f480220800e5d00846080d41c1678003c080025f0cd0008018299270002e08026590014dc802c08028bb0190cc8006080560b0021708012080f0f100016c803423b194006808001010cb77c801c097d1a500000c802a2606e8001a08006f702650c801802749c0030088778700005c800c6d740400040801d75000dbc800203c8c000820800f4d4c3a4c812e0520a001b008004fdad9380804e0801a931f541c8228675464022e0805209010aa882b80801181001738805aaaa70c003c028e8c002e080016f00b1c0802c0840ea300009880280817df10009a88024,
  0x192e90001805e5a0001ca5d66800067184f4001804e984006208115f9002698805a0806a6900097481ea08011a506fea083ba08000830223d480503e06240046080047f009a80800e080013729ac448004663bac0020aa7f34002e080090735d540800c081b9370004688056080292300334c806616a990009608180ef0002bc801c080161517a4ec810e0e4690000e0800f17226c8480160806a8d0008b8804e036564011002f084006002ee14005403017c007e08017b300228880d60851d4300005480806c3844067e087b08b00002080123d85a4000a41e6f80002084084d0005cc802e080002905c8c8803e04d2e4003a5a2418004e08513c7000264803608008ef02c43080260808e63002d64802201bd80000e080105101a71c8070047f04009e08006a110c708807808000bf016ac880fa7326e400020800047038720805e08005bf018a148090,
  0x3a9bdc03ba0a69f7500000880240807a4b000a10802202e9a4003c258114000e08007370035a88016081f4d500015c801413f64c001081090c004e04ccc8002a0801a8700cabc80122d0210006603ac14001e68c388003608020b90ba1148452080044902d0c880042659b00056082b19300044c809609cfb800481d1508000c026dd000461363a4007251f7e000480810e53000c3080260803f3d01880c8016080079d2b9b48803c0800067069d2084b2062be4000c030454003c037d440022081c71b0006d88042080671300054c801808080e1008bd4800e61ec28001c08006110448e0808408071f50003d8805096cb08001208b7b63000014800a08002410069008014080510700165880820c5db40174080bce10031bc801a2e30a8009c0881f11000080807e649dbc01da08002a1008a10805808004d5081360800608060790055ec8002,
  0x800a131e099c8014080019108b7a4803067b64c00f00804e67000364802a04f6f001300eedd003c002097001aa08077d5000294805c02a02c005208368bf0000608008081cb8b001190800a6fb4fc00149a48940046080d8bf000408802a2ed184001a0802c93000a008034340b18005c01c9a0001cb2372800020c128d900000480242ac04c001e029ea000120804b310386a48004030ef4002a080a0e5003960800e24752c00060bb70800247f2bf000c00800f4f008fb0802817982000c6080b9ad008d5480c203faf0032e01ee9400660800751017c28800c3c2b50000c089903d0000d880c608046df00077480140802bf30006948030072ed4001230d340005408822800a80804df90005c8805a5d265400360803e33009508800a0803215007e0c81080802c8707c83c80380805b2b01e29c80a608013c3003b8880fe,
  0x4cbf8007808000c108001f70d8e79007c0814da3001890806813a3e00010080a9b100174080060800dfd006b1c8012080048b5711708060026a30002608005110a37e4801c080011b08001fd04cbe5005a08021af0357788048080da15001818801a080069d02783c80ac08004fd277c5c81406615d4005a27cbf800ac08000b501ad3080480800059080045d0e1c6100082773d0001c080079f008e0880fe08000b5080016710c8dd010c080014b080026501302d00ce080020b080067900fe4901607e12d8005a06c80403560800859012178806a080748900047480e608008ad13d918801e01f84c000401e6b4005a08002516825f0802408005771d37d880a402dc20001c080654d018ca880c008054a90223c8804e08014a10696fc80aa153a28001e08002cf0688ac806457207c0020078124008aa97120003408016db00130880aa080207d00954480dc07ded4009046c28400c205e138006408002f5b490c0807e080468100312c800c,
  0x3b3ac001a07e4c000401a1840001801e6f000d8081435d000de0807a08085a5014014806408002e30a20e4812208025e10cefe080301cd8000066373174000a27d260008a02241c0002c39a88003c0801d210507d0801808010390324a080400804fcf015d20800e0804fa902b2ec8028080c803002d5480142ca3a400ca080066503aba88168084a2a500004883001070280272097795500001c80224ad0c00038087855d00011080060809007000824803002431c00480787cc00060800043080010da4102901909149e800c208000a708001013acabd004e080059f29e37880300836f410000c880461a1e7c00c210472800040800f43001fb0803c0800dc7001ea88074a8929000462b80e4005a069ab000080939a0002a5285e4003c08135530018a480220800eb1013890803c0856dd70000a8820c05bb40053aaa729c0022080169306cd388038,
  0xcf37001c82d1ae000760a6063900000c802c059aac000a08005fb007fc8801208054fd007e54800e0a82d80202499764000e080d4dd000218801c0804bb3000c30804e33135c002a08006d34b7f80804e179dfc00022bcd200048d36ed000b2083f80f00003c801208000e30347b8807a08445e500006480a20800a990032b081ce26376400280806ac1001b2480fe0212f8036a08001b704b5ac80748f1bbc002a025be8000a0804d0f0292d48048a94b14001a08047bf01d84080160804253042e648036080854b00df388006080265300648c80e4029334006eb449a801c22546a400843ded0c005e080010714c91080da080944f002b7c80100d356c005a0894907000018801808011d100280880020814855001f1c80100800185086a9c8002081a6ef0002f080841548f8067608006df9912fc801802ab64005a080098904fde8800c08002d71ba7a08036,
  0x801b2300133482e6845490022408e0a9b00003880c409f4e0001a0808641010cfc801201c0b800160834f7300021c80a808143cb00017480920851857000088804035fbc8001e04a3ac00320805d550013b88108080121d0038d881a2142314000c0b7864000201a078001887c3b800242460e0006a082a07d0001a4801e082932700087080120800097080010d02fa9d00ae1f7fd000f21e0d6c0118246bf403fc080ab010027b480ba99bf10000e25c874005abad580006a01d2a400620368d8001609b424003008003351647b480020744c8003408002ef0290d0810a0819cff00192480de08000ef080010f0173e1021408000f1010f08806e080011508001af00e03d00300c6bec000a0806d7b0010688018080652f001008800ed9d224001604a010007a08010f1002744800a08045ad02ec08803008000c101a1a8800268bfac004808013570b0bfc83a2,
  0x80188500c40480dc080096b07fcec80fc2f430c05705b611c0078080254f0013a480241cb27c0026459440001e08006a10288dc80400804f19003e4c8030080368b01b24c80020805fa101dd20808408004c76d8f98801e02d934006008088670005b480460800f070937b0818e08007cdb579fc80340800db729b38c800ecc8330001c08037c9031428807e58ab5c006e20b460001e06ce3c0018080227300573480300754cc02da0804b6d01176081ce03129c003008003fb0a0f8c80960802ce101a658803273a62c00120800cb3020bd0800c08001f3032d98803408b4409000030800213e34c00822838d8009219cae4003a080564d001c5080b00803ebd000890807c0800cc7003888808c080169312f6a080ae06176c0118080c5d700984c804e08017d5002f58802a080534b0004d48026081186100057880760808c810001ec802408ddc410000548038083bff300008c802834f3140134,
  0x1ccd400bc3d6ef400222de76000440b71e800640201f00038090f9df000020803631783c001613a8680050080c27d0003c8800a080b6ed001ecc802408012b50501cc8002080a5d300149880840805c0b00314085aa01cc4400066ba12000020295240016284af0003808000290ba7c0804676a82c00302ac054004a06584000340801dc5009138804a707b4c00f608035b7004d7881aa080094f0100f48040080085f00444c8054080095f009da4800208bffff00002880660800c610494cc80480e096c0010080061100468c801e080329f0088e0804e97ee640006a37ec80062080386f0083e48064080016708004fd00ad65002491b96c000e085e3730000688012095fd6d00001480820825b010005a080080801b4f032d50807001d1f0005a0808f8300b694807808000e994023c80020864925000218805201aa3c0036aa2cc800a23f366c0050,
  0x49833c011c23f2b400e4080113900409c816036774c03e0825d6c0040080038b007884808608001cf0800305037c01000a055c5c00324aec58004803147800280800c410195d8805408000fb080017f028201001808001f712e97080322a4574004208002090164a880469924e4000e08006410079c0807e1e536c002a08007b5bec7b081740800a93004cd8801c0803a87000ff0801e2687ac008a0800a7f016380800608006a300a05c80c60800017080003b8e48c900080c64a8001608498f70000fc80c8083d24100005c806c08023ad005c6c81240803c8900d404854e081e6e30000a0800c08030790019d880340801ecb00cea0802602e54c002408017d5002164800a09a638005a12f0e4000e08133f70000f8803004a038003a222f24000608009ad002ef8803c53e410001a0800c911c0e1c805e01b360003c080e34d004a28800644d9b40012080c013003a08803c08004cd00fc008252,
  0x80263f0d098c804a0a54857000008800408002cfbc6bb0800608019c706ba3c800c0800139012444812c0800151070404820c05e24c01e0084a2bb00004c805808069b3000414800608e1af30000608020380360001c01a3280006080007f090144801e0800fb50e38e08006080060716deec80084dd8e4001018e4cc008a0800071060390806e4853bc020492b6e4036c1f0b340006080091d00908880dcae8fd000142ba4f800300800199158078801027529801200801fe1001848802a0800095080011907a5ed002608000e5080046301a289000a08217e7000c9c800c0800727578a0c8030089ec9300006c8006065bb0015e080098985abe4805e024af800246a0ad00074116338000408018b3222a80803c08015bb0027188036a1c8740062080006d0255f8800408000c5018e10801208008bf00534c800822cd74000a08001a508001c9030319001e08004a30030fc80b60817e430022a080460ca4640024,
  0x8001df10bd10807c0801d71000be88132080440b0009848042083dec500009080180345c001464008140042037c3000042b0a5800060807fc900272480260ea7f00024084839d00005880068d4ba400b82a3e0403140a6ce4000a0803fcd0560d080620800cfb00529480120800f675e523883160800f25001f148174080a52b008dcc808c08cacc1000014818409daf40014086f0c001608000d308001df0196e1000201cb14002802fa3c008a03946800080800a7b002e7880420926175000034801eca9d48001e081297d00118c802e157e30003008c5bff000090805017f59000f0083b1d10004d081800802f0901dcf080060800329005d448016c69be80090080015d2ee3d88012080017529343c801e0800fb3001d58800c0922e0010a1a3c2c032408021e50051c4818c02989c0048a0f07c001603aef00018080006108001a51fb6014078080c2030072f08042,
  0x8006ad039b9481a60800607056860807cb4a9c801f8080438b0030d8813208000c50ac884800625b0480014087c6db0000a0800c082b05500008880d208027af001fb480060800c31001738809c021c20010808002770800335025a5101c808007db14368081d20c80dc00360330f0003008016e50a8b7080261000025d06894805e08001d3126558802408000a706144080260800269045ecc80b80802abb001e6c8032ce8d6000580d1970002082eb30001e0805deb0003a480c018eeac00364e0e980018087870100009880c6bd1424010e3b1d7001c0081ba07000210802c17f848001c08000b508000c509e16100260a171c006608003370a61a88052036264001e18c078008a02b584002085704404480800a81051da480d2080041b21cae0802004d62000220803605070104804413410400169f22680044080079f1e2b60805a8a2a2c00161000800158,
  0x80015b08005ad020ac1000e030f6400160800425080045d00670900ce080883d008a348094048834000cadcba4004408036070389bc800408000610514ec805a083e60b0000488048b7b1d80012088fd6b00006c80320820759000340819c0925ced00001880242448c000620800c2f37568c81360806bff00279081880807bf100208080300801a6920bd60801608004d50061bc80080856f6500003480461e7a88008608001f7052a3c801e08000e90a739080d20805e1b003274825e0821a91000c10806008082150009d0801c08239c5000df8800805df980094080abc1002e8080f653859c00aa08010af0d2f40802e08000ef0a8cb4808408003471ff614804809d85402c608000e3080031d00fbc100b80800515004530805a82821c00360809a7f000cf0802408353ff0004c880200802209001b58801cb05a1000489ee620002a6363e4000c066654006e657898007e081e83b001504802208065a1003078800808002cf1310d8802e,
  0x921fa800e639eb94014404585c00dc0c91ec01bc47e67400320800265080037101682100540424a800100956e800e0083ff59000128804e0c2a74001c0801591000e1c801e14bc08002a0800eb1009984806e0800dff001fb8801c0800013080001f4ac821003e080013708005bf01f07d0046db1488011608029650174d4800a0832d3d0000a880020804945001d9c80120e77900040045a5000aa0802b5500991481e00582f40088080198101860c8002080005308005f308153900460801ce102628c800238bc78002a03accc003047344c004608004fd004d88809e080064d007c4c85040e3584001e092fc85000038803a055d4c001e0800edb001cc8802608089630082b4801e047900000408c4979000018800e0800d8100dcf4802803774c010808059ed028c14801231d14800c002db5800aa0366c4000a6037b000424a247c00920aed480004,
  0x41149c0040080480102564480560800b0301a84080cc08011450211b8830c0805e450002f080c608010a500f884802a080915100199080c4080028d1688b880aa02898400be0d6f680042ce244c00aa04930000e2080097700396c801e080028300a5008020110d40000a080038f0189cc802ac3c8b80038080085d002eb880340812c6b003a808038080100309305080041e83e8003c607290006208429c02b608001610292e0819816e330037a0fe0bc009c376664001008021c10e652c802cb59bac002408e194900004c804c182964001e30f930000c0d7b98000266118c00240800b65021a84804e080da59002590807808000ad08000d30a3d81003cac1ba8005408004810088a080421715a4000a3be878005a080194501a934802434ce5400420800a2114a9d880322942e40022085aa000260802c3509220480160849480150,
  0x800c6d0014b8806808180d700047880160812aff0005ac807208000357a2458800c08023290111c0805a157d7c000e081b6350001d08022080352d003c54802c14b78c005208008f503783080324f186c00464665c000300800aed008220801e0821ca700072c802a04cfb0010808002c5028a4080d408003290b7c28805a083b94b0000648136080001d08000436522790084086790700003085281a83e00012080669701cb9c80684683dc002e08096d1000870803208017270343dc807003e84400080891f2b000064802a0801acf0046b8801e0800409004fdc802a4a7c280058087879100010880660df59c000e08088d300ee00805402a1880088020e08000e080c9eb0025cc80a09fb9ac000208008f9002458804272a2f4002808009d91595dc802c0802627001c5480884d0724003e0802d4d001f70813c231138002008014b70019288034085a0850000308014080203301e5488024032ae0005a,
  0x80010f16830080b402f65800d2080fa990007a48084080a07900b16c802a08040f70170b8804408411bb0002308004603d3802f60804a23000374800c08005d103bf4480240825ec500035c801641b230000808002d700e38080300800f25095960803614c09c00b40800dbd05236c84fc080019101422c8042039ff000ae150f9c0042081e9df00009080420801d5d00e664800e08005f30dc630804c080283d052ff8800808083b90029088016080f8350029f4804e0800fa7003c60806e0824ee90008e4802408037a3004b748004083270500006c80aa0801115305ae08016134afc000c034dc400b608004a3005dd0801808007cd09d48080ac180000d325a2880323c867401080c663bd0000048012082a23b000310804c0dd148007402803001502b09d00660080326b0009508028083276b0001208024080031d0f664880380802029069b08801e080085103d19c803c5c9c440028037a34000608c76c70000788030,
  0xc26a4003a08001514dfb208084081745f000c48801401e4300006cf3bbc001e09bba800240801b2f0adf6080e401e088006a0801d530203ac8024080177b231624813e6771c0003208f601f000034814208086d70002e883f609debad00000c801803714c006008003ad0044dc801e08011590018c0802008008051de700801c08016af004fc88042448c2c02d808008f90099c480122d09b0000c08004a90e3d08806c07af8000300453e00028665430001a1db114003a08005170069a8803e0f21ec0042088123300002880d6080166d14a42c800e08008dd1bd5e08004080092f0199988002047974003a08000c13a8a2080620802ba901aa04800403756c003295bd30003c3622b8044285e1a4006e080a931000158800622a95c001c3a8ce4001e085e48001a0546a4000a5102d00030d8bbb0004216c4640096,
  0x8b0fa7000018801e0802c77000e34800608007515d066080180f11700012153b340060080044901ab5c8048080034704d90482466eddb0017ccadd38000608020c3001a74801608000251000071098941000e4d29040010082c80700029480442b87e400220800a1f318018801a030d9400dc084bffd0000fc802c08001610d2acc822221d1900322045f9c000e08002810259108006080013301ca0c80047b12b4000e2bf9a000040800b6f03ca68802a01d73c0078080760f00059480540ef784007a08017c900944880720807a230011ec83d20800883261050803a080026b011e2c801265ef38001a08233a100013480580803e5702517c80140806f9d0067b48010c8037c006050d8ac00120807885001308808a4e267c00305062a401d62134b80028080202d03d008802008001cd00ed588004080010f00eeb08032080363506f79c805a083264b0002c8815a0800337161dcc8098,
  0x8000b52e9ed8804a080a349008b3c8046080933d0001f88050080e639000308809008004fd570b688064080090503021082e41536e800b40803cdd0061008118444c9001be085433d00013c8154210d5c00060800581a74360803c08000a70174a880180807ce50001c8800e0c3ea0d00000480a28b8f580168080010108001b10d1b2900d608001cf015f6c800e08024c5016c0080060806221000e0c804c080374f004efc804e0a9d40001a29989c00960800b570077e0800a4021d4002c51af1c007008003350850d4800e4836e8001008006c504b438800e08008dd003a4c803a05f688005c0806727000350823a26af440280080183700a6bc80380855340012b09e4800227fdf7c005a0a1eb0001a3609940018a0fb5c00760800abd2e2fc080a80689d000e6d2281c0336082d7310002f88036080c509001c64802441b52c00640800049053c64801e08000c502a30080cc,
  0x81cdc500136c808808014b103a8cc80660801dd7002e08803e081053d001b4c804e52c280000604271c0034da799c0032080daf50007a880480804e670003688048088633b000088809c08005cba5131080dc080038f053958808c43eb80003a2c958c002c0801ad7000c74801c08002513c17ac806cab96e4002c1273dc00d2bc3638000a0802c39095c4c8074099e54009c080812f012794800a08107d100342080ec1594880216050284024a3af9080014a533e0007c0809ded005ce88042080010f0e426480de08581410001088056080006104c8048004081c139000114816e9fd7e8004a08010911cedfc80c6080024101bc8880220835ec000609409800cc3416d0001801d0a00020080341b06e5a080a8080138707f090800a08007db00318c80480800989001d4c801e085310d0000f0804808000d3785520800612e304001e08000e506ac3880500801b6b026b188070,
  0x2aef0000a0800cc700510c803e080051b008f20801808034af029a10801c058ba80114080028700f15080660803be1001914800e5ea7c8003a8c8bb401140d4eec000c04d2ec008c07957c0012080032900af888016080cf3700012c803208091db0003e8803a34bec40018081106b004044805001de64004c0801381151adc85f608000a303b5a0824c06a52800280800e8f0010f880380225c800720806ae7001abc80287169dc000c08008230d128c801e08000e508001df076bc10008087e3e30000b0802e08027ef007c5c800c01a3c400c210563800d80b61e8003c563830000402a0480018080187f141ac88024106bf000b48da0f8004e470544003051fd74009e080ab9d001d90800402cd18005008005930086a88016080075500255c802401df4c0174080102500caec809c69174c03cc0800eb700bf0480081c0fdc018c,
  0x8055390005b882ac0800af306cf0080e60825a40090b732b4005813e624004a080e9170003d08078080b5990003a08006c6de8c00340b7c540156080281f01224080380800175012d90800408001c10596588018bd3c480038061e98000613afec00720823e570001888198080e609002308828c047df000384000002a10a40c046037e9c001e06b2380062b68c3c013c080b69f0009b482720897fd30000288018609248001e53371400060804d650091a080662af674001608016b5026dd8801e08093dd000abc801808026dd099e7c800c0800107876c0c812c080302900a17c81080875983000024801808115f9000e1c801817c0f4009608009ad00c33080328284dc047a08800dd00005880240801f91008ef080040801393000be880720ccabc005603a79800fa080062f00309c80d408004c7b4a56481569b2f10002804dca0001e08000e901f14c801a,
  0x8007ed896ac080c00645c0002408086c5002bc88038611c08004e044e0c002a339608005408056ff0015b08006085e0c7000044806a08000b309f330802a04d844015e12b20000162f4294015e0800f0710d96882523270c402f408111bf0000ec80460802507009c008038081f547000550805e080004f3addcc801e0ea9a8001a3bfbb4001e08003a9124b9880040a93e0001202d89400f20800503003758813208023ef0204f48082080004708006ad06e73100443abed800ac08017630159f0800c081d2190016988024066ab0001808007610dd340803c368d1800661f94ac0044b76ee400280800c400a202b86000060d5a5c026a0daa000348080dd9b0007b0800608000c51dc48480500754c400100846b850000b480087e6d6c00481e4ed4001e0576e8004608001a502538c800209fa48001e08009890021ec8052,
  0x23792c000a06045000026431bc007808003d71f559c820a05c2b80094492cc0001205d69c041c1071d400be0801edd0010f880120800b030e76e4804a0825ef1000250806c0806b87000268803a0809b5900dc14801e080059302131880081f9fe8002a0e6f8c005a08025f7003070802a12155c008e0800517004320800e3697f40070080094d00a71c802a08034570230d0801416f948002e1f7eec01040f83740064d747d4000c0810643005604804e0856b250002e880360a517400200669440030043204001e062000001208052970069dc806402961c00120801d6900189080060ce75401700803979000c64875a40b810001a088ca59000064801620f1f0000c08001f30376388024292a70001214e224000e0800dfd02e750800a036cfc0002080b309001628801e0813d2d0018d480420800295d8245880dc,
  0x804c990040d8801e0802d4d012e6c807264f9280112289884004a0227b0002a836c84001c26b8540038b116f4002e04a68800feb7876400d20801f671772688552080229f0fa0dc803c080794b00a154800c0a942400d2055220001e08002ab1c60cc801008036610005ac802407b1d4001e080016f00d680801e0e11d4000e08000ad109238800a4a0a84001ead05c800480800035047fb88018097e81d00001880060800d8b6724ec80360800c5b01b66080380800be953d13080540354e800042503800054080023325fed880240811c030034b0802c1cb328004c0802a8b00be2080182d4230023c0802d49001ca881bc0802665009580805a080586f003754837c01ab440054412d4c0008073c3c002808000b308002d70e922d000c0801a6b000fcc80567cbc58000c0228700016080a1ad0003cc803c080160f00d4f4801208068090097388152,
  0x961c8c002a08000c108000e302122900680b91f8002239d464001408bf5400164e0c00004e0804adb01131c805608011ab035558813008011690b01d8811c08001610eb360838a080d46300014c8072080637d000908802e528e1c001e0808189000270800601edbc001202bce0001208095b9001fa4801401e9c4010e080006502fa58800c08013491553e0801208068ed003a0c800a65b0f8000e0807d4500079c80100800f5b1679ac806c06c92400aa083c3b90000408052086246d0000b4803c080025701b954823008001a308003d1026ffd003408091d9000bdc809250ce2800160801511000e4c844c08fff470000148036b3fe180082026f64003608fa77700004880060cffb4004202afa8002a638c6403180802e970073d480125773200014368228000608285a7000874800c0802b1300094c802a24c1c000580802a6d00f690808a080ba650004bc802a058bd80050,
  0x800a9903e954800a08065fb0045d8802c0804e53015bf0802e080dfb500137480620807e670047308016080db670006cc8012240840000605c754007e08004630253c8800c0833f83000060800c09e898004208239e9000dd480020800fa1002d80800a0e664c006608000350e8ce0801208002930ae78c803008001250800139096a8d003208024fb0152488040048318001a08056830003348180394354009c137dc4004e080259d022af08004b9e4580044370be0000c08041770006088082062784004e08069a3000708800208526f30000ac804c080404301776c803e3153d0004008001a5080033d010e3101b8080009d0e97e0800a34d1fc000608004cf014dc0808408000470510d88026089006d00008c80b4a3a1c400fc080028d006f4c80c404173c011008002950f391c814207e12000326808dc0016080c5db0017108042081731b000b04800c08003f1080065b008f65001208747910000f0802c0362d8023e,
  0x596ec0024074fec001e08030670468f8802a044bc4008e080bfb90096a88048091be73000018801a081461500017c803601db58004208000f108001cd0197e50022036a500008080013d00fac0801e11bfdc0048c41cfc006c05647c00100808551006a1480020800371012cc880fa0802bf90005dc80120a34a000c8081165900053083c644944c01780800e750a4ed482ba02b3a00004117a68003288d80c0042080577d019f70800a08004b1d2ca2c80180823e090008c4816e08003c708ff1080780800293551ca0800e0894da50000d48016082155d000be8805003687800180271b80016080051500380480140800d790073b4801c0802fdb007a7c802009a192f000014800c0800c833668cc804608018fd001c3880740a309000c4080017544afd8803008006850025988006080bd670006fc801a54b4e800c60800607017404844e082d941000ae08056080017b013a7484c2080d5910004d0802a,
  0x28658005808000d3241de8807e08d4a55000054803e04d210001c07d688002408002dd005d30809c6a01580054089148f0000908078100003b125be080080816f61000df080880803a5b015fc0803e0dd39c004e080127d28dcd8809c080748d0003d0860405b4b801e808005b31c796880060c32ec000a0268f8001801ddd8000205f8f40058080e1310048fc802a08008bd067bc0802c1b6988007e44596400d00800d8703bd548006cd7340005ad711740018080add10033e4801e08247a90002a0801a2f12bc00100e6094000e08005d1ce00b080180c1000008215b96400960968fbf00003080020801ebb0568ac80225dc5b8003e1701c401a802ba9405466d7eb0006e4107ac008808001510738fc8012080003b080006b6d8961006e0d510c001604ec780078126ee8008003d7780024080036d0131608012,
  0x376e00025a0814687000b6c80fc2452240204080df2b0009c481b010b4e40006230c60000a08034970011ac80180800611387234801e080ad45003c60801aa885b4004c56f3dc002605b7a80048081156f000308802e0af62c018e53fbc0007e080269b03e5fc801c17b49400060800119092d008048530bb000120274bc018cbe5f6c02401cbccc044c01cb74000408edf3b0000548030080007108006a1029f350042bde91000020c25c400300800b5d7e73ac800408004a90f67bc803e235ce8003c06db7000d809e3e0003408270bb000108802a0eae9400140c7bf4005a63a388001008002c585dec88002029104007e080e09f00018881d808004d5057a08811c08197bf000380825608001f71ca8d4822490b83400de08001b7010b708024080dc99002d8880480801d71001568800a08172c00324c65800054,
  0x8003130b71108036065a9400040806e9f0090e48074081c549000ebc80a8081ff2b0000948016080023b07a1a8801a0800191282314802208000f1109800807e0802c5706fedc80b6080045500936880468bbd7400422024b800721952f400440801a35001cfc801c084086100005480540ae8ac0488080028701b46c804840eb6c0012be0a98004c08161a5000de08054080cdd30002b8808408007ed096ab080c6082a8c90002c483867d74d80024080276b028690804e080298f000904803c023f7400480809a75006734808e080526d0082b0800608047cb01e68480143f7c84001e2c6620001608009550bc28c801e5fcd78004a0809bf90001c4818408000f1080028d047e75019205149800080806d0d00afb8800604fabc0006080116302b45080240fb9c800040800685044280802407e5b80012080051b85af1c802a0807c810189c0800e08190f30000c480060808425000668808a0647fc0142,
  0x8003b326a8e8803c08992bf0000308042080368b0006e48116080004f08000d304610100f085fea0006008003b9011320800456e008006008006491b0d68806e08130c10000d48024716044045a3fa2c003060805da9006114803208011a706cd1080060a07b4001608005810700f8800c10000431d31008002080352d000fec80360bc65000040803e6502c2c8801a080ddcf00029c805408354fb00073c801e080e2ff0027d080340f496800725271240186034bd80054081bab10006f0815e12ade4001202e1300012182e1c002808024f50017c4801a0800cfb0f95c8805801f78800620800acf190d5c803401e8940050083cec024c4ddb2c0328183324006e08036af0376a88010080043f073c38804e08055510047dc803e024b50008246eabc005408000ef01065c80060800b3f00dc08804243b804017006388c01bc644b4c00ac5eaf1c001a,
  0x80355101738c800608003c7b61080802408039af003608809a27957c00066ca4e800081bb258000a08030a900e0f480aa0809bb700148080280726300026c993d4007c327984010808004c72dcb7c836208fbb800040800dab01cfb0825a082d9f70000dc801c15d35c0050080052900d1e48048080163d00170c806608119990000f8800608db11500003480220804e950015d8808c3d8ac00102098e54004e08fda000701c76400080080263b007cc08042ac9e5c001208be4590000588016080738d00039c80060802ed3003a2080080769700034080085f13846880720cac8c00c608000655b264883bc08005f3007f0080f40801fe7149148826c0b30c00256175b9c000ec9e1e8001008060850084a8804a0a9f7c003a3d44f0000c08031c70165d88054068bb0000e0807fcd000c2c8066718c18002401b9e000180806b410066b08004,
  0x2136f0001e080008308000f10c60b500e005a91c000608006f100ab988004080004f08000b30458a1001e0804bdf036234811c22f48c007e220d50000a086d9630000248048471e040054a095cc009099d5b400562079b8002408013450018108058024de0009c080033d9c58f8831e06972c0416080178d14ab808048080035948247080220808be10087e4801432afa4001803e0fc000603d9880040021af8002a08004a9132c84801e080094905b4288002c843dc001008398150000848092080289f01ffd0801801ce4000e8080298f0013b0809e081aaf70001ac8040080098f642a1480200546d4001e066608003093885800be039b7c021008029e30132cc815e5ac800001c06faf800920800c89041cd4805804c8cc00300800191a8db6c82fc086b840114080059f009614800a03f66000444ec1880088080078b005178809e,
  0x80002f08003970695110074080029500abb880180c512800420800dbd009c2c804e0812f2b003f38806008c4beb000098809a0800e27002694801e079728000228dffc00040800125080018d0357e5004a08434ff000068809608abd99000044800c0800d8b00530c801608005030169c8804e0802a6b06cad480783b0e5c00720802a5504c7b8853c0ed95000f608079c900125c808202d3c00104080198100ea8880460807a57000fb4800c11d57c007e0800241040818805010aa28006611806400280bb8b400309ead4400540801b7300852c802a1a61000024063df800aa08642cd0001f4800c080122b0b632c801e0800eed003a9080ac09dab800c208038c900115c809c0867c8d0000ec804e08006bb0261e080c0080065b007be08510756d4002080817d89000e10800c080139d004878800c0801de109bb808012421df400501dd86c003c080b885002dc4800c08a73ef00007c8022080ebfd000648809c,
  0x8024a100a2cc802408000a702504480c208284db0002e0804e080b82d00a9f4804c0c8454019a0260a8007013a1780050170ae8003c0807f790048808028030cf001620803ff100603c81340472dc001608011ef0ce9b88056057f1c005208033fd014178802408000b5080010f35454100ae4657a40098021ab4001e0800ab5002de88058080927d002ec880021742a400880511bc02f0084ab330000748154080020b14955c801407cd5c002a05aad00004081b3ad0002b8800608001df018c24805409b2d400b609132f1000028811205567402060817b5d0004a8800606238c00dc0202a400360807b9b004ab88030080006103a9f880260ca50400240803f9100181c805a9d228000060ca5bc001c080058115942c80242acc84005a080c15b000240805406bb680042080003b0a2e4c84a4082d629000684804e080e351001b30800e0800f3100185c8082,
  0x140dfc000c071a24002608002870075f8801e3e2fc400460801bd909f60080200988c0001eb47bec00960808ad1002a38800608001a500c9c4800c080193307010c80c0107d8c008401ffb400880800fad10c5fc80a4081938b0002d4804e0800f4f01c2e8801c080008b09948080a80899e23000030803c9184c80104090e8ef0000108078247640007203530c01ae7d7480007a0800907059c5c80461fbc0000740811cff000fc8801e08012b5007ef4800406693c0012080621d002130805a0802a130d941c81408293c402a6080153d029950824c0600e800703412c8000e8c947c000403df14003c2281bc0006047f70001e08026b304005c801833a13400360800f5b370788800c131d60005a0800b5d037c74801e0805fa10006f080b008009eb011990801c161898006e080018508003b901d195007e02804000060805d7900634c8004,
  0x8022db0006a8820c080017f7d1a00800614d98c0070080013300c15c805a08003d715f360804808002ab13e0f080d41b3fb8000a36fb7c002c08006c500dcac806a08030e502dbe8803008006fb007b188030080153700610881da0ad70c017c080045538881482020806415000dc8802c140720002a0813b250001fc804608003c7c249c080f60d686c005a0819d8f0001e0802c0aac86b000008804208005d10305d4807208356f90001a0806a08032e9000a14800e29777000540af3507000008811a0824b1b00006480d008018b300213c8014080862100bdac810012282c000e0801b23006d90800c080151f301da8801e11a09400be08009f707bde0800e0370cc00c4080015b5f57948176ac1ad0003a50451c01322f053800eaaf671c02b45d951400b808052ab01428c801401b7e400e80815fd30001a481380802e37000a44808c904054000a2cfc8800c028ab080006,
  0x8e0db5000030800c080753b0011b8801e08005bf20d1bc801a0801445001fb8807608000e50265a48024080815300078c805607ef680004080038b00a4a0806c3a9c0800561795840060b7eaf4002e080035500d980802a2cc9c4001a02b948002207c2e4003808035e7015fc480700800b8d0014dc80080801b4f005af480400a2e94014084adec024008001f708006230139f5001608007370334c8801408004813d9280801c1725a800d808020b9001f388008080abc10038d880820a7934002408146e900075c805408003c70041c4809e2a32f8003a0804bcb01833c802a0c32d00032080013701474480120848889000268804c080410902b17081b808001910095008166080bdeb002a9c806008098f900471c802c05199400e417302c027608002e32429088048080ed65001288804826ea18002e106bfc008408061f100066c801e08005273cdd88804e08073030008ac80bc081a50100019480be,
  0x800905009f1880420802dd300f7ec801a0f6c7000340802405003708803e0b626c006a08000a70c3ca8802c100002f6b5040814e0808db500d974805c0800cb500328c8048083c74008a080586d0059d88054907fa00046ab48b4005608005650c53c8802a0f782c024c080025f0129bc84d80b73cc00de19e750003c080100f0031988012091bcc000e77f288000a4d5bb4003208000bf09c8208082080b1d3002eec80680800a490023248022081eff1000648816a10e784000a08019db0034e0800621e4cc004a08008db067040800a082f59700006c804a08072d7005a08801e245e4c00280801bbf1ffa34804a081bd3f000b488006080b729000464800c080008961ab8480400802afb0060848054080c767002754805c192b84000c35beec00483bcfec00220800409100a88800c081fe3b0000f080786c2a00011c044eb8048601dce402e208035a101a7e88034,
  0xb087400c8027fc40058027c0c001a080b141003f88801c08040a3001a70803851c9400204080085900546880100801a69000ac8805008dfb8008208010c903366c8134023234029a08068d701da2880100800167186438801208014bd00986480240c7e9c00380800329005bf4803c03b54c000c0800ed10017bc800a08404690000d880840a4430002c32c5b8007c08018e5000ba0800c080051100f4c88026080082302250480e208035b700055880061198bc006e080263505c9b080e214823c003e08272fb0000d0800a03ee740042064308000c08002ab08002e3005be1007a0f9a04008208008bd1c9338800273e884051a080052900357082840804253010ee8805401e20000220817d970007a480061b3090003e082fbd3000244805a6e1b80001822dab000e40aec080058080078b0217c8800c03e640006008008f51a0d008002083433d000064803a,
  0x17e0a4019808008dd0683048066079a880006022ca4000208000e344f6a880ca080385300048c80149c4094005414318c0078080340f00db5c805a04a3c0001e021ed4004627bb380084091050006e0ff80c012647c99801cc08001a500bb50826a1eb5d4002632a550001c30e748003e0801cf9009f4c8210080037300be4c814208008290232f8801209a83c000c939dec005c02320c004e06ccc80004050ee00008080142f005cb0804e1a19a4005803ce04000e0801ca5074de880100801e0b081b88803e08041f3025bac801c0800295013b848014032d44004023b04400aa080032b3b2cb8824c08009d9043940809a08018d90e28fc815e080123100733081de95bfd400140800dc904b214804c30db9c00560800aa9001ca8803a2152bc002a081a8090007208018051ff0000e100019106c3ac801c,
  0x3018c002a080179b00b73080320800679013b7480602cb294001e0801bf700ca3080400896a7f00009080083578800058432c90000c08000b30d88b880c0080079d37c668804a02cdac006620d6b800220803037005f94802412951c003c08000131c17cc805a0811197002b20840a0805ca7000f3480c6081a25d001e80806032ef4000b40809ca30016d880049c64b000664a1c0c00361d1c18002a08008bd047ff4802608015bb05171880d80210080096123a94000a24106800680352d80010034998004e08003470696e48012b60aa800b408002b31d5fb0800c08000a303c018802602d8d400760808d9b000a20800e08007db2050ac808e024e88009c0837d0b0000f0801202cd8400ea08017ff010f988044085f0b300005081ea08006c503cb7c828a3be8b80144080332f0005c0806a0525e400900801c3d0b7ccc80260591800016,
  0x80130d003a2480b408036af02a494805808013af0ab6cc80d208021e50248b88044080041b01f4008046812ff4003c080470500e04c800e032a20001e081fbaf00065c80180801e4d000bec802278b490007a086d22b00007c80245f788c00460a7e6800cc080f6890005d08044080469d003268804e78b55400180dede40042080269f000898800a2a70ec006208002839b6620802a0800d033f486480640803e09000834814c080660100146c827c080179502389c80ba080046939a60080b20df6a4007e080010d080018d0209a100180869a670001b0802002e2d0001208098c30004fc801c080524300074480668f5a58004e868b0c047c080ad450002a4800c96283c0004087fd9500002480ba082f9ad0001e080180801253003030806e01ab640040081c5790002c480740e98dc000408060f500c74480180ace9c00260809589001bf880480803865003de880e4495e300156081b181000b8c8190,
  0x80667d000e1c8002084c57f0000b080dc07b8e8008a0802a55001ac480660800cb90246188030080011537b7088092228a8400ca080006d0a4c40802c08002950190588004080036d08003c70071a1004a0800ad9005764804c08001cf080094f008a550336022308020a0801f9703fb6481643bf15c00220ef2c80014080015b024800801e2b7f9c00160732d8005a2edb5c011c01ac24007e080f8c9003ad0813e08010f1049e5c80120659f0002808030a9001a408050395c60002a4ceb6c003c0801f0d00104c801008006f10059f4800c08000290ae6b4808008013370092fc8028154dc400020800e2f060a1880044db14000420210fc00620e1a180024080021d13471080761beb74006015414c00d80800fad1aff64866c080063dca1d248072080109300cd68800c1fad0000620800ddb0114dc801208f6343000028805205145c003e0c68c8004c0813cbb0001e0800e,
  0x8adde900007480060806f3d000580804008002e30e8b00801a08943401da02277802d60800a2100fecc826845d0bc001208c8fc500004880b6082cb4f0006f4803a056a7800480207d8000c111d50002408002bd02a3d880c80285b800900a7b5c9000008817e08037c90019d4802402eaf4008c1f4bcc0034335c4c002a08017f302592080060800c9d1aa5f480206166ac0012080821f00023080e408976a900005880b803a0c8006e12052c008a0f85e8008a08005150040dc80a00829da30002c483e0080161900454c817a083be0d000040800a53d30c00062e72e0003605df3c001e081990d000108804a0800a850190cc8006080007f080008b043f79007208006b9023b94804c0964e3100000c80180a0315f00000c800657e520000c0801eef0262c880ae386acc0038096c4f50000148070149a0c00240800bcb1c1f34801e463c3800601d0ce80012,
  0x802c23074298802c0a8290001e105274007689d82803300803d1f0031088072cb955c0032080080555ffc0803066e860001e080abb90002bc802208003730800655004e6100080b2870001eb8b85400165aabd800a40808cdd00d4e080060891cf700012480282915dc005a1613100038080074502de608028080014b08001bb01761101e2c38cec00a816b37c003c080028d7ef9dc80a808004430057c480ca0800293061620806208006df01447c800aa62258002c1ad8b000a8080116315842081c0080058f06882080662103540050080153731cb1c80121531d0005a084c61f00004480f0029e6c027c95407c000a0800a3909951080060861ac500003c80080800167ce783c8004080dd570004a48006c02b8000ae047ba4001a080094d097bb0800c080454101eb68808271e22401bc0801c2b02dbac803047afe4001a080266f0516c8800a0802bbd003b048014,
  0x800be91d732480027a1670002a8fedfc00120801c2d0039e8807e08024a10259b4805208003132abef88012025494001a0dccc000100819b2f0001e0800208e5b1d00002c80466eb4100006461514004a0228500024080052f00e6388010a43a18001408044450317208144080856f0069b880e808002ef03937881ce080346300525c80924014c8002a0804133000d0c80520800a7b0bf850803020eb300014b2130800346904e004220802dd3039b0c801603735000260dfd5400ac080038f0bf274805042a79c0010be752c0014080229102f20480100800d87001d94804412dd6c000c092b04003c04eb6c002e0b01300020085b80500007080480806085000b8080780802ed3026c30840c3e9bf801c22137d40020027e440024080357b000e44800418966c0080cc13fc000405e794005aa31a180060,
  0x806d27000c00802607f1d400660800a3d0442b8800a08020ed0d1874811008005c9007c0c800a90dc20007839e43000ae4eeb14004a08123dd0002c080281d31f0001e08023f9000a748030082011d00012c8008080020901661c80240802acd0338cc8012031e58001c08002396e352080a8426db0008c08000df73c11880060cfd04009419cf8c010418504403cc0800ab5035474808a0800b8900b11081b003d8d001da0800d4f05cb64802808169fd00168c800208024b50032788064080018502b7a0803e16b824004608004e112223880441a18f0001c029418000e0800a7f453eb4803408001f30097ec801808000e9080013316adfd00021e38e0001c22cc38007408375ef00020080109cfea00036080b6e300500480b4080045d00d59c80c610ae8000780800db700315082ea072c14050e08001d31661a080fc0815d2b0033788012082cbdb000b1c805608171850005988052,
  0xc921f0009e08085cd0054c4801c085d3d70000548072080015b1980a8803c080010f04c1a0800c0801733001c68801a0f64dc004e0802cdb0007288016081f2af000654807a0db878006c080058f051f40806c0800f7f4623b880044258200014084e46100021880b408000610383f080ac080045500ab78806008038cf003f48806203ab8c000c2de9fc00580800de7058f8c808405094c04f485862c00729b3a8800520ab72b500000c800608001b7078d988048025bd80012326b44003c0803b5900245480300306fc00d813b1d4012608000ad03c4e080508beb0000960b85d810000048006164168001c080069d016bf0800c08033eb005748805608005cf95f7a4803a0804357001b18800c0809e510003c0802008004a901d8008012081244b002ecc80ea08003970057e8805e08017e1026b44805461acf40020b3788400fa0801a5101479080620491b4066408001190129fc8072,
  0xade22402700801a4d005c7c806e081695b000ce0809c01a60800b405e240000a08040eb000654800c08016392dbb14803802caac000a0807bf1000930803e0553ac00520853f69000330808aa3f3a40072426e88000e08004cd1fc75c80c0080708701131480ae67808000be5240c402ba07f9300030080102b001db08018100001d105a00809a21765c007a08030c70059d881f208008cb4912fc80540801d7b115cfc80160c3c6000240424c80026029f24010808001f30800241019f850070090c03f000054803808051df01f004800a081fc99000078808c14960000040810e770022c8801803e20800e60804e1d0004ac8004080042d0b81c4802a892860000604cbe4003c0800425003ad4800803658c00045290d40030080011501253482b4082fcc50009d482ec18e304007a0831f370000708052c3399c02120806ddb001648801001a298000c,
  0x1f28400020800a970149a8802a278e0c003608001fd0070d88016080208901d9ac80080805c290237c480068e3ed0003c0787e8001e0297640082082bab900010880800241e8001c3733e000b45fec68015c080052faa418083d4080015b08001c900cba9004c080007f08000d3029dc103b00801c810011e0800611e6dc0088080033b03af5c800e0800df30013e8801e0c2aafb0000048046ab34e000780802f05000b1080240494580030080063d027a68802a0f3a5c000208040910260308006229dd4000638e0580006080a70f00391c80046ce55c00120272a0000208000df07967c802e0801aab0012c0800208012af08977c802a0807d1d0002c8800a169e6c00740fcc4c0036061880008804e1b0000208062e900609482ce08005bf75fd5082463d6c440038082bbaf0004fc80162aebf800120802fdd0287f4803ebb50f800ded6c4bc0058,
  0x149a7c0040082a2a50004bc800e0805b25019f908028080138121f5a080500e9bc0001c080025901b4688030080d04b008aa88066d4be6c005405ac0c00181d091c0018082d55d0001448146526fa80034059a600050d109c000b8081cafb0001508006129d140018081b13300009c803201d090000608beac001c080008b061e6c804a020078001c08006d90023a0801808004fd010a108078084600002c0703d801aa02698401da0d2f200054080e1b5000128802e021a14002a0800bf53d1b9880c0085160b000138803cce6bb003c21c5c040094080015d08002410b2bcd0024053b5c007e08036b90006608032087e4df00014c802231aa78002a080044901f02c803003fb1c00021a68000036030eb4004e097cb800345f463000f80803b030004a082c247d534005c0d505c0016080185501e948804e,
  0x80040f12be08814a08004e100c5dc805a080158f1c4be0815ccab5e801740f15000044080060704e9f880a00f44e8012e083a69300010c80a20803fad001058824c344500002808004070332d0803c181d88004e2d470400504002a40022083aed3000378804e08091f1005c4c803e0803be10017e08288c105b0002408003f504649880902015c8001e0800dd3023c14806a08100c10055f880180800e6b25b558804808029a1004728802c0c55000052080004f0800097034405009005310c0338537b8c001e08001070155508040061110006c0801e2f003c7880960804219001374806c0807aa500020480661a27280116080062304a06c80183a529c000a05590800b408010690f3ff0803ed3252c000a080017f5acc00801a082e00f000104801e08009f70019f080220aef54007808003350b558480240800bb7002c4c802608010e7002528801808039830756c8842c080295d0706c083ba,
  0x80151103bf1c813208009f5018f90800c080051113b2588054080276b001290808c081a3cb000368803a0800c95001d6480c608004cd006c4882ba082cfc0066b65fa801ba0804973014a0c80f2080007f08001fd0b440100040802f45035028800c080004308001d307eae10002020c84002a3d8e78003a080015b15395480080802dc500071c80541d37d4007c080702700474c803e07d39800ae13af2c002208000250800257089299004a04a8ac00ee086c64f0000788084080017f02a0f0815c2d9c180314080013323f3b0807008036110013b0824e02b99400a203c070000608103c30007f48004080031301c3ec806615837000380801241001220800a08018eb00099c806c0806c650009cc802008000f103b36c801608004430198d8801e08021fb00522c802094e44c006c080eb010004ac806a080016f00d26080506efd40006075fe00008a2834fc00105c15dc001e08010b1017cd080360829c470001d4801e,
  0x6888d8004202d8040008992ef400780d7e6400600f2f8c00fa080049d07da30801e29a384013a19ca0000101dfca000502edbc00004083196d00055880120803419000a8c801e2c404800020662d4003c06952c000604507000ac08025b1005898802c05b660001803d93000a00801ac90046b0800c249258010e08001510800167012a5d00bc64faec02a40800e5d03a3d484888513cc00120a65b3b00000880100802029017628806008008cb7dd108802608018d707101480d2bf1f98001094d598003208003c702f4ac800408005bf0038c4800604302000e00805e27001a608030ce42800040080092f08a300804a08005db0800679003525005a0800de7002b288016083456d00021c800e1299100022089ee3d0000cc800e0acaf0001e080d18700688481f0803a0c00140304cc001e07fd90004c89b2d80012,
  0x8037f7005a5080840801f4b000748808271772c000608008290cd8a8802c83d14000300218e00058db5430002a5f490c002a08004450beb78805c01d4b0013e08b25a900001c824c2a4edc046e08011c3026fe080960bbb8b300000480040800f4321876c800608004093ddee0801208004a3004284801208052c7036c18804408000e901c6308022b71a04002408059d100195c802a283e30000837dd2000280800373004230800608000d398ef448042080002f080003d07440101100813523000260807008003a1054f0080360871be5000024800e021478001c080c7fd0003c08078080010d080015d0a23f101760dd34400600998a4001e1087b8005e0a42bc0006080161510ffe08054065ef8008a080061701038c809e0805d6d010ce885f808b46890000188066080e311001a0480020800dfd17efe8800c08017a50e6710806a0800d550582b4801e3977400032080037112bdbc803008043a9000584800a,
  0x808f4b00ffd8801a0800287012f5c80180c24bfb000004800408000611ac7fc80aa08009f700f5188174080033b05dd9081c0080059300e43081bc082eead0000d880c60809ce300092480cc080d93300015c8036083d1a7000468803263ee3c002808035d500042c804a080044300d400800608009d90f1c24800401de8c007e03abf002cc080202d02de18813c13a6a0005ac38e44002c04fef4001c0e0b2c0042080062f08007730030a9000e062d64006015e63c00180bf95400780874ac00240801349012de4820a080013701aa4083b8157ef000020800ddb1c2d7c8010085a47f0000b480300fe0dc001a08010a50014a88012081599700016c803a01fe0000020800469009cec811e1014c0003c01e108005a8582dc000e0816da1000448803c0804601005600802e0e2ac4001e08005cb00d8d8801e08001990112d480068cd960000e03ac1c0022080229d008f408008,
  0x8006d32ec698803c7be5b0002608003c73526cc802a08010af07627082aa08000ef08001390154a5410a08012b50069c88096080026502542c8078169cac0046033ae00084061908001a040a2c00101e860400180f72cc0020080188f042eb4800408008230025d4803808107a1000e9c800a089127700007880d208002f919fe2480c0081a7f1001df482461fc6f8011c08047cb00062080700800b510106808054042528002608092d70055548078605abc00f0080844700025c82ce621ba000020800869060c4c80a2260948002298517c006008011d1000cb4804a039a40007e08011a1011cb480100e68d400a408011e70a43d480cc080035901c67c800a32df3000502dfa7000820422c40036758a60008408003d700c678815e501f64002e7125000002080356f0018ac802808026dd0361bc8062085d265000028805e04071c003208002097f2a288028,
  0x7ed5c03fe080ef27000338806008002bd269008801296886c007c3695c4001a080512500452880640808bd90025b0805c01da38004636f09c008a08008e909baa8801e0329ac0032034a680060484b88001c080010d198720800608017ff00156c80180801c2b010e0c8098059da401623ca07000885260e0001e08000bf31350c806208004c11e1160802e08043e1000c84800e0a9c58001006cc48007e0801a2f02fc7c8014080385700061c800608101ff0002f8804e082cf5d0000d480640800071080017f14f5d5000e03e078001e2273b4007e37e0e0000a028674003c080161913335c806eadc5a800280bc6e8002c1000043293d5080f001c730038a080004f080006d02fd5d009c0830eab00055c803a6000f0000801d920002a0800cfb00178c80340801cf310d2bc804e,
]

theorem S0 : RSFrame.seg 52999928000000 52999928998582 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400504100114454144055000145154504115144145145045155445155155105555505145551545155154155144445555551155555555545555055514145055555545555555555145155555515555554155155455554555555554555155555555515555555554555555555555555555555545555555555555555555155555515555555555155554515555555555555555555555555545555155555555555555555555555555555555555555554555555545555515555555555555555555555555155555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999927991808 0x0 D0 7640 = true := by decide +kernel

theorem F : RSFrame.finOK 52999928000000 52999929000000 52999928998582 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400504100114454144055000145154504115144145145045155445155155105555505145551545155154155144445555551155555555545555055514145055555545555555555145155555515555554155155455554555555554555155555555515555555554555555555555555555555545555555555555555555155555515555555555155554515555555555555555555555555545555155555555555555555555555555555555555555554555555545555515555555555555555555555555155555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999928 * 1000000 ≤ n → n < 52999929 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999928000000 52999927991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999928 <= b) (hhi : b < 52999929) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999928 52999929 RSData.cov b hb hlo hhi
