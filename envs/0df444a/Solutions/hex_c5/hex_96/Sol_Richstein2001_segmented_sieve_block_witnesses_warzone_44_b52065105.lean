-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065105
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:05.389933+00:00
-- url     : https://prove2.me/submissions/c455a738-6320-4bca-aca3-0c82ab19a28a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065105. Every even n in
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
  0x1d4fc000808021af001b74800608003a9134fa8801867fbf8004601b69c006e026c60003408003370125e88048170358000c08012c1002430801401f7080208080074b0044b8815002cad8012e0802aeb0021a4802e0dab800020c0d3c0005808982a50000308002c23044001608004550912608014080370304b36880b402d4900210385e5002ce57decc005a080fc970022e0801a0c455c00580806dcd001b54804208025cd0040f8802a080001d1310dc804408004c700b23c801e064ae000428dbbe4010e0800265c892c0801008054eb000960805008029c3001b808054083a3c30000b880120742dc0028080de5b006804805003b23c002420e1740052a4c568006606182400242642340066080e28700124881b8081b7ed002008804843e0280010cb32f800560811e9300013c801008011ab02a0e4801808006650034d49632,
  0x268f8000615534c002c0802fdb029ffc8046184a2800d204209c00060225d8003e108b5c003402841c0054080041b0f782480840905c0500003c80267370d8001603b40c003cb3d24c0014427c3c000c0209bc00d2080283d0009d080520a48a4003637e4e0011008009fd0053c0800c1114d8002a080016703492480a00816c490007748068073f94009004a8dc02b80808981001744813c0800a97001c44802408012af2f2ac4806e062728004e0806d5d001ea480160801cb711a3f08078080a4c5002ee0800eb8da8c001c01fadc00a820ec5c010e2ef4a001680800043080006508b651002a0206dc003e08046f9023c00803a08071d10005c480504b7a2400340803565003e7c816208004492aeac0801a08b91c00760801b31001e608014076a08005a0817d0d00038c80c0080057701d404821a02f310031e,
  0x80017b03b75480440b64dc00460434d0000c04cc98006c08002ab9627c0808c080428900083885460a4224007eb2622000280dac1000120b14ec000607f4a000b6080667d000794805a054b0000840802ee7001648806608006110eede4802817052c006009e91c001e0800053139f20808408d54c300001880080801bd7003f9880040833c9b0006c0801808031d500153080200a57300070b7ddd001320800a9900488480020800469005848801e2c261c0046080030112ad408008453c5000047cc7b8009e08009050090c48022148cf8001e080145904b1ec80180aa369d00000c804a080377f002e28802808080e10015d8805c1a8c6006a20801e17002e24803a0802e8502d7f8806808008ef02bfa8800a08020890818c480261deb28001201b7240030259b04000cab6e54008a2f08880028234a9800504eace80010,
  0x2a7e0002c0800419007c28803608519a70000c480340960dfb00000c8032a01b70000608020ed00503c8016080116f002ef880440a40b000128753bc002208005cf017118800808019a306c2c880660bb69d7000004801e1e91d0001e080003b09a8a480487557a400540800d3f037d8c80a20804e350150b88012080ae2300be6c8006082075500033880121950d4000605708800100804f870010c8801408010fd001e708046080cc2b0002c4806208002f56185608012080d74d006bbc803c37d9bc00a808007610154c4825c08004810085bc8410085fcab00004c803012613c0016023a9000840807295010ed880560809e470007e480520800709029b38805602935c001ed8c67000220b298c00089c43fc0036080138701e85080300808bd50006b08016110ff4001a3c46f0001e21db94005408027370011fc80060806da5000be0816c0801b6b034ea88026119b9c001c,
  0x1834cc0094080003d0893048024080084100c39c8036042ac8006608007eb0039e480320800233080079d00845900040910200042d2fb040020080015d01d854804e080830b00d480800c5824e800300a2008001663c86400140815607000ae4804e08231530006b880581cdb68003c0802dd3000b1080320802d0702e3848010080013d0350dc801e0508b0006208c77e300007c810c0800175080036d05490d00da0802cdb00ede080107a5980016408b1a7900002883de3ceefc018604c6d0001e773ddc00180800527007edc8058036f3c00240800e210015e4804a6bc648000c0802f09037a20801c41e75800020801837003154806c741554001608000f128092080382f6c50002211006400260cf8e00052090284b0000248024080055db5fc5cc1980dbe7c003c080b50f00014482fa080563f0038b8830608006b915303c809c16092c01c20802b4f0678908018,
  0x800119020e80806c32c7a800ec08001cd080024b00835100f408002f502fa4881f2080295d00056480cc08007550356648086bf0de0000650ab84002e19bc48002008001b1a8d078804635751c00d4080242907daec8072025d20019c08037f300304880e60801aad0021ac802808008dd0050648014081e4550006f480180814e8b0004f4816c25cd0400fc090661500003c808601e718009ad127040306083fc2f0000a8813e0d7fdc004e5cf4c0002c0800b654f7008801601c1dc0044080130d0024bc8030081621700035c802208043c700b79080620800281080038f00725d00120a8ea80066168cdc00b20800029080002ba1b789001e08008270c2fc4806e14d5200064b542f80248aac2480064261fc001b201dbe400064ad7f0007c08001f71dbb78800c0800f670288c0800e37a86c00f0031244003608009550399c8830402ad500008030f400066,
  0x804db300c9688030080032932c9c8801608029a1001464808c0801ff3148534802a08018b900c460801208001e700b9148016080022d006690801a08026690b3284803c230af400281209cc00780899db100002480b0058154002e081dff3000078806c74f5b0004208001fd00dfbc805608001c10127a080fc08050350017c8803408021fb026b8080720b955c01460d69900040020910003896bc60002ece81640078d3f20c002c3c3ab400a61ba35002b40411f800760801445000e4c80180800a7bbb3b0c800e460fd000842c508800a008010af025e18802a080096b0026c48024080570500fa4480b00a673c0166080028db14f80818806ba7000282137e0000e0800ffd006f4c800c080067f0042a480300b6bc400b40323cc007008031ed000b7c805a080060775b9d0806c080006b08001510b47390002095fa0d00001480221379d0003008000a31913d08048,
  0x800035080003d08399500260801b59005e788094024540000c03bd18003c0d857000240830005000738805408006fd10cbc0800c513f780012081637500108c805008013f90b3d7c80240293bc002a0817803000f2880280801c4b006d38803245def400524d0f70041653d90400240800581110adc8012086b2b700014880701ecf480018080630d013a5880140c5ba000f61c26d400060800f4f000fc8830a022e240018080514701199480b031cb4c007e03c14800b808098290002e8807e0c68c400440f7754001c879204000208005f3354638800c0f5440005a080314b004eec802e080001f08001cf6d47f100669be1ac001a08001eb008fb08010115110006c0804c550011b8813805b398019808f269b00004880380802ab9001a38821c0393b0003c080181d006188821c0800b5da4ddc0802a0800dff0011bc80e87e387c002608000b3125a70803c,
  0x8021730352f0801e080b5ab001004800a0801b4f00ae60805c0801d39195aa880580806e8100043880c008000c71a023880e6080035b11d16c80d85ee434071e621240006c49fb7800420801cb70029dc801a08000df0a2350803c08000b3080050b0463490004054870005408000492f40d880020804bcb001a2c806c1ca974000a080161901825880320801ec10e011c802808010c130e484801e080c24d0005b8805c08033f1000f50803a08653f5000234804208017f3000e28801e08003a912caa4806025b87c0012297ee8006ebd4a44003408ef67100003c8062080013350ad9080060c683c004e0800f5300c8f8801e1755dc0028024abc0020082853d000284802e0801849015900806e15fbbc00b80ecc94006e2e9858045607eba401c60554a0023c0d8658002a0239d4002e0800a6f0055f8801808011c341d1f880120801fa5140d84806213676000b4b9c90800e2,
  0x8015171c7c9480b62b68b800c40c0090000c073a28004e1ca8ec0042019bd80036080179f018d5c802a0b29f80012aeea9c003808024790044548078080ecbf00179c806008017d51286e48004080b3ed0002f4806208002e3004ef880703ad448000e0831f3700032c80660800481051a408018080118300f1f0809a1fb81c001e082b47500006080660801edd0014dc80120801147013530801e08068870025d4802485797c00540be0ec00a208028df0af8c086c0080220f03a2c0800e08001d30171ac800c0801a690e6224802418dcc4001c08003fd320094809001b44401e008132a10000cc800cc04524001e1aa7c800080800751077ff880421222fc00064a460800120676e4001213e7f000220802987006c24806e081f0930005b0803008006bb02dd9080520800dd302c10c8018048fcc000c0801df9027eac803208153b90003208036080478901076c8042,
  0x1e35e4001808533150000748016080003b1723f880621516dc0052488f70002c08050e3000968804c04a0400060972c00000e0815bab0003dc80220991e0000eb9d7fc003408304130000cc804208020270117d8804808006850042a8806c0803e0500b13080904059f0001e422e740008029e9400300c1a840066080a099002398802a248b04003a083738d0001b08104525518014a081861f00021485a6080008b08ed98808e080009d352e9c80e033b03c001c0803095000d14801208000e908002b300fa51002012757000460809ded000444802a08001330669f080c615305400600840e77000054803609d998000608022e100aa1c800e08001b10c5f50806c0725d800180800773007748800a072bf4000607eb58000808005950094a880340c4590006c0318d8001408046e500887080520800d8525793480440c9df400040a8c01300000c806c,
  0x3011900562080059f002cc480121bc738002a04d97c0026111338002408004cd0062e081503c8840000a3f215400120801c3d089b0880360800e870156248008097d29f000014801882ec94000408004ff86e68c807a1ad2e0008e080148d00c804802408022b7005d54803c080169300411c801e2ec33800480816cf3000618808c245360004028b2a00074080d4ab005de8805e0800065080016f23ee5500680800b9b001e94800608000df8431a08006080098906d40c800a080066517ca008044080159b0acf8880d6080044508cff481680801eef002ab4883608024d70448d08012092b7a7000034800c04a1c4000a0800061080083302a2410030080039736c2a08008080011900df70806602131c0034080013d01277480146881a400103a89b4003005120400020802e930910f0803433dba8002a01c2fc00801ddc7c0016082428001411962000280800e6b0045f0800e,
  0x2be7c00280801df502b74c8026c9a1680006080ea3500438480462c5170002404a14800920806efb0006a48046053d18003c08019ab010e00803e080ebab0046948028af542c0008067624000a2652f0000c027048001e1d678400060801b5909ab30807e3c135c023a08003f10a5cc0846850acf00038033200006408000c75dcd08807208002ef012504815c0827d610000b480bc6ebffc001808017a5001a5c8006086a4ef000088809005fa3800060801b7f00208c803c0c350b30000048016080018d528e8880a40b09900022031d34001a080048173d518801c031b60003e0800f17068b548018080032b0699dc80160805381002328803e0812e39000314801208001af587258800c08099bf000710810208099cd001a2c802a08010af004238801002a678002c080491f008a40800c0800bb704e218803a0800d8b0ed8ac80b609135800f404b3600158,
  0x800119376cec803008013ff36ed5480b60541e8000a080037108007db0041c5005608018d107527880180878a80016099ee8100000c8006080049d0ce3108026055c34000c5d76cc007c36e064001a09ede000a859a89000ac080177702f328804e0800233172c5c8068075dcc004208007eb2cdde88118267c48004a38375c000c02c7740024080a0b70026848016080067fc3e868801a0800c61009f64800a1f3e90002a04e78c00da40c7f800368db0ec00f008242ab000374800a0679c802540800d8b0094a08330100d0001f808001af02bd50802e080052702fdcc805a0800049080006505ee010014080014b08007bb0134c9008808015b50064c8801e08001910dc8fc80680f6d3c003c08001c901d0d48040080003508001bb0882e5002408031670048cc801409166c00be08022a305398880d8080025f1696f8802a080015d0307748030080467b0005648014080b10500017c80120856cf50001488042,
  0x223c8000c0a3710003c081c2e50000a88038080008b0cc9988018080058100dd08810208057a900038c8070080276b01a0dc804a0801c09000ac080360804e530047d48042086d500022427bb40026a34e4004780ca470029008000a30ec3b0808208172070001a4809653f7000012080016101062c801a0800a850180288004080048b1ce36080200800823007b20806604a15c00060800e3b0a6e988024080e1bb0007c080580816475000bd080a8d80cc001222ef964001208008ad3a6528804c08003050c4140801808003d7039690803608006f104fcbc802626c25800700800a131571e8803cb6700002b20808f3f0017c480320f8ac804ce262c3c001e094bc81000020804608005030db75c801a081b0dd00022080040801e890595f8803e0431e4002e218f40011a081352300018c8002d735b800103900a8002c4f7a70004008002510c261080320800b2d00884c8004,
  0x432744002408003b3007404807201d9880014081e20900068080b81d469000e608049e1000e14804061a5a4002002f5ac006a08328670004b080c008010214f005081a0563c300090080003d04ccf0800a34823400303c6e64002008004b1be7074803c17d94c00760800d8b001428817a059124005c080006d0a3d5480547f352c01aa080007f0327d080d013113000145088e800220d03ec00121649a000180bdff0021608f6b8700005480b608014bd00b6a880280824d31000078806e9c4d840030080d55f00014c805e08001331078508002080772d0006ac804608000e5205740801e080558500dfa4801e0802b6d000a688062440aec00c408008c300816c8168080358d00900c800c2fdd5c03905a2604000608000df08002f90232c900500802c59002978801e080223900092c801e0a9db0002408001990d169880588d967800621d58940016,
  0x6dca400680800cf10019c480220801e01006c6080660800059794244804402f0840024100002f3976f4826208018c102ca00810808003b3023130805618d84400040800511026d9c809c276f9c004a18b9300054098b2800241c7d8000fa07b594028408010fd0805048052062ee000300817185000180804e08001c1279624804a073fd0002208008ef008e748018080219500dfec8062d89b680018047cd8008abab614008e0474a8010a0804c33008674808a080405d01e29080468078f400a45abef40280080a603000684806c3e628c00480515dc00620b0770005a0801d3f00ee3480b20801cb7011fb882c00803ad500a4a880e40d1dd0002a0811a4f0006748010080088300f2dc80328a31d8002208003a102b31480020c7bd00028080036d5e8b408018081cba70003308036080da5f00048c809608053ef0014b880ce08005bf2048e480c4,
  0x5241c00367afe8000aa08131ed000de4801202a8c8000c038ff000580918c000a417807801080806fcb0003b8800c08029ed0045b0801e0747340018081cb8b00195480640b7b340030617334000c080009508001b7086ff5006c08184fd0001ec80080538f4000408218b1000b1c803c090d8c000e08016550010a0801e04e10c002a080014b080028d0301110004080d7cb0021d8801808029a10045a8807a0c290c00120804459003940801008027730008a080d208002e308003590067a500240829a7100021c815208007c90ecb70823446b8a8016e0809de7000ac4802e0a11f000920801307201bec808e01b2d0002408009d901a118802c80cd10015c0f88b8017402b79001b008bf7000781e7d20001c099ac8000608058a900455480060800d69017d30809c0800de50c76c88030640f38001a9a58fc002e08001334793e88018bce0c80042,
  0x800d8b1b5d9c800c0805c0f001eb48026b054f8004c0804bdd0051c0801a25a1d4001e8830100054080024b15d508800a080115f001c8c807408006d30253dc801c0360b40092278390000608006f1051e3c80280801f75038b4481440370d4016e07ca1000f823a8e00070053ac003de10d8440032041320001808011ef001730801e293ffc003c080b015008c0c8118049e0c000608009f728140080021d4644011a08096c1010be8807c0e1570003e3c637400b20827cbb0001b0816a08024670a3124801e9e1ce0004011f8e000301521000020080055dc17cc08088080062f0031b0809e14c59c00040802beb01d004800207e458003a080080f063ef4801e08001330800655010cc9001e080085d06681c807a0826a13000188802808344230003a8800808018770721b8807857b218019202450c00d60800cf100574881ce3c812403f0,
  0x80ae05000c4c801c02196c00e4080102119b51c80240800949013df4803631fa5800847e18000050080006b22be608036094aa4002806ea9c002c0804f67013bac800608000ad0f1240802408001f700bab8807207502c0006080927d000668877a11a5b40004080300d0109ec800c080d69d00012c805c02268400120801db300098880580803703001a8880b60805387001504804e058a60004808011f50b0f90800a0845f3100003c803c23c6340018080012501182c80920802a010b47d08034080098f01cff880300808b070017e880320801d9505a334801c415044001408056150151f480041f9aac003c08010af20df6c804401c714000410000290f2c3480420801cf3000a5080c8080f047002e40803c19eb7800400800083080027702dfa9007e023c940062087415b000038802e03114c0042080055101d538805a0808465000c6c803c08029210307148050a19c6c004e0801ac9022e408082,
  0x819e310008ac831408009594dc224834808005770044cc8048088263900010480046133ec001208005112dd1a0809e03ff34007608126a7000378805408003a100f9908042080c17b0004a480722aeaa8005a08802b50001148012080cdc10006908002080823300fafc803c51f404003c1e87c40078083fa6d00022480f0080169f04c844808a111bd800720800cf70695bc8058080044f022374803e0800bb90031488004039360000c08189cb000528803008014cb0b8c3880540803df300108080240800c25386a48800c05a96000186775b0003024375002a804ef40002e08153e50011ac82400800283024684810208029470030608062080083301d72c800408fb2c009608000e905a8b880f00b6478008c03f8b00040170490001408027c5001d088064080298704d70080742811e800360800f0d09b7ac802a080028300ae3880480810073001168801c08e17000e008018a70517f0808a,
  0x5b998006c0800059080008306576140bc08024bb00683881da087ae7f000194829e08000250728e8801a073244007c0540e40038ce5234008e08001f30176408006080a7ab00093c81da080118d0496808060080187f029ac082900bea20000622a0ec000c3097dc005202d3d800420800c83012534801808321910000cc806019a60400501ade0c000a0800655005eb08026080c25d0066c4804c6afbb40080080012503067c800a080465d0369a8801208493850001a4800e21e13800540802a73005630804208474110000ec809c4ee5e4018608be98032e0809a7f00048c804a123ad800e808ce22100007880200800cbb00a4488010023bc8004808030e503c618801e080013d221f64801408146030009ec8028081315300038480803192bc007cae8cdc002401a2ec00ec08044510003f48028080009d08001330836f5002c0a7374009608048790003888022a18f140030,
  0xbf994002c0800511046edc801015d23c000c01db8c00500800c95001e148012080ac09000f68800c034b200066080335f00a2c48016080004f24e95880060801ce1000c6c80960800199080025702d2d1001e01d1b400260fecd80022086114100009c803204a980005a0c94e400280800e170a1afc802621d8b00036ae9a6c00120809467001c60801e323774009608020c3150d5880280802f8101b948801225f314008a041df0003c6a41a8000608003c701ef84807e080035f183b708050080028101405081661dea1c025210f3e0033e023ecc025e078d88001e08060e9000c1480163e5f8000666e333400260804219009f38805e055fec000831df74000c65e8f4005a967bb00018080010f03a5a08018043b1000b2080f421004b3c80140800d03005b7c80040a8864006c19ec6c002416f9740042,
  0x65540016c031d880062080babf000b6c806008077e9002a0480700bdd44006c040fd4007a0aff7800b86e61d80230089f1a90000e880600800065080016f178389007206cf040162080170904fa8080e2080026501676480080fc764001c02b41c0020084313f000044803cc8e94c0046080099b068490803c080ab11002ef8808c0256a00006080c41f001454805e080078b003438806616cf2c0120ad53d4033c0800b4702349c803c182d24000c08001cd2c54dc801e080115f0e3478805c0feb9000540910e8003408000fb0800377021841003eb2d654004c0252fc014a0dfde8008c07f40000f42f30b8029a0862ef90000848002080b5a3000460800c080676f01c5b88024086980000c0803aeb00e3f8802a5d3e5c002a0800101080016f10ffc1004e085af3b000034809c080084104a06c819c0515f4001408017f30d8734816008004c1052d4c8240,
  0x8013f3002b7480a2080a4d1000bd08080080d2170057b08052d68a8c005a0281580182080127900f35c81c008000490da58c81400811d31003554851008010af0105448004080a937005e14802a080008327b6b88030080127302374880380c90c800240800115022f6080400803653016f20801a17a94400540800ffb08b3ac80be0801183006138803008002a1039018801e05c9dc00384afd0400a2080be25001dd8801e30d50400040800047033e9480320366d0001c08003ad003e2880380801c990028d88334080062f0a1e8084800985800104080127d03ac78800c0800f431a6fe080420817fa500098c8004711e4c0098090f14005aaebdb0000a08030c700054c801e4a22600014026008003c0800869001c0080228043e4005a0800dfd00118880067b369c00600809f730003fc800e41ad6000460802f0900057c804a0800c6d004300800a08018d1008424819e0800a6f45639080f8,
  0x636c9c001e080909d00274881ca080132d1814b4803a03e6700018208b000044576808004608043af00045c803858435400067748f0004208000e50216ec8048081961f001ef4808a1c7848004808cadb3000038801e2890b4008aa32b68001c1d22f0005abe4f7c003c247f8c00b60809e0b00aca885b818e7b801c20800b5119174c800a030e70003843de6000040222d80042135984000c6f5544003c08017cb0024b4802408016cf09b0c4802a61ad78003c08005d5023eb0800c080136d01b858803cb21760000c04f008003c08002f908004a300e0d100f83c1b20004e08022e509291480125955e00046027d8c0006075f780042080970d0003fc80020800a31009200800a083844f000054801a0264c800040800053072db0800208002f500a39480880803f8b017e4480308ca2c4003637e1b0001e,
  0x80281f00663c8014033224008a6a8ad00114464ea8001e08000b5019a0c80d208000fb0ff6e8805e024b340236080063d4a3000828010000134c230080900800355080035900b161002a136aac0032c704a80054080009502f180803c080398b00c358800a2190fc00200825435000c94805e0804549027348805a09c65400600800c310bc28c80f0080281b01593c802c080b1b900059c81f87d791c00d82f5fac010039cccc00c2a066d8002809f7fbd000018803008d74eb000018806c08002230122a08002080a2f700763c800a081d4cb0000d880028060bc002808001f708003970076bd000e294598002208797ab00018c801a08019c7140da0802a0806e770003d4809a0801ab1000f18806808004ff00932885ec0d6530004e080f115005bec801e08000d305fce8802407707000427fb57c005604eca0003c0b0e780018080038f08003fb0071c9001c08001073897c08008560630005e,
  0x48e6f4008628cb8800160800853012b4c803c01a70c006c0800199c1bf84803608002d7009180801e2039f4002a237f900008080038f08006f70077e1001e0c397c004208023c50007a0800c0802d9d06ae2880120800c41009d6480420ab3e000c618221c001e02d838000c0804555045080801008000e508002770789610054266748000e0804ee900739c801808001330800527017315001ccc0024001e081d4170004388062080274d09c15481000800869293fdc80360784c8000e710194002e080cec9004d1080480800c91041640835a0c201c0342b292a801e6053db4003e17e6c000340801ecb026268804e8594f4001408000e30fccec805405714c0024090dd9d000014802a4a6830001c0800d85014988802005a3f80028098ef8004408002bd041c80802a1573dc00ca080148d00ec58801e0800be1001674802c145784003c080c5d70045f48010,
  0x8002a1482bb8802a08111e90037cc806005fb7c0090080062b284dd480460801867138df8804e08001f32113ec806008001fd0091a4807e34b96000380805a2f010810812a08006850035f4807808066eb00084c802c0f4f84000c0802b3f00124c8012070c78001c080001f08000530754e1004804a550002a71db34012008fafcf0000248014cc0be40136a92f48038008135a900102881b401b84000782c3070003c0801e3d02db2880503c5af8005e08000954863b48002080008b026c78c03c0800d790183808018473530007c0800a21005568800e72267400c6342290001c0801feb07b3488038062848000629a16c00d20802a89001a1881ba25259400020800ef91133e08004019d280068080319f003fc880160d154400d20801c8d0183788036080033502202c803683772000c60ed3b405ea0800397718000801808018e5024490800c0802f6f015a188022,
  0x14ca98035408018710028a0805a01d81c000408663df000204802609b40800280800337005c88805012c2d8000a44ee9c004208006f7140670802a0800125850c1480800805273015fac80d2080009d47007880fc850de000280802add000e1080180800251034e608024420108003e080188f00b4c48070080008305e0d4805a080045d037e1880a808000ad0188b880600800c9d016c0880240800737020550802608007d301f484802e080055d17e81880a408005950b69c080160837ee500005485060800b2309aad881ba02f37c000c08146650009cc80240800b030dfdf4800e08021dd0008a8803c080002f08000f114e0a100dc1a27e8001409b840005e08015371a367c8162024840009201a2f400f47f5f9c001a080001f233800802a082098f00008c8004080496301a58c8026056c68002e09608df0000248042080e789003bb88006080028700d67480bc380114015608003fd02d3e885e60802c570169a48002,
  0xba22c003c080885100199480fc08006a300df6c801c081652900011480020a2aeaf00001080220800125183444803201c3e8006012b3d80024080033d00488080720523e4005e13aee00230b0098005980802db50006908026139bf4001608007cf002e688048039fd80008080067f531a88800c092d07b000020805876e7b0002a09551c500000c801e0804d59010f2080508317c0002e11784c009604c3f8002a080006d08004eb02259d00122b86c000a45625b800de20e8ac009c080037308003c701999d002a05a43000460c7e3c000c08834bb0000848032080844700f0888058044298004e080184d0337d4801e0803fdd02fee080120806f53001524803e271280002a080683b00be4c8034032f7c004e10903800660800061080010f18804d0026080015d0c2b10802e080ff9d00216c808415ee74003c039774000c2652fc02c67327300204,
  0x80c347005cc8875a02c5ec00b408002f9c2f7cc805c0802cad0015ec800a0800283037bf080740803cdd000ec880720b3c440012080036d05aaa08078080002f05ba9080841e1da80010065718002a0800e27035b74800ca6e36c000c080023908002c500a7050012080040f47c0a08008084d509000050800c080cf5f000128800608179830000ec802e08001eb01e8108012080bfdd00015c80bc082d6d70003348034026c4c000250715800180eb418005e081b5690005f480300800d1305e34481b808130b7000514802208003a9004ff8805a08004ff095154801a7e09a000040800bb7048e8880b0020b4803780803c7101bdd8813c01f89001040803e29019918809a080178d004a64803c08021c1003684807e08003a15c09a0802c08016f70350d8802403134000b20b184c000c080a1a5005ed480600804dd7001af4801e08004d507db68800c3ad61000564dddb40006083668f00012880400809535005b38800e,
  0x80011b18b670803c264ac80006080033d34e2dc800608000610800463070261000e04369c001809283c002a080363500578080040348480050c6b848001e0623b4002e080a4270003c0812e0eb57400e4080080f00a42482ca051de800c4080085d299a00845e06d6f4002e2ba928002408001a50d12e08048080263b00d9b0808a0800449029f04803c080229d0793ec8054080010d120a7480248ab6640032080048114d4308004080130d043fc88006092ff400020800e4b005e28800608004ff006a3c8034249f3c0018058194002c080044f00cc4480100839b230002ac8018243a8c0042080556f007278801208014b1003474801204bf00003608003b3011964803804e304004e7007980016080024b1e189c80861fc4b0012c0ec3a8002808b4a7f0000488030080241700196880260d57b40076080384b00ab30801e05a9fc00600801a87000f24800e,
  0x171650004e0805a2900575c804c080274d0f95dc801808340250002f4802a08011f5167808801e080b04100092480500801529000b5483fc076da4045608000fb645d48800c08002cf2aba8080280268b0000608055fd02421c801e6f5b98007202778c007808039bf02ceec801408011a702baa48006c03ce0000608008ad00239c807c082051f000324800e08092210002c0802e080071f023994802a03fcf0003c088412100007880020846cc300004c806a080015d0f6240800cce0dd8002608000e905c3cc806008008e9da4ba480640206c4009e08697870000588016080055199f4d48030080017b039c6c801a29351800405a7de80348042468036c751ef002fc080d2fd0026d8801610d3040096087ccd900012080600bf2200020082aa810005208034080011501c6c8806e2050dc001e0800cf100142080280800bfb022590801a052bac003c0801dc50505b4802a080014b1ecfb08010,
  0x8086b30004bc806008018850031ec84bc047d3c000c02ea4c001808005bf01f14c8054080202709ca5c821c080013708001c110ceb5001a080e8510038d880045afc60001a048d9c000c0802b550175fc800c3766dc003a080013d011b988068080d823000298801803be58000a787b54001815b8d4007403090400a20804087039418804008daae90000188014091db000060800161063ca48012080033500658080ac0806e45019b18806c443970003e2f0c7402980800097270ffc81d60f1558001c0804d510204c08020082fde9000080806c1b4d08006a08007e10123b48176051d1801b4080240b0fa6808002795d9c001c08064090041f480c26a00c001381760f0001c0801115016fc88012080017f0800265010f2d00320a0eb0000a08000e98daeb4807a3c19e8000abbf82400200800eed0024148028080006b08001eb28b45d0026083f0a3000038803c08037f101eb6080a8,
  0x80002b2de7cc80a408004430bfe1c838201e948008a080f4af00173480480b1f8400ba093d4fd00003080380800de70f30e0807e0800a3900490c80be0800827009678800208017b92903cc8010a527e40014082ccb70002b480367a741000e80770a0026a70943400120801147018768806813ea28000a729e7c00320801d23044860808a087346300002c80840800059038d64800a0801279024ab0803c08005c90c10c88018080259f027168803e08353dd00010480660802231000bc080060804787009c94803608001c9080023300a3d90012c9433403a608069b30011b880500800577004e58809608003b305d45480a89e7d7c008a08004b117ed788034110040003c0800185018348803008090230002588012080020903c6fc802c388a14002e041e50003e080013301edac801e5689e80004080181d001050809608f8fd1000054802c36c08c006a080195b020fb882a80806faf006d18805a0805e6900029c80dc,
  0x2f0100000e081de1f000284806c0d2bcc002a068828000a095c7c900000c80260800d1f00548880ea083395300052c81502e1f6c00940800d8d001c7481bc0802327008ae480d40800a9763b15c800a080125f026d7880181b391800320836cbb00005c809c27377c002414a9ec001897d03c0004081b7ed0000fc800e08009593a7c20808a08006d905eb14802808039cd0005dc80d4083106700074c80d8599e3c0046080361100f40880240801a2f05f9d081da08005f30055bc816e674a0001fa35c564002a0808df7001a08803a080b3e100666c8008963e7400960803d3f0014f8802408003739205c08088046d700080052c70019cc3cdc801f409713000180800dc700c3e080065a1e8c001e4cd128008e0c2b44003c08018d100afd4801408127c9000d5480520805d310019988072b3c574002c0805dd700059c8136080004f04d3d080260969b0b0000148028,
  0x82570031c4c4178006c0a68c0004801ebd0006208000830e17fc8048083158f000134801e08000710df420805e04e3fc0054080058f011cdc80080946d2f000014800aa255f800d408000c5080037706da31001608006d3029214800646ae38000e0801fb500e9a48022228df80054080074f09e8b0806208cbf4017224cd6800a40806ddb00af40817a08169e100100c82bc0849f7b0000cc8008080234502bafc8076080c0910060d8800e0abb8c00100804bdd00e36480020800305005f7880be0885d2f00003c82ee0d14c0001ea6f20c006603412800ba0804e7900a464800e141a88006002b9e8001008025010015a88014080161301c22080124e9e9c004e08e8a00070080024b4acd00804423ac0800a208034d300b8dc80d8080917b000d4c805208007bb24c2a08366ca10ac00202d8924000a080007f0503408044919358001806dce80004,
  0x8038d701160c801609585610000188008080043f003c28801e08026b300391c81f240db78014208002f902a6848026220028004c03873000320800959060fbc800418251400780808ce30003cc8002080045d18a97080b21991ac00021357b8012c0aca30003a080cf0b000d14804a08001d3080030100c71900940800fe9009f60801e8f66dc00360800859023598800605f334008a019f6800567875ec025c361f4404700c334d500000480ea106180001608002330800745008f35001e08008e9006b58800e4da58c0028081a6a1000e6480620862b310000688046080586f024a74802a1e6168005a3de0fc003808055d90008fc800c0948640064021744007e080061100370880980857989000118811a080e9510003a480160998a63000018803039ef580032176df401c018225c0026120f58004cd0a0100078080363700642081d60801b8308b3348072,
  0x8267670001548004029ab400780800b650315cc804a08091ed002e78807c423b4000788be9f0005c0803dab0046e88064080158f0041d0816205936402a0280000533951c803e08002a5008e70802a086e9404f08a569400500cfaf40070094114f00003c800c08031d5003384800605d8580020080061700d048801206bf24001802fc5c000a03dad0000808000d308001eb019b4100540805ed90010d880181a0c0800100800dd5215bf880e0131a88003602413c007e0800cbb001520804c13e3a80042020a6c003e08093b5002278803494b120021608000f10267cc801a08002c500e54080420399a4004e29f8a00088080024bc05e5081166e3c6c00f614c79803b208011e749e804805a0727200008087df00028100000d427080800602f9ac006008000ef08001f3018f3d007e08006fd0025f88026600d6c00640a73340098,
  0x8018df13f59c800c080883d0031bc80120800bb9005dc080122bb33c00140877dc00520813b1d00069082b2080011b02f904861a4ef328003c374540002e06a8b4005c0804a6b00071c801e6c485000120804d2f002f14802408008e101a5dc8010028d340008080486d0096bc805a08012bf256a60804010002e306b820803c01a898000c039b10008c083899f00078880240800265175390807c080da3f000a38800604f95c003c080c4a500920481b20800679003790822603c24c005007ac440076042c78001208014d500ea24804e08000a308001cf02b3f90072d4142c001220ab700012147f0c00020800f0b0021988012093d4c00a20800595046460803a08002f5010efc800208012b9014ed880640800be9013ce0813402ff7803341d37f000e033b2d000343d8fa8001208281f500039c803e0357380024080393d0046008012080026b67c8a4800c,
  0x80a4c500977480ec9a46ec04680801b6502064480060804f190005a880040803e81026fa080180945b5b000030806610d5d40062029ce000e8080006508002bd0388510012080491f0003e4806c08118e50001a48188081b1cd00047c8034c245f4020c0800cb3096f44801608014b7020058800e025cdc009c0800f1700ad84803a1256d0001a86251400220801b7306c648805408011ef0027308002080089b0192a4801c080b105009ad4803226a7d000307931f0003408139870006a880123b1b04003c10d8bc0162041aa800920800f6b000eec807c02247c00e0080429d00488c81e60805fe302434083000c674001e00803b71000f808028080096b12dcb0805a0800655023ff480060819201000c90802408002ab0973f8803808003fb0800745003909002a08003f1003dc4800608003370124b8809c16cee0003a0800761ab585c800c08001d3012e34801810b41400ce0800683015c88805408007ed04e9208052,
  0x927450000e080139d006ee48016080048b027fd880480803325050238801209b2bc005c08003c7005f44801c2da2e4002c08014a100d69480040a360e700000c80363cd8d8002a080016f8e17cc808a085dd001160800d8b005b54815c080c36500662c820431b434002e0807c490065b880aa08057a100044c801c08194f50000cc80180800eef0178448012080a5fb0018d8803c10000490f20d080080800cb51a3c80802a083e3bf0003d48426037de0028617129400068ec788001a080280d022b8c800c290cec002a034f18001c1f27b0002a08059db000b4c803c081844900015c8006a084080098199378003a0800b7b436f5c803c2bc884003285f138003c2620a000300805e5701114080e808002f902067080801b7bd0006418a9080018080004308001850566b900f0531cd80026080268f00157c819e083f57b0000d08024080060d051b088048081b8cb000e08808e,
  0x800a610a8090806e08002a508003ad018cd500422286b0003603b474015a08000e9c96a5080e0ab01f0003408001a5251598813416de40001e0803229000fec8310591fcc00080802f2901f5f4801c054144004a4aa41800e80827e590002e88042080607900038483601399a400325c44d0001e080035b009e8c804e4e8468002408003f500c5508004080063d0099d8801a70d5c400fc4587ec002a083307d0002488114185d40004c37b918003202436400280860c41000204803008011811341e4801208001e7050550800c333918001e085d1bd0000cc806e0800185013dc0815a28ea140038c4c5a4000a080149f0017288080080074f053ff880640800455012b4081520812dc100015480c013e1cc00de03ab2000c6080229d04fcdc802e0800d790277c8839e0809d3d0014a480540806265008b6480700800503032064800c08042850016d48020d5fe5c0046,
  0x8023270048788018080877f000558805c0800e2f00121080101a9370001203854400ea080c34f000af88048bdb328006c080172701b750800808001b100a460805208015c1328644806e0803fad000620802ad90bec001002475c000c01f50c001e0808ba300a4288020080cb350010e880f408031a901a790801420a938000c085ed0005e0800757b1fc5480080801c271850b4814a080135d07c63082760802dc504215481480800a5701aacc809008016251320b4800ec1d13800180622b803f40800f7f18edc080380802051004ab080040801271010878805408001cd6bbce0802008007790091a08046080029303d4dc804e03aff8004808000fb01dbc8805008003cb005348800a08010f100666c80260800a21031058802e7fbe7c00ba01aec80080080d0bd006c2880660801ecb001b94800408002830058a4806e0832cf900006880300bb6b800100800359084d6880b408604000180800c770020708060,
  0x329290005801c320005c0801ff3012cc8803c0800a9f0047908048049d200016262a9400120d59f000020408dc00a60801a3f034080806c080020b0e8ae880500801a2d0009f8802eb4620400c251c7b8006a0802359007d1c81d40801e1300183c837804aa9c019408377b3000094802e080096b0082c8803e03419c002e195a2000f00813711000180807e4cf944000808679f10000a48030080062f0784c4802208317ab0007b0807e08172330006cc80020d04f000108392b0004a042094008a0489b800160818a5d00036c80620800bcb004628802a0b2eec001e080013d03c268806408000251d24408038080dc390005b0800a080170f000da4803c08004819c0c3c801a4ea49000fa08010730022a48074080049d8a6664804608059bd0044e8807a3429bc005a080146b00158081d807671004460801f9700f16480ea080019908cef082280380600004,
  0x803379005128800c0800b15002360800408000f108000fb019609001e03387c002401db2c004a08191690002c080180802047001210805a89909c007e07b9e0001808002f55855f08138090bd15000040868e082bf21000c54801e08002c577d5e880140563c000f6ca12ac00c4080aa3b00a13480180802b6d029e5c802a0800083080035f0b8c69000280deec000c0bf9e4004604d460000608006a102ec5c8008080003d16e8cc8096105638002e08009eb007284803608d0f0002408004190f87188044777640001c08002f508004cf0052f9001e080036d0239c4802026fadc0084bc4a9c004019b6b400540800f672ac84c802009386c00460816da7000150801a2b0174008e080078d002f408480b1a740006c080705701d68881fa0807a4b000314809008001cf080042d00cc15027c0802e79000ae4800c08004eb065734800a080023301455080180801a4d001b0080240800fb301204880125605740002,
  0x81725b0000b88060116518004c0456f0008408029c300481884a40814e9d00186081f401dc1801e40801bbf168090801a0806fbb01c8f4803a0656e800fe0502fc006a5542c800320803a13007ff4804c080082904485c8030080125300d92c80500bddcc000c080019902cd74804e01bcf80006080676f000aac803408000c7144f9c802004d254000a08070270009c080600bbc80001e08165bf0003b4802a0800259013fb080180800a63005340808c0800af11e4dd8801e09facc0006a22ce0048a0231e401a60800265022a0080d60801d9f000eac81ec0565a4002c0801d9902863c800660173800040800fa3001cb080800474b000780882c37000020801c4053a8004e101d9c001a03d948000a08041e700063c80ae081459d000138806020662800240800061a118a0802008006df009260803c01d708002a0744f400420e78b0000c,
  0x800f29003e80801220ad240180408f64004ea48940010604ff8c021805506c000a08004cf009ff0805008004a34ddd90808408108c100138880dc0f19500002898e1c0046086d813000180809601b7a40048b61864003c080102b000e7c80d20c313800260dbafc00480228a4004e08026590d2ef0802a021c7c004e080032908c84080300800a5700316080225e6e84007808006ad5f30c4804e08002932846d0817419dbc804fe06863400388185dc00360801b230d64b0800a0804045000aa4803c08022bd000ccc802042956c000a080055700309080c8082688d0003e0801e01db7c0006080142f005b1880669c1e1c0024d54a3c001804a6cc0006b5ee7800062bf09c00220823d3d000a68804210490400547831d4003e080a4ef000190801e96c4cc00340800d1f00c4d480086be75c008a,
  0xb81637000004837008123d900015c800808005db066e2c800c1c5d9c0012080384b0008c080520600e40020084074000408003f1020f7c80cc080036d080065b00900d003cb80a3400063d996800248d5490004e082450b0000e480080c2f74000a14c2b000540993a8008a080005909b2ec80960820dbb0000d8804e01b24c002c0800f953dc3c48046425b68003c0800dbd044f1080fe08182350000ec80167693c8008653278c001808000c122e394807e49f87001e4080045502980880ce32a5a40012775d4800340802dd3000a8080d808104290004b08158acd7e001cc0800d690736f88126084e5ab000114805a091964d000018800e08046d500730c804e080281f018dd0803c08003f50a1d3880ea080024b08bdfc8010080a457000b7c802a208fb000120807edf0050dc81e208005fb018ef8817e0833bb10000fc801a08000951b375880040e19f0001808140d10002408020,
  0x5a5ba4000c47f57400320230f8004e090674d00001480041ac7fc000eb4d9e8002a08001b101a0cc80b8081237100432c808008041ab004504801c231cfc008a4bf82800660800f3102324480120f7638001408009891c36c0800c08066c5002a0880540315800216d665a4004c08697ab000024863608009d900435081861b992400380806df700229c801c08537bb000084801408012af00188c8028080006531701c80360341580024080fe8f000ab080320800083080021d075305000605bc00001c0804b1f000a98802612064c0052d336680014bada30001c10006800205ac2480006026dac00100802185009bac8024050fdc00780e6c94006208002773c2dd0801608110c30001a480aa08010c91eb590801608003970070ec8012080005308001b1084e4100020803a2b0051dc80940800133abff5482d205e99000be1f1304000218d0100102,
  0x847f4b000054809e020608002801af58001a2be664000a34f65000241f1598005001d378003c0801391000f70843e2825bc00c61288780006080370101a014802808043a900147c807802fb7400a86245dc00020800b11004e8880460650ac005aaeeda800380810a330011f880226aa544003637a5f8008408001cfa06e0080021f2e0c0016080074f00507080061cab74003001e78c00320801297000d008046080cdd900291c80180e15c4012803ba7c021c080112d023b2480243f421c003008b47b50000348240119854019e3fb5a801e699e5640034025bfc00020800bcb0023e08102080da5f0001f48046037410002008005650143f0801c081692d0005288054077e500006080061f00bf7c801e08000e503cca880c0080094f0083e8805a0497c400308553540036080062f005d788042,
  0x82396b00026c808208000670800071b5c7290002040db4006c7f9edc00360811d530002208010080014b065b80801208003731d351480685f272c0042080010d06729880a208006d9022e5c8054090bcc0072080c51b0048e8807001c9f800fe0524ec000a08001b7158688805603505c008208004090314e8803c51162001ec08018c100d51880de0adf6402a2081158042a0802e03011b2c801a080f8c9000140800c080a469009d188012179c9c000c38d0ac0016080abd70062408012d3164c000608002bd03b190808c08032f90187288036d5c344007608018c70088e0806e42b2c4000c03851c001c17f5d4002a0800d0f248ee0803802f770002a080258d039b0c806608001af00f7908058080293f00a320800e03b15c007601c4e8004e080c7ff000ce48032080081503d47880b2080004f30813c808418dddc021007638c01ee745d300016,
  0x894d6c000430ee8c002a080214103ed788020080010f00f928803008141a30006b8803412f0f0003c080571f004c0883a80800443007e78842008010c10031f88018a47fa8003c032c400090241560000206f0ec002408004450046b480120df6d000060cd23c7000004800608014b1011198800c794900002e08006170047dc80380803a6700047c805e96a8d800f011a618000208001df04e4e4803c08001071858e480700800a3902d36c801e782a00008a08d399900003c800e08001d30272b0800ad809240026045fd0001e0806607000874806074f4d4000a1b6ea00042080051b010c8c802608023d5000b30823208007d3017ba4817c620a4c05a62633d80004535ce0001208000bf0fb5d480423f9c18001e083a0c002c08beead00001c803a3fae30002a09765c004203b1180002838e34001c01d97c0098,
  0x83e4ad000064800401f71c001447cfbc009401b39c003008806e100003c808a0800af100fdf8804a0810d9b0031e4800a080051b05f520802a8a4914001a0801ec7011af8803a080124700231c800208000a7021f20805808408a7000210801476d70800540800043517e2080e20b766c002c081012d00023c80167b76c80080080328d008948806a14aaa4000e080425300dd4880760800be900210c8144080085d00246c85460802383038d488032081bd9d000134800608068bd01eb68801808015251346f8806a144c54000e0800101080023301c769005a191fe4009c0806d0d0024f4807c1989b400120802ba500f8d0803008010b10f5550803c0243d800021daadc002a339a60001c095af2b00001880089865e8001602f57400264777a0003411d288007413dbf0014a08001cf00fed4802408006ad070f9c8018021844009608196d30001488034080201d0103b0800e,
  0xc3c680058080004f0763f880023c955400420800b89029860801650b62c00f2080035b05dbf0802406240800520800e8f0043a480120807f3d0021c080260833c5900011c805e080d98b000198803001f3380086080044501b11c8004080c6b300023480560474980010188d78005c048f4003ee080160f0241748140af495400cc0807885000db481eccab16c00c475c72c00e47ce7ec0006081b5930004f8801808004937f64e88006365c34002606b1b0002e0807e4300114c8038080060d69378480060803b89003868803cd852c00028080013d02355080021283fc000a0230e800a80801f49004218805a080114502e02c80500800209015be48012657850004031b8d0004808004fd0e1900856c08015c50117c8819c080020b08005f300879101b2081666900109c80ac0800eb9063dbc800e055dd8000608005bf012fac800c01a2cc000aa17ea00026,
  0x804b07005e5880a00803d9d038598805ab2f9ec004491367c002e080092b02f97080c0080033d006f90800208207ef00070c801208ad4bf0000288022878ab40008b073dc00160805b0f0050b8805608011d1013d6c8036080470f0031708766117f0c00381a9f5400101b5a6c000e10a468000608217e700015480280801df5000c6c80680c12e05000004805808004eb0249fc801a0806ccb00f388802a0819d9b0000dc813008002830867848018081307f0001d4803e08563390002f880340800503006240801408001af027098801c0801e4f0d296080268ea674002a080401b01324080281e96f000900813507000330806207240400b208010fd0c5aa8804a086dee50001c480240ac7ec00a00f461405d002da5c000608004e1cc9f6080aa083cd2d0001dc80180c42c40018080b263003ea4815408d3dc500002480080813fed0001cc802a080298f0016a0803408002e30800463013669001e08006c5002cac8032,
  0x297c400661056800034050cb800505d0878042c1131e0016c0834d8300064880f052d778012808004b1004948800c8cc600001e6150ac00580800713005c948030080022305cfac804a038d20000a0804d810022d480d408589c70000a480040825c2d00075c802a0800f4f00c0a880321087cc006c08003a900c524804002726400c008002417c4574802620ed800012080524b0080d48118037d340012117d980458080020b0cd70880360800bc38e467480220807393007a888024080223103a9e08014173918001e0801e2f003ae48012050d8800ac080050b01d58080543b96e8001a0800f43014da480225d1aa0003220e2bc0202080062f0a1118803e13e0440030092bfc004802f41c007cb3c5ec008604bd180034080675b000ba0803608009050299c4807a08024a1005b40805e01b12c00060802e0d000d988068,
  0x800cb3001c50805a0800469ac5264817c44c47c0088080035f00693c80661e5238006c080bef300735080180800623013140800e04663400282b7b1400e60803a27036de880d208011a701607c81ae08008db006408809208003d108004b10062bd017a08012bf00dbd081b00833407000530804602b734003c080018d04c044811c0258ac00100823cf9000084802c4af4a4000a08021850014b880060802b6900060c80780806227000354800e08003c77701b0800a022be4003e77b8200016138924003e081f73f000b38802e02ab3400b40a323c00300d8e0402c008006830b365c81c01e49d40386100fe8001c080001708005651ab531008a0d3c8c004299415800300d5738002a10298400420804f3f000b40803e8a81ec004208045530437c080846aa3d8001608004cd003f54805665eca0000c080650b0184488022204b7c009208001eb035020808a,
  0x54ec580054045d50004e080be93000d5c8020097d15100001c80060be1c80046085f4400180292bc000c121b6c000e08852800820800df300315c8186080f269000d6880c2514534003a08000950800329028b91019a080e31100024480a80805e7300040481261bf160005207b9840416080d16b000af0802208004093ca2b480300817e150001bc803c2e6c440008080337903ac3c8016080064154afc880380552e80016080ded100012c804e08000c70531c08038049eb000180804ab1001660801e08128e1000c7481600800aed00461482660800d2b0022a880cc0831edd0007c080e22cd03c001808004c10062dc802a97baf800aa808d7400caa996500008074e00018608038350196cc80820800b653093f0812c08002ab29e2a8808c0800bf50c3280801213ca84000a023dd8002a02b50c000e447968003c0466a001e697c7b40022,
  0x264c000301a106000800833bdd000820806410000473a3ab880143fb15000540a941800181f6bf801f804ed58003408225ad0000c081340800cf700ee78807e08070870009a480720809b17000268849e0c2c3c016203300800228a1eb40012080006b080038f02ad510030042690001408002334623b88016081a42b0022ec800808002ab54251c8028081224d004674803e0c508000700c5d60001208007e14610f4800c0285240048080cd5b00194480120807a9b0048f0803208019db0045a4842c080355100448480120785900054080340f07e058802e083b14002a0827e27000168801e08043330480e4800c08015b50a61c4805a081300f0010b0809e922c6400dc08ffac000e04b56000180434f00028d0cfe0029608440a100008c801c08110810000fc802a0800013632478800c080260f031530801a080275500dacc80f60800989003a1080460607ec0036,
  0x127ff8007ac3c7c4001ca1a954000c38bb0c002a13f230002632baa4003a07ad9000506fa55000700800773031290825a03eb2401f2080e9b90017988070505f0801880811b21001b3882885208e80024307b100010696030000608006a30155f4803024144c00140a359400ac08030df012c3c8018354d74001408003290295ac801e0800907003910800a080eee100078c8036031050005408005d50042d8800c08a95e300009080e0082537b000a9080e21ffb54009e03f170005803ed000338061bd002fe0e219400620807faf00031080280818d6d00018080920802ce309d3ac814e0800191668c4080020b723c002a16bc880010080002b055ea8800e08004c71f38dc8024080ebb100047c800c0800f0706fdc4803a0800175053b68800c08000353b754080c608002a50c64a4805028cd540010080097700681c805a,
  0x8000fb080023b010f690018210678002c0800e95014ea0802a08002390800269027fc500360812d25000ee080060800d875e31d483360801517003238855208309410000ec80360864b29000088800a08aab3700005480060800ddb006768803601aa24002a0808065001248801eab50f40078081a4f10001a480262017c0000a0801a35001d1c803c0800d3d0bed04800208002590065908004029c58000e080094300d1cc8010028734007e08002b3012390805008000c50b2f7080522b70f4004e080008332c670813409dc9e300000880462b2b1c00540ac002f00000c80c8a28f74006c0cc34400520812db700220880de02714400c21f90d801081c66d800942346f004b0251bb0002aabba9c000808018c700107c801e17bd300028aa8b60005008001f71cc000800c080017b02826880420815b29001c1c800408027e3007f5c8080d90724001808d6a9b00004c80b80802acd0093cc805a,
  0x80010d010fa4803208000710c0440804007d940000808003293a4650801e04b46c00340802635073764803208049d3021c68800a080576100050480b0b60a1c008208003050800617007cb1000e08000c103e02480184dbbd4005e08027a7000a3880ce047b640046053d00001a025fcc00360455e0001e08398570000c4800c0c09f4002a02610800302710780028080107b01d44880c0080015b1ec9a886f22a4e8c001c1066ec000c08013c30012848014080006b02272c8048431e04003a080026b00b568803c13605000080800101021b20805e01ed2c01dc08103ed000e8c80461000017cb8260800e08036e900047c804818cdb4001216333000280808a4100108080a2c7e4d400802164dc002e08006f7014760800c0834717000078802a0801e950da3dc80320800bb70134b080067e25e4001608119e90002588026047b9c002e080c3470005108024,
  0x5d02c005a0800ed10186e081900800049bc2ec08002080009d08004e10637f5003008020b900214c8034080135d11f4cc8026035d98002ea7388c000887b1c40010387564007e0c46e0000e5e5db4002a080022d0082f080640516a8001801990800da1214ec01d8021e64001a08002ef008020803a08002690a641c834a080005908000ef40c92943180813b6d000b08806c08002870068b0800a99daf4000212e7c8000a42783c000c042f0c004e494bb000300800511113eb0800cc4a268002008006d9784238803a0800125318f0c80380821e83000ff48010026dfc002408000b502727c805a0800f0b021a9880080803f79005ab880d60800bfb04c6d4804208176ad0000d88002048f940034080058f062d9c80bc083f26300035c8328023fc4003824af3400220801a230016b0805021e6b0007004137001380813685000720831224d1f4000c,
  0x58c3380018080014b00c588805a03ee8c004a08006530028608330080026501a080804652d46c00720816b170029d08024080017f358cc880a40800c410023808016080158f09f924802c08068d700fe2c8088081ef40056189340003a0808c6f00e0ac80421459c80074080007f0708a0804605afb40002080023b08003c70149510010410a3000240462d800800f530800ee0800ae501a96481d60800ce300da2080340833e510000d8802408008714f90b080021b3e74003a01cde800023500d400047635e4005008043370056748132074158001c080ad5f000450800c080003b0800265056479006c2de280005a080154100e03480860b4ec00066c4d12c001c0801f0101125c808a1ce73800120632c404e8080fc61000284802208002f91fc5f0803632ab4c00381c2d3c0130080100339555c807a2f7f4000c41a5f6800f808000b508001f30442b9405a,
  0xed3c400180db2e4001828f864007608003df0039a8804e0b15c400ce0278900012080691700176c80c008002f909398c80f408000e503216c8068019ebc00460a09680056080e0e300013c8096424130002e23d57c00420800de706e370801e080018d0800199043bfd000e081ecb3000aa8800a08001010f7e0c80602ee99c00de7a8bd8024e0803bcb03b21c800c387b140012110270000c221eb804fc08006ad185a6080120804f4900309c805409fc94300000c802a0801f91003b4080363b3ebc00240e81940012094308003008120df000258806208003551ed15c802a01e55000300865b13000250802209f862900000c80140818a9100010c804e6c4328001e080c115001bbc8234080bb0900070480181f9b14004008050fb00246c809c2796e4001a4821580054441520002208012bf013014806eb9d380014807cfb000cc,
  0x9a1e80024080024b01932080020808a6d0001ac805a02efa8005808088610034f8800e02cd7c00460809d31002c70802c8278a8000a08010c9090654800e08f918001208671b10001f4800a08001bb1653f080201c6d50001c1b3078005a080043f402cfc8008019bc400cc0809b6300184480d802003c022222c6d8030c1b5bf000c4080032900ceb8811618eca400060812d0d003d30804608018eb007e84807804f8fc00c60c6cd8001ecf52d400560838f8d000080805e0819ce50006e4800c08004ff0bf1b48036066240005a140e4400200817cb3000d84808a0803e410005d8801e08016ed00697c8018865c6c000a08dda25000018800c01c8600030035040006644b7640164080062b207c048076083529300024081d6080275300073c839408d24c0008080018d10ce04803c01cdbc00100800251080037101fc8d000208002770067c08036,
  0x1dacc02e45907bc002e080c1db0008408018338af0004a14d5ec001c127bcc0192080166f016f20811a03426c001206efb800800a71980084100003514f5c08006034604001008035990013d4803208008f93534b0806c0813fdb000a88801e027e2c001208005ab099458800406a9b000c210cce4001808001eb02b8d48034084aff50001ec805633e61800281bb1d8001408043f9000550801e0800905a1ccb480965e92280054080011b00fb2081fc0800503003cd8802a0801349036c84802608162c700018882680850d970000a8841604bb0c001c22100400480838d4900006c800820db74003c080b44900031c802e08072710002a0804205586c0006100950000e739564004008a27e10000e48006180000b9898c880266f094c017808ce5c000202d208005a830644005a08003b322ab00803a0801cf30865448132,
  0x8346ff0001b0800ed3dcec002e072f78000e1800013522cdc800c0806e2900880c801c08005990d4acc808c081d3ab0000ac8118081c8f500008480320c01a0060408000590449288020080dde70003088046081e9c700009c802c55cb94002a08015bb001d60801e0800b23028c6c800a419b50005a0800a57022704800e081f04b0014c0801c0800f172377988008080094300bb58800426f310001a0807d090028dc8090da12840004080585500068480c802233c006602889801840197700326086caff000194801e0a5ce8005408058d500bc808022080062301c1ac802ac5b3c8003c047910001a080a87d002b34800424447c003602eb4800189e8f38002408001e702aab080a208000fb4a10b480500805c05007c9c808403b6a4001e0edce8004808007d3001e0882a40a52d000aa080348b01d344801c080d5c1002f4c800e13c9d80082083b8570000cc8060,
  0x8003a916b36c802c14d34c004213c628003004a9f8006a08006df01518c800e0804549007f78801e39157c0010080792b0026c48048080642100074480a408f4a7500001c80128e22c000166091bc004e0400f8004e08003f104950c802a080055d002958800c08240f7000ed08062038b3405389688ec001808023950483548026080011b0800125010cc1002a080ebfd00043c82800803d3f03e8ec802608003b94939a0800a080246b005d0c804e06dc5000320387c4009608001c90dc4e080422602ac0088080062f039f6c81da0b7a08009608026590010ec800e08010bb00a850802a449ef4005808001b102972480660a5000000e080f36700181c806008333bb0000dc80480801159000d1c813246231002f80800a8104be4080ba0804453018054803008002dd080033d00507d02be0524100086035c2c000608004cd0270688006052abc0040142b24001a229c280094,
  0x7ebc0000d610641c00f2080038f086c9080cc33495808ca08013690b874480120d8760001c08000f10324d8800c080230b0740d0803c79e9180038264b08003408003593cd98080181705b000360a706400240f135c00080802903043e1c804c08001bb05793c809c0907740006044d90000839f86000700800337033540801809655a7000030803608008f505eb9c80180801517016584806608017090e176880120e796c00260a4218001c135180000e0b21fc00a8083659b00008c8052080048bcae990807821168000121985ac0014082f8990001cc801e14ba18019c08068b100024080422ca684000c080009d3c5fdc808008023dd01ef04867c0801ab1000d74810a0803c01010808802802ab58001a1183ac002a0800a13031940801008002930523e08002592e64001e083c2470000a080484300f000ca0f19bc003c,
  0x2c577c048c0b2fbc0012938ce800142beac00012080b435009de4801c08b1fe3000024802c03c7ac001e080026500a51080580367e000266ab0ac000c134f5c007c0807eb900750c8044088b640052080da9f0004c8806e080041b12e76480240802e39000ab480280800859001dc4800808021410c1e748006a88788009a05d36c000208016e109029080b206f80401144704fc038a08048190011d08030398c7001100801421013b50800c0802803052448833009a89800fc08051e3002440802808001f3108510805008003710315b08070225870002a867354001a472a48004016f518001202ee9c0020333e8c001208f01ed0000208052080063d002a848018080496900c30c802a032208002c3066e000227889640018080468b001d1c800c08006c500a9a4801e080f689003d38800868ac08003a080023900d50c804a,
  0x828f1f00009c805008002e3120d34801008002410094ec801a498e00001808006fd0028908012084ebf50000c48012225538001c080154314a1b0803e0810543000cbc802a58bf80004615ca2c004e0800577360df88008080007f02a90880042ca3c0000c0406f800063b7e64001401b2740028080037100d1c480501f895c04ba46c8f0003e081136b00095c8006080bd5f0036b880160909fc0018086493f000054805a082527d0001988062080079d0a2994800c05167400ee0802429001bc0802a081690f001344806002637c00260802bf3043d2080060c12195000004800618e048001e0e110400ae085614d0000b08006097b1c004e0802f6f0011d8806a8bbbc400e40800239135054809e08019a90171108030081d95d000ef08048152840016c021c1800260b9a2cd0000048094080116301b86480500800b1b00166c80962dc7d80030080a65100a4688052,
  0x82242d00009c800c080b66f00b52c8020080078b00bf14800c08001a5657514804e1beec000521d1084004e08007cd004c80801a3bfffc00420c3e98004208007d308ac648016080042d02053880800800679036178812c07b5c0063009098c700002082340800f176a1728801808003f100d4c880881e10f8000c12b6a000480800595009270804402e6a8002a04fc84001c081d95300155480023330b8001cbd894000120592140054437dfc003c08099bf00018c8024080006d0622a4802408497d500033c801e06a65000302c6010002a0a979400320606680028080078b0021a880242c0100013e08002c501d00480180844711000084801a08df19300002080d8080018d04f310802808014750292e083f60823729000204847a08006cd19e0c0800808612fd0000d0805a0966bc00062accd000062cc83c00360800ce5015268805208020290082148030,
  0x832c400b20806ca1002a308050037e10000401b108003602532c002c0bc74c0028027834009ca0afc4005c0800577008fd480720883aa700004081685349700108bd45a003ca08002dd6a3374800e052390000a080021d029ebc805602a6d0000c0803fad047d3880ca080034700cce480d403a5c4004024ec7c002002ab5c007c0801381003a14800e0302a8004605796c008cc70fe40018080f60b0003dc80e2255ff0000208006fd1e7b5c805e08011d1004230800e103c1c001835b8ac00703450fc003c08001eb00867c801208002e3012be88026142d1400760807baf0066f0802a0878c5500003c840e08001b703018084f8176d30000c2a93a800c80800f6b02bec880340801c99000a808068084e30007e8ce87c001c4f72a4009e087dc0000408000b5318768800e080042703e21c8028,
  0x75920004808032f9012110802a2004d400107561a4001a0e298800180872bc5000038807034348800fc0764a0000c0800047344418809093c648000c08000895fe65080120800de710bb94823c97528401ea0802875062ca0811608005fb002c84802e0805d6d0004c8804e01f76400440800347032adc80480800a990254ec80766c60d800082f17b800040800f3117bfe080560805e9f004bf4802a86c36000be082ab8f0000b4803e0255280024469360000606c31c00c68f9d0800581b74e802e808007c9040758805a082fc9f00018c828e0800b8900a9f880ec084a4f50001a080640808f230015a8800e0800b5d01218480ac080f07100030c808c12fd54008a0802bf9000608804003ab78006608000d3080010f0243cd003c080041b005544800805ea6c0006080033dd4a75880180816bcd000d58807e08006d9004a0c802808007d371cb5c812801e044006c,
  0x8036e30004f4801c080095f003144806009c30c000608156830007b08050263d70001806d22003340808c81003e88800e0800977005054802e080002906468080420801d390020f4800608003cb0251708008c1bd6000d6080d837007674807408000bf08000c52c974d0042022a18009c08044fb0160d0807c08000ad0addd883d2080c221001254803c080007108000ad03af150050147514001239ff08001c02bc80001a5714ec001c0803ae5001ddc80140804ab1002fb4803c08047290115548070080016f105a74803c08c33a3000054800e448d0000ea6e00ec00b205d22802c00898fb300005880122cef4c002a0e539000580829023000060801408006fb0066b88012080769f00a49c80122117f0001814a880006c05430800720635140312080013d9f0e20803a0808159004374801e080b249005df0803e0800a67012bec809a0803a6701a4c081b602316c015e10f6d8009c,
  0x5d15001ac2193f8038a08030c701e9348018c9f7040012019e10001c0514680048074bf8000e095dc400400800c6d007cd480840803e330120fc80080800fad0a543480100800aab013e9c801883c5bc0092080014bc510a081501c6d80001c08b6eb50000488036080006b080035503a045003c4a459400800800a7f0023b48246058558004c08037ab0006c0801805da50004e08009f7003804805a0834fc90003c08032080074b053a5c801ca5ff0c002a080029300e1f08018021ba0003c5e94880006029c34004813974c0008080078b0baa54802801ad9c0066080010d080011b1d076101100801a2f0137c080229117cc00c801b7f40142039288005408000ef392ac0809c08022ed00c91880140802047001360807208009d9036b6c82ac08642c008e08002f91fdbc88062081279f002164809c08000838e8aac8022080050332cfb880920b898030000048078,
  0xd755c400d80b5924004008087a90002f4806e0802681030b00802208033a100045c800208000e977c2d8802215ad34005a05094000143b669800340805a1f000e10802093989000ca086c569000024801208005c9007db88012080059f0eb80c80bc0425bc025e0327200472080248501f10481220806641007448800c08008150044e080220d1e440074235994001838128c003c029c9c00821c6d88001e080022d0085bc80202aa86400340278c400320806cc7002d8080d2c6b7bc003c0806a3d000fbc80163b536800ba12df2c000e0a0bed9000008800a044c4c001e0dc218002c080029300710080040802b3300178880de47f13c001808028bd00530480367d08e0010460fb98003408004fd72a530801e0bf754007e04dd78001e0800017364ee48008032f2c033a508ff8004208008cb14e0748072,
  0xd6c14003208007cd00398880100804f8700a5a8804a06adcc002808709870000e480025f4680000605e31c009008005d126a39480f0025fc40216061d6804f21625b4004c019d34006e67ec100036080004f080006513a2fd00880800119080061f0114550018087b51d00015c803808003377aae2c80960800191080025104ad09009a0800bcb001e248056080029308002ab0401c9003a1300d4003e08003470894b8801e08005cf00d28c80700adb8c001e08003f52f088080960800329008a548008179f4400220810a2d0009008030085fd1300006080a81c665000480804d41024b408020089680000408001eb00c6d880060811fa50002dc8050025834003a08014cb00db18815208043ed01b63480280818b1d0000b48030080443b000a5c801ec946380098080003504ac6880f0023fc8048c08027ef0093e08148065370008c0850eed00006880120812c7100044c800a2475c000bc0801885056008801e,
  0x186660005a08010f3001f8c8056084cf5700014083006302c0016e0800dff0464a480b267b00000061d7d4400180806b87001344803c03f8c4002408590c3000054807e085ee550000a88096080042d00351c80180800f533752c4800c087d54300003c80a20800b8956d390800614da8c017603f26800fc060be0006008000830800125276321010e08001511d8184803c08024dd02d4c48022080019101e8b8802c84ccd000220523a40006080163d004020801e088cbcd000054801457f44c0016080001f080002540fbf1001e13bb04002c03698c006a0818659000168803c399db0004808000a7080010117bf2100380290300220080276b040ad083260256040208080010d00e37c800608c16fd0000188068081c0ab000518800a08008ef005e1480a48ca554005822707c002608ed3470000208178046a1000261c913c004c0a1827b00000c800c08003fb042234803083e6140054,
  0x810c69000b60811e0800e7d011064800610bee8000e08bbd400520800329010068800821690800101263d8002636aafc002808005d50bdb7c801a0b4a2cd000008802e08d114001a08007e164c64880460800a8b449ae480440b2ba4004c080269b0022d4805a080273700dd888018609108000e44236c000a09af08000c081396f002b5080420800151011904801e08008e100393080780801709002d0080b40800443141f18805c08022db011ce08238080120d03d3b080683f7d60026a0489ac025eaa76d000785bad20007c080275500c01880123632c400180804b25001f4480383a0e94000406e64c00420801069187f68805a0cc3e4004403c7dc00720804e170016d8803a05cea4000e2a059800100800d79231c48806208010fd12bf148016080011b0558488090142c98001e08003590049ec80420800dab00d908806c08030cb0004e08060,
  0x8001f70472ec80060823a470004508042641d9c000c080220f0097448066080576d000be8802c080033d01f190802a1c4bac010e02968000700202e0024c07393800ea14754c02b20809f95005d90816805c700003c03a0080026080037701bd9c806c08005a7003b2480b403f8a40084019f6c00240801ec10292c480180800727012694806608370970007708042080002b0800049080d05008e146cd000120802f75025e548008052f64005e054c6000380708d000700805a0d002850803e3c2dbc004615397800080ad188000a080040f0487748002080059500b260804208124bd0001dc805a173138000c032230000c080b6570009f880120802987019e4c806c080019103242c808208003f14ac6e8806840ab18004e0800c9508438c8054080644f0071bc8004081e917000114802c0b0a74008a9186b0004e062f9c01320809ce30013708648,
  0x8057a1006604804608008c3147ae08032043a540060080038f00c5e480a0025314001408032a702d6f4805863b2a4002008016130d3054802a0dc6f000640800199080037702d1f9004e084a97d00003c806608000f117f46080060bdcb4001a0e9920001c08002230a6e488218080085154a0288336083e6401602e9674000c08003731a910c80720802923000ed080aa08242b3000cd4801e0800c730259c0802e080467f001b2480421a1c60000c081b253000a9881e25f5d9c005a080025f006010806c086d453000128813208036bb000ed48070080116f031c2c801e09c5b800300807d8f000858802c080031d040640800a08252a7000114802a08fbc800b0089e9ab0000288058080005305a9a88284080a80b006740807e0824cc0214080467900189c817c2eccb400901e8adc00120806e0003008047ed002800803408001c90800269010909009808022e5000d78809a0a4c34003209af19b000010800a,
  0x81ee350006bc80b401d944001003582c003c080020b01485c800c080115f002f04800801b9a400640800233438dd4802c0800c890014d48004080b6a50021b4802a01dda8000e080137b0122fc80a011214c0080080c81d00016c82f8080903b008664801a0801b73080348802e08011a1045bc4801808019cf0256a4806e0807e010009a081000800b4707c9e081d02af040029a2bc24c005e21bdf0003c08009ef1dce38801a080049d031da48006a0f988004009eb6800ae0a0aac002ad707a800961df5ec00200811c5d0013dc802408042830019c48022033ff0000808012b901a360803637fb8c0006080d88f0002a8800a080062f002e2c80320589d000a0084b3fb0002d08476a32734003cc7e49c002e0329d000200302f00046080b21300210c801401d0ec01ea0807e29003a9880860838b8d0002cc8028080017f3a6e6c801a0800a9736f7188036,
  0x8000c725fe208070081b97900078081b2080643902225c800408021e9002b44806e0809b510032f8802a6d85bc00040800d0f05cf7c8024b3d06c009e08153d10015f88028080013d0b5d28802a08070cf0056f48002080079f34bc708028149460005a0819085000894802a0800449005e08814675bda401180802ec3043cec812008041150003cc852208027ef024e5881980cedd80026080327b0238dc802a080015b04f1788012727d2c002482258c003aa2a66800142c8b400016080bcab00024c805a1196a000322b8a840018080d577005e7c81a408017cb005cb480460801ecb0176e88002080c96b00754480660da7380042083fa2b00005c805a10000599cd610800a0ef82c000e1c594000706c01200014029df80024045970000413a958006e1140dc04861abe800172a4ff0400303527940012080003b0baa98801408013af0018508042,
  0x84fce100010480225685480014069d6000b20801529006c24809e08023d500208080581885b000565ae2ac028008002590d1a0c81280f2fbc009a5a29a000ba080029302621482be08004a305e050816808a679b000060800808004eb0093d0803c0822d11000578801c0801cb5029820802c0801afb0b89d8806a08008dd00ea6c801e021ee8003813d5e8003008011c54b53688006512aec00480413840016033420008c0475d801844c590000a4066fe8010208001a33d676c82c208019ab013950801e08105bb001f4480566cd5f80004084648f0000c08036c643440048080abaf001d7c801808007571442ac8002080273503b51080180d862000d60312e4007e0286c80038956348001c080019904b330803c0809cd9000648800601c25400120801ff3000c48806e080109109799c80fc08009e300e3d481a407a8fc00060975400030,
  0x84445900004c805408008cb7b98ec804210f2580018080a5970035a8800a1222740024187e54003c892044003e08009eb004448802a07523c001e0a090e30000088030a679a800b808001a3010cf880aa09ba01300001c81aa21c91001842cb788003608002f545ccb4801208003a17663088008044fc800040800d790029a0804884a2300038089120001c7a92f800140800119080021d014e010072105794009408024410ddd9c808a087905b0001208078043c500402332f7c000e05ef90001e031d5c00463a1b98000c885db0000208150f70023448094080002b08000430e883d001e1dfad80044360d0000840e49f80318218b48010008f19df000048801808000ad08000bf0794b900da444724000c63171400160801d710541e080080ca570002408081af016f48802e08691fd000114804e081f13b000390803008114010000f08032,
  0x8298cd0000b4806e0800c312565e880a20801dc50065148010080035b2925cc801a090170d0000108022100009d0212c480f608001c905ec80803c272328001a0802593000604824c35b48c01ae0818f49000de080ea02f0dc014c01b35c0270a8ae14002a021ac00046024c0c003c080002b0866dc803692c310006e024fbc001c2b2d2c002a522f78001208003e5208ac480060800905004488805408022e5000ab0800608008f900cec4803209238b30000208004080314300058880ce0805675000df480280801aa700dc5c80862c032000780815dfd0000d080062b20440036080ddc5000bf8810e08152ff0000c483ee08009ad0093c0802008e58000a8080007f052070801608002a503ff8480480800f53001cbc800c0818a43000a7480bc0802b31018dac806a036ed0011408028bd000e5882de980614002208000df07fde8800c08016e50027908062070dd40016080403f0020a0800e,
  0x80059f0089308186103b8c03b408007db144d6482220869d1500003880ae0809535009034805e0800c0701f7a080b40cabd8004215368400245e7a84004eaa8bf00008081b713001b8080cabc1d2c000c0cb8ec00060802069061a5880360f11c400ba08002bd125b38802c70aa7000361de324009c02996c00060801e2b03b1a0802a0800da3010dcc8010082c5bd0002f4802a08001c11e3c78806e0805777003b248028080078b68f0c480a208002410705d88014080de5b005980801008023ef01a2e0807e03b724001e08188c30000a8800e0804b850007fc807c0c050401c208003a1cc5d9083bc2134a801cc080289f058680813208d031b0000548026080675b0007f0800a0813873000b94807a080bc450026f88004080089f00eac0804213c344002602a250001c5b51080014080013708001bb01adb1006c08012d10090988022083c37300042c8008af290400120800e6b02a5c0808e,
  0x156ea403600e476c001c07e0fc006208000b3080015d0173e1026a0461740010056c7c000608002e708fca0803202678c000acca128008a73329c008604b8f8006008007d301839883c0080039700b5d880043e7540002a36e9ac001a08083dd0047188004169a10004238016c002c065bf400400806d0f001584807e161dd800120962dc00440800ec325ec5c80520801c0902ffb880e608005c95771cc811a08019ab0da00882a6065134001c080245f0b0874801e06001800120802287004a34807e82b0d80018abe9b8001a052c04003a7347f0007808024d902f5e080660801655006dd48006080f8ef000258800c06d050004408000df010fb88058080048b25d928801e080f2a700054c801a081bc130004488028082cc8003808032f308d6f880760801d3500bbec8020021c64000483ddd40038232f94005a,
  0x8263c800d4080cf61007010807c08004eb00c678819ac471340196081500d0000a883bc01c160004e04127c000468522400aa08036610115b88096175ba40006080402500887080167170b4000208007db3643008016080241700327c801e08d06eb000018804e0800295b8c74c814c08459bf00038c80040800515026724802410005ab003b64804a0800dcd004780801608000c708001c101d7cd00f2080085f009110803466b3e80012080040901860c8044081d8e700008c81b008046390005ec808208000c508001990f5ec9023c0801c330d1c80806401c0f8007e080560b00047480aa081a30f0000c880760805eb70013a4820a0803325027948803610ec0c002c331064000c08022ed0006a480e402032c026255350000681aaaf000c0080416500cfb0800408003478c4ac880360800a490572dc8038080049d0bea2480040e71ec00600853b9100009c802a08004194dfdf0803c08000ad0543a8801208005510a9b6c805c,
  0x21ae0002c08b79250000b8802a086ac490000bc807c080015d0d257c805a03ed18014c103f1001240808209000df880203859e8001c08004070074d080d2080006704fb6c801a0be198007e080975b00046c804c42e49c00020800be9877640802808004d5080051100ab310014054148001c0802dd303b3d0802a080597500501c803e12d0c000120808d5b00185c80a808089d1001234807c08930400140802a6b015224851c0809de700019c80420829dd100097080060b8804001e08004ff031e888030085566100006880f608026dd00131c802e97b0000042222fcc003208002ab013358800408012970293d0800608000b508001f30c932500841b9d44001208170ff0019c8801405497000461ea974001e08001eb02104880140800b99075440802a03cbe4000a069ee8009c0669600042d3ae2c00380234ec003a080018d37d2088056080edd700013c81de975ed0003c,
  0x193de0002a0c527c012c08000290bf2dc81060466f8004e0950f4007e05c0700006080021d006864800e080a17d000598807c080b1d300459080c80e7ce0016e0809e3b000a4c818008000b305462c80e2080232f0b5c8080369cb664003c080d67b00072c80080800a7b003fd48046080006705af008012091aac001e08047710071a080a2083fe290000b4800e7a3a400136051bac009e0808eb1000238825e29dd7c013c08010a50a9be4802602412801200895a800400810d53000108801a1d692400960802bcd06213880760800a97020fc4800e080009503ce308012516c74001c0873883000174805408000e90160d48008536b3c000a081d305000ca8800c08000671560f0803011f2b00030bef53001d63782cc0226080017b05f328803c486780005c080721101349880280841c51000078814a0f6dec0044080405d0003ec804608166db0002108078,
  0x84b37d0003a880480800f470241f8800208006cd0646648042ad5df0008808001eb0a2f00803c753f1800320286c4004c5ba07c0030617cac006e0801da5003bf081426d1eec001461441402bc114aa40102083a1690002b88110022f8801ba17d51c0254080f175001f9480400800b89227304802a081ce890000a8804a9e49d400360841b7f0000888048907628006c080c9af0003108010080096b257250802419e2e800260801709001bf48016080577d01e99080261aae6c0016088490b00004880180800737cbe6c8804808031ff0008e8805c080b71d0045e0806a0800a1f001d7c81820801915072b98811208014cb080e8c8164416f44002206e268010a19818404c892909c00060802d65018db880403cf558005408021e900240080140803d3f00146880280802a9d0091088030080009709fb2880b465a540000c080066510d4d8801234056c0032,
  0x80141b04c220803008a4af7000080800a02a234000208001750e2bf8808e0801e07005184801e0801acf01c29080260800b3f00422c8004080220305dbac804e7dee600038106450002805aea004f243283403bc1f34d40028080011b16b3cc801e080a141001608800c08013f9234d20801a30685c004211b198005a0800d1f071194804208000c7210f708018080085100e5c0800a080040701d0ac808608008f5037ba080480d6330000a08005e7010fa4800c41c3ac0014314aa4002a19178800580800eef088c38801499a6700010036b70002c15620800c008002330172488112080045500a34481ce081ad710011588008080012508001371d1c29003c8dd4b001b00bc39000660292cc04fe3285e80016080063d01158c80060800e271b74d0805408084e3000e2880120800ad9005a3c808a085c6d7000090801a080fd67000df4802202ba28001a79c70c005e,
  0x80360701a3c480140800c4100af3c819008004c1008afc808c08060ad00053c81900802aeb0085d4807201bd9800060d4ea40036080024108005e7008c11006808738000225126dc043e0800049080007f048b41001e062874003e0859deb000028800c082c05700053080160800a811e312c8018082b6af0000cc800e0801a87000bd8804e08009254a8f9480460800137124710800e0800955087664809c08cf9dd00001480e402ad6c001805f2840034262584003c080aa9500069c803208000ad01b8c0803c050d08003002750800e4080003506cb608048080b40b00193081360c32c4007a42317001b40802f510048a881c20800d551989e4853c01cd2c00160829ef3000060804821da10003201cc24000a0a61b8002c70b74000640800eed01dd18803e080e5570001f480300841ac7000254801e0801e17047960801808002ab080032b0186d1002e96bfc4002001f4b400300801d690007f4802a,
  0x803f5f000488800405f880006211fb6c003c1f822400b208001b1023820803202f33c00480826b6700068c82b801a74401a4671f3c00fc08004930800833004665001604743000120808a4002001eb6c000a4fe618004203bab4002a08046a902b5c080183686d0003608001e70217d4800208009fd5af0a08004083bea90003a8805a0802ce90054cc835604e65801601c56d8001e02d834000c0802f570010148012080028107f080806244893400280801247004ee4801e0802e39000b1080980801c4f034300803c08016b501e2f8804017a9d800180801763038e988006070f8c002c0d93e4002a040a6000ca08007d300384c83a40881ca700013c8024080db3b0005b4801e0802b4b04f4c0802a0521ec001e080022d0076f0802e65bb6c00920803b71063610810e037ef4000a080049d035580803c0800be1012bb88044192b80012a,
  0x2e7d200030080047f011f8080581253100036080003b26bee4805608149a500015880e2080044506873c8026080fa7b001228802e080032900ff54801e086cb7b000090805a080006108000b305e1ad00ba2c3568007e82e72c008608006df34c5a082e808003b30a15f080541cb818001c375ff000127bc50400fc08bffe700003c801e13279800800802c870850b880183650c8004207306c0016080b6290002588018080016f080024b00c0d9003c08014450014d0819a0801a23185f8c82b2099628001803da080072060e24004c08016a90035948072080771d00040880840d026000240800335009b2881b680be6c023a1fb978000c08030290342608008080044f009d7080f008009591a7790801008045af0350d0800e02875c00a6029778005a0800dbd0070a4801a03ea80003467c5a800d404891001de08002d701bbdc80e6080ba2b001ef8801008019810049388020,
  0x10c664006408292550000e4801208002870107b8802603a99400b482c60c006c0800d2d3d541c80821872a8009c046ad0003c0801021188fe880380409480052080750700522c806e08001c10711088012080d745000cbc802803aee4019405089c01c808020c5029144839008000b50ab9f480101b4f5c00062a717000442d38f8002a059ce4013e08015bb1de798800a3e76e4003008018df00b7fc805408011a5014cac80180801159061c5c803e08020650536b080fa082af9700021c80f80809bbd006f64800608077710002c0807c0800089020bf8801e10f40400060df08000260801e2f123dac80ee08004d500cdc8803e080a30100a72c81d42b9cc4031e0801f0f008fd8812c08c702d0000208004080017508002b30248b9005008438490000b8800a17258400063073080024080705700021081dc08001a300bc488018080013d0281d8802e8e1d54003008009d934ba8c8086,
  0x4c15800264424840016378390000c0800cf71581d8809ec1e5e40082080073708008dd002509003008018550039d8812608031b102679c81c808ff2a100002480ea08004634535e884744e1680017a0800a93028c4480145f1a7c009608015d7001b588018080049d0c3dd8804c27c9f00020080078b0693d0800608011d7439834805a080083f00a6d0801808001850cdf4080123411c4004651a1d0002c02c8b800181c32c80010087232500010880d80805aa10073c8803eb13b5c00a2116b78002408012b3225b508052081f3730000e480120800419270c18800c2241f0007a080005316e664815a52f698002a0834e400265124f800e808029ab000b28805046a9a800a8080020908afe88048081d0750004e8829e099621900000c82c608001fdafc1b0801c080109301c54880ae0803a150077ac8030117ce4001a0996b8006613449400b4024e3c0018,
  0x1d3aa800360df0ec005a6b17f8013e07113c01be0800259023390806410273800142fc4e00064266f5800c2080d37500094481c20801981001e70806a08001390315cc802a0e026800f8080988300113880640807eb900171083020800c6106a91c801606b940000e080017500c91c804e3f3368000a1beb2c001e4596780074080add1003310802e080de3d002f4c8018082acc700042c805665c258009604e74c01bc8f8bdc00825add7002a2026aa4001c080337f00b0f480440800827008d34804608006fdc353a08006080253d00dc74809608001c949f2a8808c0800a49003670807e08135a900150480a804636c007e0a1878021c03d9300006080399b00213480640806817002db4804e0c522000142d3f38005a4dcb0400820808fb7000540803e06d5c4000c0800b3f15140c804e08000c104dad080160a5f1a100000c804e,
  0x8000c7080018d0c180100a2080015d00dee4801808001b70f839480540800f0d013c8c80240800aab9a5d7480380813dc9000154801e0800a630d3e508004080074f006df880240801e07075c60804a080119b02099c804c080036d365c04849208049b500069080140801de1014488806c080109300847080788901e000106f86400080080003d04dfc080600822ccf000e8080240804f91005bd880ba07fd14002203108000120b138400325edf9800521000061a5b8bc80560800dab003c288052b4f72c001408434c900005c800619e25000ae03c3f400240800f5b03492480a0080010d012d74801816dae400060801c4b067d10802a080d5ef000ce48032080013d08002650449a9012004881800c00804609021958804008005950310c880502306d80204b0f1d000f00807a05010f90802806d56000620800da305ed8480521ae398005c0800301071bc0804c08022f700b4a8805c0800e3b01e2308058080074b02afc0800c,
  0x2e464000ca1de9400140800bb70043ac8052080c8930002b880b4080059f0095d0800e08003cb0225bc800cbabd140004081dc9b00180c80a4041e0c00f402fd9c04fe1cd0b8000e075bb400107d7f6c0066080dcc700024082f408004811b2d48802c6ed80000781ded30000c4dcf6800962a0e3c004e0b7c70001c06a6f8000e065624001008ed47b00003c802642b1d000a6080e9d700014480140ff3dc00360800d55020d70802e0800b15009324805a08006ad003d80811c929ff8002e08228b900006c800803287c001e02132000120800db7320e24801808039eb00047c80605fc3b4010c083c3fd000054825a0724c0013e051e2400645af72c000208001370a9df88028baaba800020850bc9000134801c080010705742c8020080259f0091f4804c080134f0056ac8032080374900179081f80800cfb00cdc082e0,
  0xce0fd40010cf9c6c009c0859483000054809e080aed1002930800a6d45a4035408006170090fc816e2d27d802fa08054df00054c8042080087115d0e0801e0800fa7145fa480144439e4002a080136d006ab880665479f4000a0800b930023e88074080024b06556080d81f1b30000a490bfc00362000007403e3080140804c4b01b838800c3e0350001805c500000a100004f4cfc44801408073810104cc8012026320003c080477100062880242593a0000c10592800c639e80c0186080628d0038b0807027c090024608018f50c9714820608098290003e88184080076d99e610800e085963b0000a4803c08000ad08000e52ecc7d004208016e10024588006084ed2b0002d4800608011f5024680800a08025131103dc80e60818e4b00212080b4080078b00372880c608015b502072c800c03631c00700ac3a4300000c806c08000b307f74c808a0aa0b8002c0a8f50003022b050000a,
  0x800175029590806434e79800c25c52040268080bf930026ac80260800e270194788144080191500100080dc080a86d0022f881fa69a81c011a08025cf02b52080160d2324002408edf4009c08005db2c556c806008063170166d480080829e9700007c806608038d7044098801801a5e8011208000f1013b24801808b534b0000848066a83f780092081224d00035c80040832bd90000cc800808015f700131c803401b39c00da253930005808001992785808186080456100201c83f2080013d1a8790800c08079af008648803c0801f910016008028080218503a170801e0827ac30002dc800c08013910cb484805a04f54801b80c8138006c1335200010019ec0006e0800eb900971c80ba080064131b6d0804e0807a65000224801e0ac00ef000008807008001e71183f8806008147c700025880aa08004ff044b24805a08034550570d0801c08013f3181338807808007db01a8f8802a0800d87026bec805c080125301b55c803c,
  0x1b474003e08003ad0d27d081b0272c3001f2084e1af0000648474395ecc00a20800647033500801e0b254c007008000c70266ac8032086ebc1000080801c02c9b8003c5b55d000063ec87400240800481291c3c80781f2a74001808029a704a034800c08d26e900003c808c080236300fe7480d608008e1001c8080080eb610003a080009d022efc800c09204c006c08002a5080030101c5fd02880820f6b00054c8150086feed000174807e080271701d6a0801814e7d0001a080371b000bcc8028c77ff40020080455300b4ac812a7c30f80066080031d08004cf007dad003004a0c4003e0994f000d80232c000f6080642b026924803008000e50a8dfc802a86866000a61b489c01b008016ed0de7d48006b4d0c8005408000610e58c080200800581028a8080060800199011a1c800c0800493278434808408003050baa3480220800139028fb0802408003b304795880740800a2100e0608078,
  0x800a9704dfc48120080016110460480fe06c418013e7ae04c00280803b45001c8c803c0e8344001a0816d3f0000b080280803f5f0256808018640dd000020806731000814801e08477770000708018080368f000760804008c8e00050080566b0086c0803a08001b1059754806608123dd001380803c19e3d8003c0b7d5000060801d7105267480240803d6f01b17481146f686400bc059284001008001c907710c803808099470086ec813e08004cd013550847e038bd400662762580018081eb15000588805634bdf40016080824f00204080780801d7d01e1508066080099b004554803808001cf17c8ac80780805b1902a4cc80a0080610900623480900800665008d6c80380801d87005b54800408002d70051fc80142d658c00300802b4b0081a4801c0803dbb0008ac800c06009c0020100001108000839c04ad001008076330006cc80a20a0dd000b608198eb0000c480100800061080007104511500261297a80046,
  0x8b0d60001008000ef1e2280803608006df56379c800215f41000220800a7fcf693c805a0800d3d00415880aa0800823004444805a187d90000408001a50265f8801e02198400380cc34c00340ae024001258cad0000e080c6a9003d3480340800445afcd4c80ae02e17002a808040db0025a0818001ade001d244c304003e0808333000280802808012c10f8f70815e130eac025208020770d08708102080aca9000394801627be20004a3fca24001608007c914fbe08018087f0bd000150800608ae9eb00003c800c0800bc3008ab480780806e9300a9bc80a2081f7db000b888036080244300138c803608004a30469808008080089b001f9080040800b2d062268800e0801ca3004654802e08007450037b08060080d8a10004b080260804be90004848004080014b080046902c16d0020081c8af001db48024080096b2ca0c480d20801e95003f70864070edb000d402b9b8002804a8380030080472f001c98802a,
  0x9f09cc0062080006104664080482f15f000060c674c000c0800d3d0e4674807006d104009808035990007fc83163ff8d00042386ae4002c08004ff015bd480f60ec6a80012080043f00356c804808005930beba4808e080107b05bc68804211c10c003c1319f400140801dd70bb0f480220807735000510805a0844a9100045c80260800b8926fe30825808004eb008de080fa0803e6502718c80a2080058f004a58801408016cf005bc0803a08006532400cc806c080109d00135c80b6080047f022ee8809a093ec4000622e408000e081234100022480580808d0d0007148038182ecc0006080ac61000e80807208003fb1046b4808808002bd13e57c802604b1c006cc058e8800100800463003df8802008010fd000f288004085639b0000c08042080147100146480b608096a1000650800608c47d700002c80de01c1d800640804a0f02364080cc0210d8000845aa08003008000bf018c68800c,
  0x80c7d5003f28803c08000ef0800761014471002408027b3000c088054080fd99000620804c1033f800300829f990009788038080071f017708809c02f080036608014a103e2248066080009508001b105ca690060082abff000278800a080ed3d0002f48096081825f0001c8802a08009e3200ea4800e1085780064080004f09d650804a08040610313fc80480802db3000adc80a00800053080012504b30d007808a02f100003c806861f8d4003a080006b080010799d9090006332f94009608136db0002a080180801bc5017670811408006df12cf48800c08001c906ba3081340800071080084102798901b408002b30118208398080d98100071080245da4f800a28f9b4c000a2b39b0001e64ad24001213d2b000860817c5d000a9c801008a122d00003c800259674000063f4354004808009050f1ff48048374d2c003008001f7007634801808450c0010080227f00459c808408020270d170c80c0080003504e3b4809e080055711c26081ba032d2401d4,
  0x3cf33400300800ae7004a6c809c0807ea7005264805a88ab60007c080025f14c388807497e2000018084e001000250803c0808405000b08800676bff40006080221b0053c08022020d6c005a0800de70068b880e0619318000a0802e3f0006fc8092d3e9d000400801e6d034a1081260804e1700036c809e5cb1d8001e080092b0384dc8054080af090012bc8072077780019008010252530e084280802987000a10800ab4f4bc00260803feb007210801c09d7c6d000018800c080314300f1e080320800119080015d1137bd00ca096228003812d4d80046095303b0000248128080094f04787c804c13923c000c044b5c00421bc3780020080127d0021988154080003512de00803c0802da1004d58806e0800e7d135524803c08001e7029e3c80700827bbf0001ec801a04922000060812c2f000b9c80781677d4003a0800269080033d01071100c008006c5002130804409d52800ee08001a300a26c82a2,
  0x800d79687cc0804a0806dcf002374801e08f2803000010802208070c7006c5480ec08059db0214f4804e0f1f58027408001d3015810800208052610033ac800a0807295018a688002089685900007c801c0800e2f00b30480082615ec0072c67fb8001e2597cc005402125c002e08005db01b6d880560808065004b64801c15dddc001408002e717d094807e352ac0003c38ac58001c08c63b5000090805008003056af39080a0dad5d00026080158f066fbc801c27417c003e0812e8700091080a8327fe00082080035b00a89c809c0200c400c6031ab800023e5c6c001229b2d000120804505027d9480160800a61a13b208024081262b0000d8801e0801df5003b64811408090070002ac807408010733210048154031d1c0504c333240102080025714be48801208000490b54648020082e84100055c80480818c230004dc803c9c2e9c0022080038f039d08801a08041bd007c848024,
  0x80c8b70023648158020a74004208cba53000028800c3e33b00046081495f0008dc80fc080fc430000fc8054081511300044480d2080332f00afe0802c031838002a0804c01000a94801801f364002a08002f508005cf00b3b100280801ec10302a0803e08007ed3c8344801e41c6a800a61127ac00e008056d50190c4806c0801a03000974803a0803f79001b90803687eb4400603c3fcc00660801085103038805008003b9013da8808e16497c04341db534035852f0ec002c08002090201bc8010080aa8100aa94801a0f59d8006408019970068108012080146f0816fc8036080072711160080320804d2f002c2c8012097b3270000288016090e7c009230f7b80112080123702c78480060b3688001a08e1cc0006080095f00458880660801f75001814800a0802b97001d28803201d40400960837c0700009880480ae3895000008801e6ab334004c0806e770008ac80361e2208045c,
  0xcf0bd405f808001cf00a2b4800c6aaff4001208001df0d930880200802983001ec880ae050414006a0a66080054030f3000062040cc000802663c00400801633021abc814a080280d002dc08002063d3400186a862c003c08001fd013c34800c75aabc003626d110005a08b25c002409d2f85000014800408961c00261c8bc0004c072ac801a0080026b06de08856208002f9080033b00bdb5004e081cb71000bb880680855f6d00005880180800611002a38801008048cd00fee88074085ab8300028080400800dbd00e700800e0802867001e4c80184f7474000a2ac12000383196d000a6427e9c001402408c000a3d34280024080005341ad2080020811bf10020a4804208046c7014c78818a080222100135c8060080490300069c8020c5b35400185c35cc00280cbc4c004a0805d050080308052041dfc004808006830075248300,
  0x800185080027700dbc1000c08002cfca0e1880f808020290059a8807c06bac0000c7de8780032080148d14f68c804205f8c0003c14f16800840800191327d4080c00528400024080064706137880040802d070791108006c5969400260800dd34f817880280801093003ac8802a6b2074006c082d0e900027c80a20803aeb005208855e0818ee900009c810808005150093548066080071300d5c0803e08020110ba58c801007d61c001478a69c0006a491500024135f88014a09f29970000148030080016f00fd4c805e0800943b3848881100bc0c8012cbdad00001c52c3c8000c02595000060d3d4c007a914630001c08001cf080023b021319001e08020fb000834805a089fb51000078803003a8d800600800397004938802c05d49000240807c73001aa8804c0737d0002a0802429005d54803e08002d7080065500ab21006a08001f30159b4802006130c00ac123d2c01a0,
  0x8032ed00a3e0801e08169330007d4802048623c0034080b875000804800c80ca9c003035fdb40042080022d00b1c080aa4b27640004080158300216c806e2372c80060083f283000038811e0801087000e7c80da26f038027607621c05c408058ab0026e480040800a7b003a8c802405da74001802210400020800805c03020801858e2f000700800b47010ef08036c32dfc001467efa400420800607009d588004080438d0005d080423084b4002a2491c8000c0807441000240802624ac54005808000f1a758b480500805d310055b4800a05979000261f92dc006624b968005e0801ad70b7a1480720802fc3056178802008006f7489608806402823000e08443d000fa0801f0f0024b481b20801faf009c8880e8080013d02ed8881440e3e20021604929c0176080275f000a18800cc171700004080030106c3d8801413318000a0,
  0x800aab009144802a080021d015ae08018469350002c080296508cc7880600800095037c88809a04d7e4000cd4c8bc00780820575000f3c8396080139f002af0805c4a76580022042444004e096bc8300001880320931dc004ca90fa4020a080410b01498880bc2ab1500042080cb990004e4804c080007105b2fc802c30c97c007e0800e950204e080ae72178c007208009f5035360802227f99c002a091becd00001880128ab4e401b601a748001849a8380038080064d006518804e89fb1c003612cfb00034080046308007090039490080620738022e0869bb100015483704e38c400300800e6b03abfc82c63a478000161b3b7c0030080889100603c801a9224c00022080587300072c80200836a030002e4804e080059908cb608186050d8c00520200d0003c08e878003e3edbbc00122b97d8001652c4940006,
  0x88c0a400180804fa90003248050080179b0053a480a20800ffb0341a8821a0800581067af480200802a4f003cbc80060803c0d0008988046080b74002008009fdbec96c8016080049d1bcb10807e080788b00dd7c8002080ada5000b50803a0802ce902135480026c56f80006084512100004c807c03203400bc0800dab035da48136064410021e03aa8c000c05dd3c00040adacc004205391000080800d8d0375e0801c0800d3f00151880d20de2c404e20800517060a4080300585a0002808000b5021b70802a0b115c00141ac14c0094080ed5900063c803c0803d7901542c80020334f000401c0cb0001220537400021929e80004091d40002011800000460e45ac007a0879cf9000080811e027324007488a30c005801ed440014031d8c011a069b3000b2080269b0038c480560800761006c408034080004708004490371b90012,
  0x53d8d8001208152bf0001848144080029508003010092450094711b64006c1000011586194800e080d58b000590802a0800af300492480060ab770000a08005fb00adac8008080079f00d0e480ae2cd2f000120804297000e9c805208000e90a2228804207242c00920800509080055d007b81013e08690fd00004482d6173ca800a20801229000d0c8028080118308c06480660f7758003c0800fd100a08081fa0200fc02760800d3d00f8e08052191ff40014180001d435f1c80520811603000bd0803c0802cad003b28802408002e3025e30801e02cba4000601cde80018081106b0011e88042489e1c000894567c000a17f6d0006e0804a03000e8c804cd4d95400b008013eb07dd7c806023dbec008203af98005408000c508001f30509710128a9e5c00220064080011601df2c00303048dc001887c17c002808886eb0000fc8042080b7050004b0800e08029e90173bc834c,
  0x5de9800d0080113900316880140809d550005308292153d44023c593f84004808010bb003f44800a2b68f000180800089080059503948100020801a11042bbc80941eb90400d8055e0c00900858c6300018c81ce080157d1fe258804408000ad0800185047ce100c060c16000400824ac3000660801808002f92f3c10803813e640003c08006d3bdea38801089a3780014080011904880080d2080999b004b1482be095ae00006cf193400225d62700116080247d01732c80dc0801da502781c8012079698002ada5764035a1b70800114401c88006c08001b14f608080064e64440032080396b005590800a71adec002c251d34005a6ec2f00070081c06d00021080121becdc0042080279d0006d8801408ac40000c0801d3f00f848801219e04400280a0164008608001190800167028a090010da59380204232980002c08002699a49788048,
  0xb323c002208004492dff4880de08001c100fc0c802408002d7006edc809608004450903a8800c0805f350195c08060080002b535f808024080004908000530d77d900261d3f740042080169f025c1882da09944ad00000c821239ca9000820800053080014b0c98f50354107214005a0692d0000208000e913cf248016080009d080018501ec01006c080248500889880021216ac0024080ad530004c480360800ec3005c9080121800007cb1c8c800c04f06c00580514bc000208002e70120808036084c97f0000348016db6258000e086c7bb0000a4802e08092d50013b080201f6ed0001008348170002708140465590009a0805e0d014ff483da082503700030883e401fba0004c028758001408034c9012020805e08024dd004f5c80064c56a8001e04b92400187e393c0014080169702cdec804010f08c005a09c5d0001a080dcc7003464800619b9500040080006708000e3058d71002c1b8d580060,
  0x68d224005408016d908658480fa080047f046c50805608003d1020b0c81a27dbc8000c801efb00010080063d00d53080ec3cc2380004080074b003630804408003ad08003cb0145a90010080189b001488801e112b6c002a08002830090d8c014022150009002a2f0001297ebb4005a081bae7000628801e36d2040034b10d74009e0800049046888c0a00934d65000018832c8a5e6000400800c731b78608018080b03f000b108084080cd1f000a9880441028200052180000ba4d0fc8008083b94100007c823a080085944786882083021d8016a0810c4f00179c80420800313080046300d9d10082080042700f56480960807087003a20800e09c26c00361154a8002a080102b0446248012d08a600046080028300b76c8066080663100043880081d943800043ac3500060b4bd9000ba3f0f3c001a0802ea307ed88802808008e900f618804407aed0006603d874006c,
  0xf292400720800a6f016298803409f06000200555e0002a20db0c002808a668d00002480120733080140080040f00b558800a0969b4300000c80480802f05003894821c080059f00ce3480a408581930000748018080061f0101fc80300808447003fac804e599a3800060806a4b0041d4822c0800eb905535c849e080d991000108803c0807bf10017108026081476500229c8034584fdc00500249f4001e08018eb018fe0801e0810127005d1c8024c26af40040344eec00240801e0100276c800e08002f549574880ba080eaeb00025c800a08003d71064d081aa08069c5000504810a08277250000c8801cb804d00078080040f00a260801ac989a4001808002c529bbc480600800f7f002f3c801c3211ec008a08004c79cb2b08090080496900051080740b385800300800d1f001c78827a080013708005f301a9c502d208b1191000070803008086e90001d0801608000710800577023365007e08027ef008d1880022198fc006c,
  0xb33cf800ac08000a30ba090804e080028108003fb0105fd000e08028ed00063880100805f11000c4880c208443c01fe0800f67016e08848a0ad8d40032080150500218080040445f800600803aa50554b88090080ded700346880f237bf2c000c09f0dc001c4df88c0050080dff3000a6481084b33c4002808009c72f114480120800d8b51f840801e0808da70014c48008080008308002c5024005001e08084a90001b880820800419010a04812208066d1012f708084116e880136071c04000616d0d00048080001f1c3fe080e008006ad01bd6080220814d73002a0c802a0837883000078804408273e30000808010080161915366080500b3e400036080463903290c80101f2d5c003c45945c037e08003f50444c081ce300000399bd44808a0800b2d1c8690806008000a701dc70801408007cd068638802204ad24009208083e9001640808a08004e1265ccc8024080025f071e64801606772800805131580006,
  0xa58c0000a3e4cfc0072aa965800060802a1d057c9c80680800eb9005b9c809a080001d132dc8c2be04dea4006c080d5f50002f4801a3f6730005408000a70b7988816e08076330006ac81500800c0b008fd4800404eb7c00721369e000541dffe800b673acb4009a080023304c18880ea876714000808008db02df14809a080038b0069c08050091e15900002080120801607278644805a080c83f0001788052080247905439c8092080ff85000500819c04e3d801ec080028d10101081da080e35700015c807e08000b311754080600803e87001680800808001d30532908054c47a88001e0807d3f000394805858b81c000e17dbc0003c087d9d7000038807c081930005a0de6b4019202ce98000e1beb540018083eec30000748078080275f00142c801827e7bc002a08010fd00c9e880060809cbb00062c800a06079800200a75e800b20802e19002ae48026,
  0xd72cc800503eb8e8001e3c3cc4002a0a9cd43000008801808023a710f238805456c560004e3916c40022080392f03d2008030020ca0004208003e501e35480a4a9b784001e04a4680028552ac800060656c4010a0801471003f68804008001f71ffe1880180800e71004c38815e5682bc01c0080c7e10058d482000800515106f5481720800209472ab880064587fc000c0802e1f06057c801e0b2db8002c0800089080014b019de1000401cc98006e0f7cac0250081cd1100012c80300801115011874800c0874ec00500a76fc0096093f099000028801211ec6c0006224698000608015f701b4cc805a1bf5f8003c08015c5001c70810c03d1b800b65b54640016080452b0411c080320800293080040900569d00b217ee18001208010511b00cc81925322300050785a50005a7d62ac001e080143303a52080b4080013705e268803c,
  0x57f500002e080013d0a8864800208019990bd2e08004080033d00ac68807408000890464b080767c6bb401640375c400e217743800320816ee3000fdc815411fb5c0116080158f00dd0080cc0825c63000a1880a8caf738017a09a6fc016025fb0c009e01c71800480ae9e8001c080232700396080360800757132e3480c00800eed04908c80800800b6509e29c804c07e264005a48fe880036080009d0d94ac8030080089f004c2c801e08002e300c12080620fa0e400f4080d98100011483440808bd9004724800608001670132a08006028474000c08511250000ec8046080228500129080020810b61000724801c0af2b4004206303000ba0801d4b00867c807208007f7003ac8820403f270026608025010022948124180000708000674df1fd006e08005c901d060803601a594005808000f100ed3c801a6296500046049f7400060808e79000588804e63eea4005a,
  0x801b471b7510802808009fdda91c0802008063eb000e008364210e5801bc08003050408c080720803b9f02d054806e053e00001e0ce44400060cc5c8004208004ff00b3ec807050b854000c080f0170062dc8008081270d00068c800608de4e1000020804880fc50002808000c508002ef0648c1004852eb1000bc08004c1b21768800c021ce000060c3efc002408015250b4fa48042080acbd0042b8806c04cc30001863b9c0000c06503800220801faf00180c81920800fa13195c0813801e63000384effa00006783d9400649b31fc002608015290430c0808208085870140c482c442d1dc02dc6a320c000c0805a9500a50c804a830710002a08029bf0017fc80a80b50ac00246fbdbc004e01e428002a0f4abc0006080abc50005c8800c08dce41000010802401c53800780809a1b001528801008015f7069888808c8832200030,
  0x8002ef00b20c807008001f300849c803808002a108f524800a8caf48001a080003d08000ef8ff86d00587eaa94003008108c7000dd4801e080138b0145c8800808000e508005c9010d1900280800cb9003768801e124e8400180a0374000c0bb2cc004a02ca50001015b5b0002403b448008c08003050ac67080b20274a400740803ba506cfc4830041f9fc0016080004767e2e882c60800281c80c1480f6080114501766081f24b0d3c002809735c003c08005bf05b61480064761d8004e1fe9cc002408735400682dc62c004e5fe768006c08ed3ef0000408004080035900f228807e09a9bc000e0804261000ee0801c0800ae5030318800c089b88b000090803c08000e50301f8807e08046cf01599c810a080b639000bf880040c75c0002a08087cb005b2c800e080c1bd00a1b0802e0800133ac2e34808401eb6401fa08006fb08006880de0800be900ba2c805e08000171299008038,
  0x800305080044300a0b9007c0800eed1373d080380907aeb00002083c01359a000d60a12ad100000c8024080b8af000684801208011ab008a788044080431f00410080a0080004f080052906fcc1000e19f0fc00940801f8500768c801260097800440800bdd5cc77080f40dc27800b0236ee8002e8e06ec01343dbfd400de080139d004bf881f2080118301d6bc8064080553d00168c803008008710023dc849a08023bf01f5588130082b111000918801e080036d11c28c800c080a6c1001f44804e080050b0043c8804849255800300800137080026501e5e90024036e40001a08584690002fc800608002bd089300802a033ee40024441f0401300800133018d2c80061e670800060f52a400180800a3900e2bc802034e964004e0802467006ce080161d69c400bc2068b400fc0804c0d000bcc84140f5ecc03c6080594b0007308012355e34007039a7c4001e30db300014080091d8abc68801e,
  0x80006706331880780592f8000809e188001e08062d700580c80040803775001074800605cd78001e080110501a96480300236340006577140000608017f52634b48002080081501ae70803408015c10098e8806c0800fd90979b080d20800f25014ae48188ba5b7c00960dbad0052c0800b7b004248800e0800517041824805203c978001a0807bc70067fc802a0b52b0002e080021d00b0dc8002a0465000660801499009e2480060800119188068801e099dbfd00001c80100a5594001e080460001e08127bb002d848012029640001e0800665341484802a0805d5b0007b0809c08004e1006c48801e08000a7283df480b611ef3000600800e951dc230816247e4fc012c080685900073c80587d0d84001e110058000808013af001f78803c190880000a32b6d4001e0800199092910809c0824d750000a881400938d80064081002d0003f08006080483102f1fc800e,
  0x8000bf0800257080f710032249d8400b8081439f00039c809c080a0f300477c801e08019510152e8803e081bb5d00019c805a0801ac90011688024b9f750010e080014bba1bdc80220807d750002708050080e3750001f080100801591000ed080d808017e12549408180084920700024086140803f37000ad8804e0bd06400462d5d30004e05427c001208000df02073080201000095123e50800408ba83f000048802c4ec97000a2080703301df9c800a080aed1000168803c08011692952c0800c0809bcb000318808001b238003068a418003408010b103606080204e8620005808198bf0000f0802a08027ef01788c805c11dc8c001e0803ea100051880126d9ba400ca081a0990005d0806e0c7f54000a08003b319bd80801e080484700180c80aa0800f0b0026f0801c08004fd00b328809208405c500013c866c0914e400062564500022206ba40050113984018608378cd000040821008000bf0be0a08034,
  0x815bbd00088880140800d0f1fa8a0800c492cb8000a08006d3011154808ac10fe000140800f9500182880340801981156f9080803ff790010c080c65900025883c2082d27d0000c4800a080ddcf001f20801e08002cf00a344803c18846c0074084e7bb0000bc809a0f8d30004e080092f0c8ab48354083d12900018c808a0800fb5006e28803e267c34004806c554004e0807a7d00125080162d6594004e08003b90048d880140802063003260802a0caaf23000004800a3492a8001a0306ec00b408005f319a294801c08001e708004c701473d002a0393f00002080056500346480120555c80064afa0a000e008038c90476208054080017f01feb88018ba1bc8001202e57c00040804613001e0c80380800cf109cfa4801e0800cc702ebd083a2080035518c1e48054438bfc026a08029ab00d3f080282c14200006084db69000084802c092aa0b00002c80160801afb0016b08014297478004c,
  0x1ab8e002a401d89800180803143012e2880c208005ad026ccc80ee0800f0b00ca088018658de8004e08002ab17dabc80144dd844002a08004632d470080180801d1b0713508028080002f136680800608259d3000aa48024066d8c008003d2c4000413d58c000808002cf00d804801e08097cd0002a880480a07d8015a02c51400c20790f0002412eee8000c08d1275000050839616cc8402dc2d7f6c00ac08000171b258cc06e0800bcb04f1a880245f617000be082580700015c80360695b800063a3cec0068106994002404ee2c008e4dd168004e084987d00006c8042080034727f07880cc0800c91002010802c0808baf00f9088006023b6c004c0800eef0105b4800e0800dfd02b678805408004810047b0803a08000e50371f4800c0d950c00120e5b0000260807e55002d34801825387c006a080295d06c330802c08206510002988028,
  0x22c0fc003c1559ec001c080157d085434808401a574001208009ef008e508060080059f0067b080600e9970007e02f094013a6d44a0018408001c1036eb8808a080341b01b6848048081483100063c83980f87ec00e8d4eecc0014080bf710002b4809a0931c800320801e13054f1c802a080e39f002120807808000bf415910803a5728d40020081967b00026c80ee5230e000b608080d7000e9c803608009d90de0e880585f1168010e0802903000da48084030f540090080cde7004104801a080ace7002420801e06c58c0006097435b000028801e03f9bc005e08035bf000f608038067250005832ebc0002a0800293080075100ac45000e082c52d00007080180816b1f000860808815bc7004d40a3cc8004a08010030085c4801c080083f0b13fc8026038270003008000f108003ad023711000a04c41c0056080634f000770801001b99000260fdf0400d2,
  0xc23ad4002a080005308000ef770421003a08011690522848048080c18b003cb4800e080029304ef80801e080e43b00650c800a061050000e0800e4b0017248028084172500036c807a0806e3b00163080780c6ca0002208002590800265013c4500080800dc70022e4800a0896b990000d880201b6c580004080b28b003c3080ae0873eb900008480ba3f56a0006003b5200074080314b0098a8803c2a634000181c3ff0009402a6d8003e080b03f0003bc8288080a7fb00218c85c4086de9100002c801e08ded80082084dbdf000144803e082e25b000a78803a09c03ff00000c80068249b800240800e3505d570801204d67c003228ba78000a0824c4f0000cc801a050680008a01cbd400287d01b4002a08010f101978880a8a273380060080085100ed78806608000250b20d4801854138c00060814e130002d0800e080378d001f1c803a7510e000420807ef7000bc48020095aec0018,
  0x809e5f002f208220146fa000063ddebc00920b2df000c608016af00b92c821a0800377016ad080a208223af0002f480c614b86000020800c83001e448166081912d0002d0800808004495e28008034080efe90007f8806203eec400180237ac002a080296502d1108028080001f079200c06808004933bb810800a0809c2f006d8c802c0b5e94008808001af00f48c83260804d05038cd8809a113ed400d408010f115fe8c8258248b3c019808056b1000394804c08001cd2bbe7c80441909cc002417a5bc003408001070800445013fed002a08071d1002bf8804801b2580008080e92d001e98803a080041b128acc801245a7d00020265070000402d798000801d5780052080078d0a05fc8012083756d000630808a086d16300003c800e07f90000540bd5a800720c4264003430f3e40558080120d071d0c81b6083839f0004b0824e1f63dc001c12246c0014,
  0x92e4dc00061067e8001a080e18300085c802a0e3de0005208011a725e264806e080f223001a208040080096b008ee080602f2e60002403e05800120816f9f00011480f284c83000de08006115cfc3c813e080ed2f00192883f60800ab509a79c806c06043400280801025010d64801a08043e701f4908016080008908006fb0220ed003c081b6d3000294802c01e79c003a05efe0001a0801a2d00151480a608000d308000df01c92100423f2a3c0054100004361b24c80060802db50046c8801e08000e5449e2c801880ad1400c822a6a4002e0800265041910802a0827c4001e0808ce3000240809608038dd0011f480960800de7069408813408000a308001cd046781010e0800d5504739c80040a8b94004a088898004604110c003c0803d21005ae4800e0ef5a80052047f34005a08007c3012270805a285d740018080075722808480f20800fa30cfd2880ee0802dc50016d4800208019931fd85880e4,
  0x6262fc001e080f69b000130801e080087102cfa480a808caebb000014801e080099b559858806c0fd0d0009a4382f401ca080010d080023b055b69003a080089f01d2ec811c081a17300009484ce2ca5c0000a18ba0c0008080013308001a30c1f35002808002dd004f74805a0807f5b0055c880120816c990000fc8056080f769005be880040462c000420f852c0134080a805000734817823d9fc00ec06ea4400780801d63027ee480040dea5c000208001851c1290801c08033250020b8803206dfac000c0804a5d000dfc80400352bc00d80801069584ea480180804f0900135c8060871fa403b63b84900234080f2ff004be880ee066654003e08024f50ff3508046503f1c001205ec200014081c187000aa880c601d98400468bbd2000442883c8002e080047f00f174800808021fb019c048156080b10500c1008108051dd0006a387a14001e1297200036,
  0x11239800901000c800120800883020814800c049bb40044071f0c007208129d300191080220832137000414800c08000a35429648036080055d0fa908800608002771f77b4883419e63c000c08064f70027fc80d40377140028080260b024c9c801408006c5003ddc80128c50b80006080307906cfdc807c0833de50001bc80380801393009a948006060028002e08000c5c40914802008004cd01f3ac804203873800060f250c006c10e9a4000c0805449008b0480881b0abc00020c2c98001c0800647003cf080a808009254117e0803e0eaf4c00340b4f0c00020351b8000a0c110400ae05e39801100801ba701fbf88334276b40045e16075c009a0800d010075f080c0089846500003080140a2398d00000880281cc03800360804c0f021d1480060802a5f02f52080540940899000018800e0befdb5000004800a0fb3e8001a08000290b89048054,
  0x801619020018805804a1a8001e080157f004c5c80060800f0b00993080de08005b3040f748030080d5310017648038080de5b0005748012080003b0a59e08094472638007a08083b9000a7c82280803761006ac4811808178d500015c80a808e1f0700006c801e0801ee3058c68806008001a502c1a880020803dab000d84803608081c7000f5880100800943034d28804e0356640020080011bb338dc803408008bf0f37bc80200802225028054801808010c151fa6c803605a748001608035bd00ffe4812615c8700014080052905d6288016059b14000c178314008c0902cdd00002c803c1616a402580800a970014cc8028650ae405dc085f3c300008480080471bc0054080184d15a1cc80301111cc002a0801613014b1080180800115017bc0802834ed50006608006bb0068c4803608000f1058b78803804332800180822aed000068800a063384003c0802669000dbc8008183ee400781036c4006a,
  0x82550b00069080180801db70028808030092ee0003c0b3238002a08139c9001314800e044858000a0803dc900282c804839e1e4000858283c00061a3ff8000a080001d08001372cd6cd00f01c7f0400600803f3b058b2480c8080038fbaad7480dc4c13dc00307097f4004208003e50505f88096118314009208011a52735f8801c06c810008c08000fb080069d018c09013c019f80003c080010d17bcf8806e4a8afc001008000fb0905c4803cc50d3c01080800dab12eb8c84160800095a1c048805a08032e90005b4800a23ca30003ca4b3980008c73bf800060800071080009720413d004e022d60001c0365880012080178d2300f4801801aa3c0020083249d00027481e60c3b6801183162a800802a8138004239890c000408007cd0762e4802c03abf4009c080415900118c80520895f8006c300000353e4008066026c640176,
  0x8001330cc718801625b6e40120080015108003550384b500120800139048e58806855dcf8001e080820901442c80520802291057d6880081ba0b8000603fcbc004008104cb0029648098062734009608002c50ae44084d801e57001804f2ab00180094ac3d00003080060800b89004d7c80240801091038cdc805008049b5010744802e026ac0000e080dd87004a5c803608002cf00c838800c0f65e000180206f000400926805000030801a08059ed00677c801c01b2dc004208005ad013680802a080008b162a74801201e3d800480805bb10007f8803e1669840006082801f0001108054080538f00942880e20807a7d0004bc802c08034130008bc806c13a16403000812fe5000e5480f01b456401380802f27001c34812c08028d900080c8304085f58b0000548044081e83b001054802808004cf00d8cc801e89c5b00044080026900668880240804b8501f240801808001df7307b080340801807002238803c,
  0x80327b0008308010062850001817f5e000f208005994630ac80300c53a400421a2858000a408cfc00240802fd10877bc80a2515b6800aa080de290063bc8064087553900002483ea080a135009eb8800e14a16c00060624a000420828c9f0003d4801c0580a40068080029304caec81b6049868017e58c4f4015c08002bd1947cc80147768fc00a008bccc500003c80120b9d78002c955b70001c08007ed048a08806206112c000ad4dc000048080d4810055508012a05ef40042088afa30000a880620845bbd00016c81b608b559100002880166b8cec006e0801c2712775081fc080038bbfcfe8819a08000c71889548030080092555d6bc807817a42400360294380028d45728004208001cd33b7cc80240a6efb500000c84165965a0001e080275f00d9948028080009501a8ec800c1754640006035df0000c08d3c450000788050,
  0x8c58cc0024247044002a080098f00589880440911167000020802e08647db00008480b41a2a04001a1bf1e8006408000e508002410fa321002008004d513d1a0804c05abe80086080448302c7dc803008015bb00ec2c80042ce5e400aa080061700b000804208020a1000b2c805474518c0012080069d0045d0810c080c18100025882520880d404a0080041908007db005205004608000e5097db88002080762d00526c800a080009702ed10808c01d588001c11b14000020802197045a4c80188299dc009c080157f0015f4801e7cd0f80028087d6c3000168803c8aac50009e7c1ad400240803c5b000c348024082e68d0007e48090031954007e1a4ed8000a6924cc000c04f7940048155bd40080082034017808001eb01bcb480982bc3ac023809cc6c013a632218001ca8e0d000140806a9100f118801608003a1026ab4802006c9dc0036,
  0x810631000d988048080022d031ae8806c080052f008ac0804408000e502be68809608003b31238d4808e08152bf0000f0804e0803d1f0049a4836c08b72e9000054801a6662c8007c3ba270010a080077302bc64803403732c00060809007001cc880200803cdd000b18808a0666c400100808f9f0005c480120803b2d04503080262c74dc00542cc47c000a08014450066d8803008619a5000288801445c6a00066080024b026314805e080058f67aa7880140800cb3003670800c18deb8006c084cd5300008080840800ceb39497881e4047d300026224e4c00067ee01800041fb510002a080d9ff004e54809081420c021208003f500c44884ba080d2a7000bdc805a0800d03003270807404b598004008005db016998801a083e44300038c80366a4ab8004651d3ec00c0080008b049c1480120e51b8004a081e9c7000d3c80103fd41c003c05415c0020080afa300c2ec8034,
  0xc33ff700000481e6157808000c0800b5d001e50801601da54001e080044f01e048803c65637000420802527015b4c804208005cf197a18801e08010030054cc80420d3d8800300800061035178802408007790ccea0818c04b7080278080177b030338800a080775f0013d4806c01da9c00480800b9b083d84800c080760f00627c801a01b8f0005a610e7c00ac28694400f20803ffd04d06082801184a000140803df3001c18800608cd897000014801e147e90003008098e300a8b0800c086a055000028802a0e060c00641dca3c001e0801849048ae0802a0800025080002f133105003601d76000fe6ed38c01b608005150af438802808018d1030e5880de0800083080032b0678b500aa080031304b238803a16e57c00fe1e1ee803840803b39001120800a08bb24004ec0aa70000c0808fd5003dc8802ca87700000a03e55c004808001bb00c60c80322de2180028,
  0x80119b0450288016081e5950000cc80cc024e7c000205a5f000580800257027a8080b4080873500082880421ed77c00069846a80030080155f00cb88801445ad000082037194003e081c3b5000280801e4f45fc000c26ea5c000c337ccc00040800b57018f5480602c47a400da3c48b803d0080b05300c6a8809808073e7019e88801c15e850004ad08b5400160800e75237a50800e01c514004c091d0400240801591006edc800e0800ed50268488054080122305ccf08004082ada3000a0880020808dd9004eec80a60318a801ee9bcfd40112c8a018007a08005cf0848b48106471d680020a032f8038ad77ecc00280469ec006c08001330445a4804208356e9000108805608021c1006dc4803c08000fb0d869480d62428f80012080563f014124809208016ed000d6080600bf5a000460806ef9000ccc80381df3bc0048,
  0x8182ed0002888092081021700127480760807fed00247880380b8778000a0836a6300017480067acf28003c60dd4000320800dc7001754800a08000fb05cda880540821ca700036082720bfe9c005e16578003a40800823001ce8810854a7d80220080029308004cd012f19000c08000a3031a10801208006ad006e4c8014080167501a29c802208000ad2ae940802a0a91b8100000c80120800377005bc880740297e000340800a1fdb3fa8804e08568f700024c80060800f0d00eeb0803c0800c2f09f34880120806ae701bbf480420800b6f074eb08020080ac63000230803003a630002ed6137c0038082a1990001cc80040d1db4004a0801f9900ea988024032120003a080175d0160148014044024007804119400f008314db00005c80be081be803ae080011514b23c828855d25c0014080064d01ddd4806a08000ef08001f31181d1005a01f13400920868e150001e88072037f9c0060080146f00394c804e,
  0xa7ce0001205ad9c007e058f40003c080eed5001c188024080006d066c80812605a7dc01ce0570080166089ce3f000024808408005ab00576c802c59dc340012080157f0732c8804808150a70000b8803a0802803011c7c804211b740003c080015157e8c88002355afc00041cce5400060808dc5001d10804e08013690024fc802a33dec00066080e34d00222c80620205d00040c519f00008080055d30346080e2080bd350012b480a40d61440114081294700166480b495f7dc01f80a078c042a246cc0007e084b539000084801808000ef01f8b48048080015bd60f748036481e18002c08005cb006dc08034080035b0079688036080161300a044807882f95c0092053818001e08029c3000c948064080330702556c80500419ec002857975c001e0e4228000893c398002e2a4d94004e085640d0001208008080017f078af0801c,
  0x3d2e980138080042d04af7880c408000ef016080806605becc009e0800329531e988004061b30004a03a72400168bcb30000205ce84004c081e6d90013bc80425688900042080470f006cfc800c0493ec002009b1ffd00001c801c69063c001e0808cab0027c0803808032b30007108046c4b27c00482067b4006c080404302412c8018080015108003df019be50224027e5c00526252c00024080077911e278826408001df08001e708ff710036080016f34815c80aa080156b00c1d0803c081ecbf000128813e080980b00028480662867900028080015108002d701326100080800fb5001ed080b2080348b001eb48030b8fc44000208014b130d478803a0834df90007d480366d5708002a45a9ec00c2080031d013bd080481165c000900801c4f001de0807601e84c000208000c508001a302edf1010208008c30043fc80280807ba1005afc82ae0816d2900040080880829f6500021080680803ec500aae08060,
  0x801091511378806c080e09f0001c0801008004bd01ae208080080c577002ba08070090e40001881fbd0001e08009c7003bdc800c03744c00121b2148003eba3434009408001f701346482cc0800b0300cf64806a08002d7080032b0223f9023a10b8dc00620800c3100c65080720805f5700335c80a801b36400f408002098be6cc806008b573500003c8050034e7c0012080050301dd10800a08116e7000b34801e080003d080016f079921010810000971c2210801a20f2fc005e16bae000600801d9f002a60801a080205f0010fc807810d38c0012080625f00137881e60bcb54058608000256c6000808012c500002201cdc40044080202d001774806c037424006408002511dffc4801207191000061347cc003c0800a1f4415ac801e33c3f0003608112b10008dc8020080908500a514800c081b4f70000a480420852ed9000298804c01bc30006001c2f000b49bf2f80098,
  0x946c4000c057074001208037f700271080c00801ba7007e708088b8a040001404cf48010808020a1001bc8804c08043f900411080661cdf7c013a0806b5f00043082accb6708002a082dfc03d805915c00780804d290007dc803a081b415000150801201b68400364e82e0001203c1d4003c0804cf1002b2c804e100003b5f12e8804e08062090110c4800e0806c5500623080101f9110000c080240b00df98800c08001cd0e07608012082c4190001a4800c08002a50080c4801a080289f0512b080180800097033100808808011e7016dd0803c0803bb7007ed8806803c6e801020809e8f00bc5c83ba3bc5d0002e080013d44c334800808025f9002834804c080025145ae3c804e0800515119af0801a0325cc007e080664d0007a081de1b3c3c000c08001b1021f54804e07eb70012270b6bc000a8bf3c8000c054a80004208129c7001d4c8030080336b00054c8002,
  0x27d24006a0806d7b0008e880020b0bf4015008006ad00815c82080800cbb00212485240928ac003a08008c3006fd88002afa6d400b2080002f080003b1009810048087570003806ec80004e0805d67001384804c080dcf9001ca4801a73953800220804357009e4c804a0800f6b003ec0804802a710003c03bc18000a38780400a8080f8dd000144807208007090139b0801e06b694000808030cb005c448076039888000e080010702a1c4804e100003d04510080180819dff00079080040800119031db880a406fe8000580951f0000e08011a10026448096080114500801880ee05486401b60800aa900564083bac9d7c402f608209c30000e080300828213000c80800408072b3001398800e0800dff0019ac803c0800b5125447480100ba4bc004e08016bd02f08880240a2de0001e0572f400500620bc000c08299c00a0390ef4004e0dbed00002,
  0x807eeb004e108036956944000c1d46c4000a0800265057cd880900800935004de8803c2889c0001a1be82400280800c2509a614801237b8b80066086456700003c801e0800503379650808408009f7026028801a02acbc00360813ab7000a48801201bf9400300805d130236fc802a08031f7000b90801808001850320e08054042d5800360a4c14009404fb3c0020c39194006602003800900843cf7000058801608055fd001734806808011a505ef0c829a0800dd309fbc883ac363210000e319e04002e080174104b9d880260805a850006bc821c0803445001b04804608593c90000a8800c080151100d2f080360324840014080076112be04809a22b9a80018a943e8005c16e1a00054091a680088082b80b0001c880080cab58001e0800593003a7c80286266ac000608091ed0006c08060081b27b000a808030c778e00062099520f0000148018,
  0x323220036608004a9003aec80120800e090414908008c4d9200018,
]

theorem S0 : RSFrame.seg 52065105000000 52065105997780 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000110510514514414115505515555515155511555554555555555145155545155515555555555145555544555555555151545555555555555555554555515515555555555555515515555555555555545554555555555555555555155555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065104991808 0x0 D0 7698 = true := by decide +kernel

theorem F : RSFrame.finOK 52065105000000 52065106000000 52065105997780 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000110510514514414115505515555515155511555554555555555145155545155515555555555145555544555555555151545555555555555555554555515515555555555555515515555555555555545554555555555555555555155555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065105 * 1000000 ≤ n → n < 52065106 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065105000000 52065104991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065105 <= b) (hhi : b < 52065106) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065105 52065106 RSData.cov b hb hlo hhi
