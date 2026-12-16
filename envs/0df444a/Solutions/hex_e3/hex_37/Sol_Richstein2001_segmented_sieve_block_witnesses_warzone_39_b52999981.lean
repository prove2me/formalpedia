-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999981
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:22:52.231485+00:00
-- url     : https://prove2.me/submissions/de80bb80-c9f8-4b52-b2a3-4009acb6cd0e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999981. Every even n in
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
  0x80425b002550801ac708bc001e02a08000180808285003eb08060797750000a0b07fc004e081ac15000120800e0c0c8c0010041c640078080002f08004690810e5001ac2258000ee33af8c0410038da4005808075f50006cc857008001b7169adc800208e1b000180950c0002208056d50007ec800c080045d0041f480140803afd0035a4804c0ad0ac002087d3940046871368000806939800220803707000dbc803c4d6f9400080807e73001864802a080005308001bb1233290036080e4e90019cc80240810e49002f84800a08001751711208018100a10002a0800053080016109ca2d00987f375c001c268b6c0018143c7c005403c42c00325039c8001e04256c002a04bfc8000a08018f5013074800c0806863000684804e0800f7f005fa080080800761620050801630d4640012883800005607cd5c0046081a7010001989628,
  0x9f248007c08d42001ce08000e902880c806808039ef00124c800608003c7667ee8800c0825dcf00025080060800abd243364804608001010728b8801e08129c700282c805c082f15b0001048058291b7c0060080031d2da824825e042978004e080e40b001134807e0800649021b40806e298354005a0314b000bed47ec4023a08000ad035940812002d4800098068ef0002e081374b00281480200821a0f000f7480e408003d10122b4803c0e886400660800829394c2880247e5620003c19631800180a4728001e0a2acc001e08000df68b940802e08018df000c3c8122080d8e9003da08090080051b12ed808016080035f022104806c03f27c00084ca504004002b08c00140805fbd004cfc8022a0638000e01bfdc002f46ab4a8038808028bb000ee880780bba88002a080cd310038ac803c09b71ef00000c80242d639c00c8082978300008c8022,
  0xafc62000300802d430b46c08074033938002829d4f800320c9d317000004802406e21c00ca038e98018823aa88049c080cfb5000900824e1b3034002808ae4c002408004d58e13f48008080657d00045480e20808d71008d78800603b844000208022b702373881020800e713c5e9c8016080136d0025688012019f8c006226fd100024080483100c4888012080a17500790c800c0808617000284800a080ffc700046880241b34b00032092ac5d000014802a037d68001208001cd10dccc800c0813e97000754803c1b5f14006a035730009c080033b1605d8801853b90800660805d79001f2c8030080807701221c802a1a2818018e0808f8d009694811242be0802760d790401040aa93c00760800cc7016008803e62473c00a20d1608006c0259d0000c080092b152338808a23da2400280800c31072c3c80308d5cac000e,
  0x800b2d02b968800c083d90004409a238001c080032b01851080500801931038950802a0714a4003c0802333036d2480a8080fc7900157c8036a330a800600800119160af8801e08198bf00215c800a092928002c1e7ea0006408001df0dd0888018080022d3b0508807208070ed0044dc80080420f400581377cc00ce0858ad1000218814808034570009a880f6080d06900060c803c0804a230006b481d008030d7008efc812409b9dc00241d5b3c005c08005030047b4808a088858f00002880960f350c002adc31a800460800df30f6f0c80320800c5f00fd8881140f14600144080727f00350880781cad58002a03b20c0024b8264400700800655016554805a0800de7041448803ccefd00003008003a108003ad0135610050080002f080039712ca01010e0890dc9000064805e180000d65a49880780811261001e48803008304ff0000d8800c081192300354080e402890800140531500058,
  0x3e5ec002421acec000c080010701b4a48014080116f002d14801208d6c69000020812c0280e80046aee22c00020b394800280807993010f6880140bcd4000180813865000310800a07fd1c001418befc001808512bd0002b48010080011b00fbac80d821b48401260810b7d00181884fe0800a63006a5c80d27adee802f001bd8800ae027d240016080008908000b57cb7810008165230005203c564006e0800481004d30802a4b154c001608005db0171308006124044000208015bb0107e0806607efbc001008018fd03fbc4805a080228500b040800213422400100800f0b0038c48054d31a8400660844d01000048800e0800107035e7c800680170000240e6bb8009a0801c33062db4800e1120e80018024ae800660465f404542b2ef400a208000e30bef80847c080036d592d68802a17e96400580951fc001e,
  0x64412c001c0804627016a948020080160f17a25c801005874c0018068c94000c5639f400549132fc000e0801105050b10803008006a30106d0806c08007090723b880a208012b3005d34800a08050ef03bc408014081e8870002f880780801271061a08800a0807b8b00f03c818807d5840274080013d12663c803e174d6004240800b51138ca880aa20c06c00dc080121f2aab9c80600800d790022a4800602ad800068080010702081080060ec104003c27424c00420813483000668806c1a57b0007008001c100a5f0804808000ad1531e0807a08008db00e42c800a08106390014e8800e4d929c00ac27a4ac00b60800d8b0052b880060338a4000a080a229001f08806e1952b4010008020c5005b8c8222707f88018e0802185000a1c8352b600e801be080c773001a5c80100821383000ce48020080029300eda4800c08062270002ec800a09af50000695f9ac000c,
  0x6e4c00014080001f113af8801e0805c2900029c801e08430930000e0803008004a908b0c0801c080006506e1188008080102b00b408804c08001390800409013c21003013b600006008001670177c0800e206adc02bc124494003008005778fd0cc813e08001a300cb10854808004430ac940805e080006d0b8ecc801e085ac8b00004880421028040020046d5400640803ebd000f0c800c7ed854001e0800821001f08801808040610005b880320c6ca4001e028ce8001e09110c000608003970330b0805a09535c00ba080681100507880280802ce103fc7880f818ff080010080440b00f288802c08005775014d0809ac8655c003c36981c037a0804d83034bb080fa01b2ac0170063394001e0811fff001f40807008002410089a08024842fe80002024284002a0271400012046924001e07c2e0007202c5b4021a21ae18009275127c0018,
  0x119ab800701213680014734000001c08009f700f9d8805a0850d4003206fef0002a6e7b54000a0802e2d041fb88014042b20001001ce000002083ef2d000064801e080008b03df40802a2e86bc00241335dc00100800f170171cc81400974bc019e0735f8006a08148a900246c83b008003cb24676c814208000a708dbd08030099ab000240abca800444c11e00028081bea7000750820446a1a800023dbbfc000c081469900032c805a0352e8003c026140006403c67800086600f8001608000a708002690300cd00442a425c001c06ef04000608007d32dd230802c227a880028026148016a0805ba3008ad4800c0820a9500112c86d6080079f0810908014080eb81003cb8800c0a0866f000010806a09234c0014080082322d594801801d6a400040ad49c000c04b3fc000e0800b111453b88064,
  0x1a8d4006e564c88004c0813c790000c08078080cec9001050809608001e7cc651c802c32bcc400520ab7c80018086ecc900013880240800d852bf5908068081b4a5001160800a08000bf0e05bc8090ace54c00240dac04014c3527e4005a080003b0673b8830c08008e1230f0081da08003d107889c80180801c33171af480224a674800127b582c003c05850c00620800f250b1f28811402ac5002520803bad0005d4802e08013eb0839708008448340001008016252a036080141146280054091c79700001080300802b4b0007d080460801381002ea48008080166d0022dc801e34bdd800040800977065fd0803c0850dd10000a8806c0800013080052f1e21c1003c0800a7584e0b880d2b0d90c0066080013d21ecb8804808002cf08003ad00d7b900120cc48c01920d500000601c7640015603201c002035ccd4013609d7683000018842c08019a913f890801410d5e80030,
  0x80000b6da28080260800c770017cc803a080cd510003c080084c8a30002a08004d5003aac8226029c70000844ec00000a58089c002c080360500b1c4801c054e3400de08005110085e0800615261c00ae4217b800c60800a7baa3f34806e0811c5d000370812c08b899f00002880640d11f0017008759000160e2fa4003207ef40003008003fd02906081f00800a131ed500803808007f700721080a23e19340174d07e0c001028ba2c0054080089f003eac8126080122301a7f080380813621001b2080d00801b4f059ac0800601ed14011402b20c000e080028d01f330805e4c9614002404173c00c20800b2308b05880827f659c00380802fa500e3cc85a0084881b00011c80e80b3c7c0014209554000c080028108003e5006ebd000c14263c0144110b64007208015cd00b660802803b2b0005c08004490bfff88006080646700058c80ac,
  0x800751220e448034a97a6c007804686c0006097950004409a4f8022c080128f0743d082b8032a00000809237f3000010803408001af008688801408000ef74d920805e0aafac0026080038b3b3d3880460800ed12ee804801a085f1bf000098805a2f521403b2081387d0001808014b8cc58005e08003df00ce4c806e0802cb700c7c08054080207d0394888094080c4b7002490807abd07c400060868b970000b080340802353001ab880022c32ac00100809053002d24807806645c00b402631c0086080027713c70083f008003df005e60801c0800551002c58803c080393d00b010804808001bb1771e080146403e800640804e850004b0806c08003fb039348800c0800025080038b2f940100900800ac100d1a080800a08e0002408422ad0000388154080026b009210800208005db0065cc81f6080046908970080380801faf000c708040080a2070039f080060800cf10076148006126918000e0c5824002e,
  0x808c7b0011e480700803c43063414801e0800bf50149d080922d2c140006080223100c4c080060873111000154803a0802ccf005ac08032081048d000274801008000a308000d308310d000e080189d003560801831c3f0009408002335da638801e08009eb00936c800c080055d04f014808a08004cf01cf208018261ff0002402f32800780800a633e4798813a05525c013c0800509227f7c803c43efcc007a059860008e4951d4000e96f5d805ac08004a309079080460800ab50026ac803c082c5ff00030c804e021ab00084300c78000e36fafc001cc6707400441349bc005808003050c4fd4800e0853c0001008108df003360801a0be52c004e57133000c607e4b4012a080315d073fb080980801b3700e740800408004ff6584888036085d30b00009c802408082d500a944803c1dfe4400240e71bc002008011630eb7a480341bde3c00f608000bf01ee10803e,
  0x16d6d4004208014a1001ca8802a0806c7700422c8018080543b017644805a04ac30002808025070224a0802c0afb880066080041900481c801606ed30003008024d701a130803208001c12c09d480040e47ec004202c4c0005ac5b0d4003c037d34001e0804bd9007788800c08045ad0372c0801e08077710022d4808a08002dd013dd0810208061550070d485780800bfb0012bc822c02697c002c080136905a05c800408001e708002090447fd0030080507100279c802008047b1001d6c8082064ce0002a081cf9f0006248006065f4000300804115039a2080380800d0f01f2b080a62e1f94000e0800aed23892880120c0d84004e08040b7023d98802808000c50888d880180805d19020f28810407a2c0000408017f50eb968803e082157d00026c80782c12e400cc5573ec0346b0eb7803980d39d80076080ad05001e3c803e0e3dd0001cbf1cd8006e021d540078,
  0xe42740010857d3c000e08005151865c0809a0e1714006c081270d00030c803e05b9a800c60801a51002594837e080076d38357080900802273008d70805205634c001805c82c00122f42b8002608020ed00094c8046080006109bdc0801e080003d08003b307f045009835df34000c2846cc007c039c3c00420840e0b000240806e08000df060514807284c700007c0800b5d071448845e62ec9c01241de2e4009c068184011c0800d8701984480520cc7b0000802786000240801f4b068138801608001990ec25c802a08014bd03bd788060080016f46bcd880d80802653017658802c02bc90001608000b504950c8026080036d080043f0187a9000a0800c310057cc805c1a88bc000c080042501aabc802a033820001e08009eb003bd4807254388000163ef3640026038b7800282a487801f80800833c6c138851ec6239c01325ecb68019e,
  0x1acec00accb3e74007203b7c003d808001d3019bf0803c08067df0004c8800863c7e8005e079ac4000698f940008608005a700679480720800335092e90801e0dcf9c00e27e37b00042050ab400083e1cac007832d98c002208068e1004b48800608025430059048002bee088001e2a6dcc00220800f4700196880b0080276d07bae8802208010a5008ea480800903e9100001c80fc084effd0000c4804608000a7080022d182f110224036b08006a0808e7900131480d4080a577002c24804e2aa0f000a6080099b084f848014d2c0dc042a22f30800b40f21c000140b1058003608155d5002c148004c60744003838e804005a115000000410f128013a059e54000a01f2f00114080042d25b5b8804a03d2a40096081978300029880be12c7ec026c080242900103c807e0b3105500000880160800281864f848008,
  0x1fe3c00d2100000d765b1084b008000590800067b5b5d100a2081b9c5000114806208006cd027998801c418230002c08f5d8003c100001711ec00803a168ce4001208094a50012188002080229d065e64804008000b50211d4801a0534d000340802eb100b508804e08030df0966cc8026081a2a300016080100fe640001a08007eb0055b4801268f078001e95ff8c001e737b1001143b483801b6081e29f000c7483ea082383700044883e4080064d0f35c080180800199080038f011b910058080005308000e3035fa10006cd0b3c003c04623c000e120f40004e082d96d0000dc80762f8ba8002c08008ad006b60801e0bc8e4003469f4bc00182e1034000608000f121f900800608001d300972c800c0800d2b28e69c803c081794b00141c802002b3640024080728f00058c805e03e82000420806065003e1c80803df06400461081b001b2029cec024a0803eff005508800e,
  0x800b5d0dd0188018052108006c080133702365080961abcfc003a08011d7003cf080bc01ac38004c5467e0024208108b30001e4804604a37000661453740092082de030000a0800c080037700590880600800f07035e4880be0632940096c22ce000028ad5a40018081573d00013480881aa9b4020608000b308001af040a51001e085578700011c80163a88880012080146b00552c805a0808153000210802c0885ebf000058807e073f6c00726d329800c4086f3af000090843a080b22d003ebc816040a1e4003208000bf411a88800ca5b02000183e00f00018080028d7f7fc0800a08493d900015c800c089934005a0800b93b10f6080728b58f400920402f8012608028ed003b1481c808073ab01abcc802e39a620001e179ae4000e7a58980046080050900b274807208000b3080044502d58900067438a400620579c8001c080026501f590801e,
  0x99403000d008041f30006f0804a4001cc000603835000520801d89000a14808c080207d05664480783d6e2c010c271434003e077dd0000c08001bb01bcc8802a0800bfb00e5fc807e8982f802bc039990005c04cd080148081013b0034f880620808663000694808808643810000548014080040900de14809a049f68003609df23700000c802a0b956800721a06f4016264adf002400805f27000c9080740801db7001268801208029bf038fd4805808218b7001194802608023950097d8809021a0b80012080cf4d0002bc803c3416ec007c080116908d8f482ee0800b990071588024451230000808057a1000bc0802a04dfe4001e08000e3025990801e0801607001234801e8ccd2800b40800623066cb0813608000a708002830c3c6d00480279cc01146a5084002a081381f001f6880080a706d10000088018145648005808008530e31488014080090700d34080b4,
  0x80269b039768801e033a5c004e0302a00012080065b00bc04803c0fb364000c0801f39157f5c801e0800f4d001b3080720ce06401c83e916c02ba1df488024608008e1006554828e08006470036a08010267780004e16a1540014080ef9f0025b48036570f10002e080c7c000c08000e503bde480980ce41bf00000480340800be100489c80380801505037fb48016345678001a2aec140028080357d00d53c802036b0b400040d14e40024021ad4008c08005d10f4ccc8126081201d0003d0801c080108505b54882ee08086d700126c81200801ab900594c80a470b11c00100804a89026a0c806c17d81c003e08032f3001d60801c316ae8037208000d303bb8c805408117df0006fc803807b46c001273892800160800b7b01fdc480860804f250157f0809008045530012b080102c51d0001e0805789008b148044ae07dc00160800419009ea08038,
  0x800139041844815e6996f8009c080130d002c0081f20df18403182545c4003a01e6780066039c0c008a01efa8000c0a3080008a08047bf000ad4803e0803091010b1080220806c290073ec803e4484500018080033b300b00807c0802275035fb8803256954c00401811dc00060806e770065588096c9ec34003c08043e101a15480140877a4900005c8036042ee000d802fb1000342b2ac8000827543801fe01ad2c01c80c23d400222f8c98001e06d734007e0801b370736b080567ecafc001208989d700002083f4080ae2300a488819a080045d005b54801c08000fb01ee7c8020080236b0009c4800a08002c5ad0c28800c4a4ba0005c0800fbb000f38801202b184003c11839c00640807277006da4804825f5fc00322b03d000600d7c300034080005302afd880080800aab006388802208023f300087c804e,
  0xf6aac002408000b5080013906025d000a022b00002a080ab0700192c80080804ded0018c4802208020b900c07880962829b40036081b0590000c0802a063b640072459af8003612ee8c0050082dbf30004b48006062330000608001a500dd2c801c080741b003b7c80144eb44400240383440024080478300e4ac80580a133400ce080214115e2e8818c0803c8903fbb0805e4a1624052e0800da30019c880c608100c001a179098002e0a332c002602dad00024065a98004e0804adb00096480d2058288000a38739c012c082eb4006c0800d1305c5bc80361032d8000e2299f400280804b6d0003b4800c9554ac00120801253239610801808008cb001980803e0cc15610000048054082db4b0003a48078080189b11780c805a484af800dc0832bcd000300800e025fac004808000430a514c8096084f9d500005880420802a9d05fa8c8058,
  0x3b9d6c004208002dd012d08801e46f224001a08003475bb7a8800408003fd02610080184664d0003050109000780800a7b1d3580801ea3dbbc003606f7f80006330dec000c07bd8c01160800b1500a11880120808fc900211c8034080013904a75480ae085bcc300012081be0825da70000dc80280804a450022748014080028115bb84801643b780006c0800265080048b00ba1903060801ad50015fc801a080112750c2d8800408035bd018660805401d118012808171850001a8811e08046a9004b3c81ac09af640078041c7400520801795000b40800e0804111012e8c806c08011c506332c801604e4200026086ad050000a4803a08000bf080013d261ba100482462d0006001f230003c08016db003be8807a99288400b8080058102f4fc805608001f7080033b00a07900946cc060003801cd300054080401b005108818008069a3006e388514173ee0001e077db4007e0800d793dd7d88146,
  0x1b46b8001e0801d950d77a480240801993000b54800a080009708000b30a35c1003030cf6000aa0875eff0001348006080023b00fe00804c0802ccb009678805a10000432fff1c8078080049dbbaf94806608123190024a880262b4864005a489f68000a080431f00713480020809feb001460800a080011506636c8066080086919bf0080860fa69c00780801169000d4c80c4081216d00129c824808d559500001c81f608004fd03ed008068080b07b003050821008016eb001ab081180810f57001260801e83a5c40012080004708000a30a4881006c240708013208000b508000fb0a434d0026029ed800165726f400ae0800de750d270800208012b5002fbc801c080010708003a10190bd001e47167800180884e8007e08002f900bd8480380800c41001f4c8054080c42d003614802a08001850713e080c6286b2c02ee08006b90094a8838808008ad00f378802663955c002a0800871788198803c2660f0012c080a4690001e880a83c6fb80016,
  0x766cc40004080026905667c800818e2dc000a03e940001899423000440800577007ce880340f91e0005a080fbf300060c80120800067024558804e1800013080004910e99d00124bc16800541d9d60000801af90001e08013ed201f5c801c02336400ce080229d027640802e2fac9c00a402efac009c0812371003d7c806408005fb018eac80fec61ee0040c080f68900025880083a325800340267f0001808007bb01ef6080ec080035500543880040808687003d80803208859db0000bc80120802755066a78816e0805d3d005fe4800a9c2cb800ae9fb13c0038275f8c000a3d8bb8003c08000650415b0802a0e7b1c00140811a1f000adc82a0082f8090000f480ac08034e102f5ec804e04e9000056081497b002be4800c45dcc4011a08e794d0000588010080033b006318808c089397100007080462f76cc02b8080008b080009703e76d030607ca580038,
  0x22d76000360800abd0283bc801a04a60000280359d00020387b5000240809de70003f8806608018ad01c444801224ad08005a0997f400340804c4b000474802672e53000b897c320000808a7ecf000050805a043b3403a608000472af570802c51ef980016938ab4000202b0a800240800af1045f80800608020c303a49c802208001c10161d083cc08022bd0023288188081c6db0005688088b2a8c8003c03540000ae08000ef1a5e54804805cc64001403b5fc0024080f9a900080c80309dc2ec000408032a7001014800c08000a708002390169d5000e08226b10014a8801e5ab0440054080397d0006ac8010229ca4004208005bf033a80805605d23c009a0806863023ee0802c080c6550001e881c208009e3003a04845a0800fd101b0f08056080325d001c54800c091292d000014808a12d7680018a80aa8028208000c5015f8c8094080406d001b848038,
  0x8009552ffe208032323c9c00e803258c0098448024009c05a1ac00061d0368007e0803e2300503c80460800c83943770816a08002e300b4ac84c20c3898014409762c30000108006d8133c00040810a33002d8480120ab4f8002a1433ac004e2699280006095920f00000c805c08001bb045254801816676c0004057eac0048064c44000e08119ad002900800a12527400600801e490024cc8030080435700036c801808005098c9ff480120800de508491880661b61d401562d0c0000b0285460000c0838a8003a086bd710000b48018853794002c02fdc4017807fa7c0648019e6c000203a148003c08018c104b8b0802235f484001405fe7c007e08480a900009880180ba71800069c65a4003008015290030bc80280aa0ac00020627f8002e080fbc3003264800808003f10164bc8016,
  0x5139c0026761300001608683890000b4800c080701f00ad4c80060824fd30001b0801e02807400b60866649000208800c0800053297fb080581746c0012626ae7c00e0208c4c00600ee54c043e05a0c80046080344501d48480500dd57c0066080120d002500802e08008710047c480060873cf70001088024035250004e082ca1d00006c80b67487180064080298f00528080c20807be9002114805e13e9c0000208035a1000c4480182a824c00720800fa33b9618803c3833f000160801da5018d44808405151c003e080042d106a008024080026916eba880dc10000075eec0083f6080cf65001cec8132083ca8d0000f0803608024a1018b34810a08b9abf0000508028080003d117ba0808c0801445001298801e08ef97d000064800413f4c4009e0841fbd0000b8807008016eb00cfd8800e89d10c00180804e35003a6c80d01152240014080232702af94800a08000650326408030,
  0x8013af001354807006c0fc00540802a55006924801a08065ad00046080de0803761038cb4803002227c0018048824007608009eb12f85880660a4c81b00000c802c0800f7f0077b480240800125444dc4801c08008f94fd394802685c0780096081351d0007e4801e080018d1fba30802a0800d550f50fc806c08011e700134c80460622c800d2159ec4008608165e5002d8880a808028df00ab3880100802e070047e880146acd300004135348004203c3cc00740800fe9009ff48198237b14026a0266d8049c337f2000180c78900006080011b10db148008762f5c00061069480046104934003008025cd0477cc802a0f0fd8001a082ad4900024480d6082c0390000d8801a0801e170637cc80180907dc0088072114003e08003a9024988802808001a308001cf05aaf90014100001d0aedc0806a0800821031c5c80902907b400e608036b9007d808208153f300012,
  0x80cf6d0005b480400800b51002ba480bc04e794006644884002680f89d00050817bd000180801e6d02156080040806fcd000be8805c1851a000640800de7064398818601d394009e0804cf1000710800c1264e8001ecefe3c005e2bb3c0005408007610240d880680b347ff0000088124080004711550080440a85f800dc080007108fdc08056080006708002f50263bd00a603e6b8000e080489b0025cc82ee3d2590016c08ac05b000018810a037d6c00280cf12c006e080337900108880160801bd706b88c801206115800060800463ce04cc80080b20e4005209ef0c1000018802c08028bd0b6e70809a081cf5d00063c803e01a420004e63eb34003003d78400580802d65000d4480b008093950054d4805e08a240d0000a881da08031a9000e3481861b121801e60d10dc02d602c1600032077bcc004008021dd0010ec80320803119000b98801e,
  0x277b24002c0f873401082b2d2404de0803481003ff081f40803a8002a091fb4005e080158301615880140806c910002f0805815d7a0001ab71f6c000a08000f10800101037a89002a08014cb2bbd44801808008f50019a48024085698f00003c80de184f50000c080975b008e68801a13ec140154b41284000802425400660f9ec0005401b0e8001c0800b2d00a560800c01edf8005608125d70048bc8048040a6c00280811237002eec80ce1f2da0002409a31800dc08004cf234de081b8080031d07d99082d0080102b001150805808c09a100006080500816e0500094080be0d068c001a13fc7000280800355005ac0808c07fc78003403a5c00032080003b14a44c800a95e36800480803c9702a708807e01e5ac00a208004a908d5b881561f1c3400c60585c000a22ba0640044da609c0048082cdf50001dc8030,
  0xb0e3800540804963020250808c0802f410015c88174179ad000180804b250003808076666a8c005a052e60000608003cb05b1ac8048d8480c005008003fd0bfdec800a08009f7006090801e0800b1b123504817601fcb8001c0801b590756f0809c0a2438009c08095e300984083aa0800ae505b6ac81cc0208ec00200801741000fc480280801655025ac4807402d85c000c0808dc5000254808a08021dd0050f0800408018b9009018806298a06401ec080c13300028c805e0802149004110800e589c94003a152ac000481d8110018e08004550a60548126080560b009278801e08000e3023284804c04cb6c002a02c82000120801cf300daac80c0105864004e080006d0800167369a21003e083bb40046080097709505880a80800239080026903d60900b602462c002a0803463000478803ccaba90002e080003b4ef624800e067ac8002204eaa40042080d199000210801e,
  0x12e67c001e0aeaf8004208000a303276c802c082dd910006648010080031d030804801209844800ce2fa59c0096080020b00b840800a0801e0700fd8c803c0b90c40012080495504011080b60814c650017bc8286080277309d7888398021cc80274080410902c580807805e530001408079cd00414880400802cdb01f90880264f36ac006608003c73210b0801c080152b03f318802c054440003008060110096e08082080044f01d6c480421b0ee80032196e44005a01ccc00040088153b0000c080123042240032237a58002a08003010b11f4800a0801b910072308048c20940015c08002e379b8b880444178000054085ae59000218859a02a95c01440800db7001b64800a0e680800082c7838000a11f5bc004a684c10009c082e6250004d8811a0802849020bcc801203d040005e08000250683dc806004563c001295e9200024,
  0xd92000018275490005608519d10002848004201eac005408015c109b46c80240805ffb00e094800e0802d49001b50808408003cb112a68801c16bb70003e394a14003ad2fba0003e085657500004c812642c5a802d63432140432494888000402310000201d294000222cac0c002c0805a11000fa4804c08002810275648020095d921000014803408070a5000edc803008020a107d1cc80140847525000064802207f3f801760801f99077b84800a0800d6900fd38801e08020690160d480f6081d9f5001410803c0c4278001208047dd01d6ac8008082a1e700008c8076d7164802c02100b80396080585d0034e4801e070670000a01e38400320800aa9006568c0188b7548002e0801d950362f48020080421900a5ec8006921ce00028165870000c8ccb98006c081495d0001208054199158001e0223a40006080004f080011b1ce7510006,
  0x8032ed0209348030501b34000208002a50348208004080526d000588802a0800373080051b00d32d01040800955001d2482c4055d540034080003b08000950714e500205d215c001608019490427e08012514b0c008c3c2f9c023a0800fa3026b7080ca08b004b000024809608004071cd1908062b3dbec004c0800e7107746c804a08007274cdfc0804648bc4c008008001bb03fa0c8028081a219000e4c80ae08007eb26ce08807e48f954000e080396b000e90807e0801d4b00ce54800c081159d001c1c803408030d7014ea480180814afb000714802a080fd7b001ef080303de930000208033eb00ebb480460800fa70a0c8080a4080db850037488042081156f0012ac804008132410006e4805a080002f08003b30aea810086080110502ac948082083a907000330813a080149900487c8436080022308002a501437100f80802be7080c608124080100300ead88122080102b005924809ada3be0001e080e93b0006fc804a080732b0075108006080ba1700088c805427cbb4002e,
  0xfd70400061df958000820199800160802e39001ca4800899c69400460800013166500809630e5140024080016f02ae94811a08006d925a238802a026a3c005a0800ae500d830811a0808293003e04818c080b7400440803c8901a90c812615cf10006c08006b931b11880720800175807a7c8046996be8001e657edc007409dd2e3000014800c0801c3300089c80340800cc707086c8062031a80001204854400342a8d6c017a080000b08004c724180100b408002090d86a881c201c674000e08015bb0c7bb8802203f7740032678050006611b44400369b9ed8003c08176d7002ba0800a01ad3c006e08c32810000708012085246500003480a6046ec0003c1320d801c41061c001e4100001f5529a8800e0821a8d000394800a44fc58007202166c00f20801327054680803653a4c400ae1f8668018414cdf00036,
  0x4afea800a608000678ed49c80020800a130a98288322080100f00999c8008080043f0045ac801e52f34800284087c800620b0324001e69656800123f431c005a0965685000020802412b9f8005e01af64001e0801b8313b360803208005037203d4802421afdc002e0809283000618806c081d0b700114083083bc0f0005a080551b00096481980baccd9000004802a220b68004c749820004822c170000c0801c8d001cc88006080044f15165c8044080bb9d0007cc8280080465d000e7c80ec029854021c15202c001c08023ad000a7480260800a210043d08004049fc80026952024003a080055d0a3ae88050081a22d0000c881f80801091041bd8825215a1140064080015d01350c804208f6b80080734ea8003408000e52ba6a080061f971c00da0800b29c0a060802a080009d04f664c1560800301039e20805254bfac00ae080006d08001af0527a1001e,
  0x8008050cc220807214bc240030365d44008e080014b364e0080020801bd700433480b228984800660816bb9002fac801a45a768001c08001d3080028d013321000602501400ae170e98003601a9f400240800edb00f00c804808012b5016e54806c9d9bfc003c11d4a4006008000a3080024102f55d03020828fb7000b208256108b1c004809e07c003c080013d06b49c80080800a61001f9c800a136d580024030180003208002e30224a4800c083eeff00042483ac0d08cc0002080164f119ae880ba0d309c004c162714001e08006171945e0802c01b15800fc939d10000a0800e3b0982ec802008000ad03cea480461789b000422bf29c000608e3321000060803208dbfc001e080b6b30004008010610da000f80253d00010b3a81001640800d4f001ce8806408000c709e34082fa080085d004224803e0804bdf03599080280ba780008c,
  0x430fbc00a82cb7040042704208000e55bb8c00360800047080061103db71000a07f8e400120800373006c48806e05b93c000419428c00620801609009cb08268091200017c080c3650002c8808846a838001a363134001608017090285a8800c182280004e0b4d8c02f447037c00b00803ffd0017b4806031586c0040037344001e080008b056ca0806008006fb0e37608020083e63f0001a080be414a14015212a700002a0809f950009d48076080006b03d2c080620800af1272efc80100286d4004a080c6a10005d8802e08002cf0082ec8044080395b000464806a0767700054080042d127f38809e0801a4d02c344808e08c2f110000908368333d40014a0bb32a90000048234d18804000a3949b00054bdf28800aa080082332dfc4808e101748003c082459b00036080080803f5f04949080640201d80038080038ba60e58803c,
  0x801d990008ac80320881800072080138700518c803a08005170382688044080006b28bc2080a853a17000061397740030082b153000664802417bf6c00180800515067c6c802abde42800421df59c00460804b6500043880620805eaf0005d48042145ac0007c08017270095e8802c0802eb7044770800608016bd1c806481da08001af01fc9080880800db773152080240800ab5003288802c5fdd000048081a82b000b9080787f6e80001e51acac00dc08332210008ac812e08030d1001670800a05a9fc0488093bfdf00002c80460800d4f00fa80800208001f3a0eaac802827abe40030082c15900036c809608182ed00222080800800ae505186080520907e5100005480660809199011d30805608039410049ac80160802d6103fdc8800c03c840003c08008ad001b48803c028a7000620800067024794804c01a4e400020800a7b141b30801246d65c004208036530260c880b8080007f080018502b4290066,
  0x2622b800962d08b4001c0848ebf00009c803008037f106138c80d40588640030033d2401ec5ef6ac004608016af0015a8807e84f4bc00664cb5d00018080017f10b420802c0805b0f00099881860801709012a7c818601edd0018c11fdf8005e08bdf6b000024802c0203440012095f60003a6087b400600802a1d04a27480b4080307d00ab6c8012477ea0000808010c91058b080ee0801fb501e69c80181983e40062080017b07a4408004022008005408001f301d730803c080269f0007c880680836380010c5773800721f059c001a0801aff00fd90813608006fb1b630c82b403d00400041eb09400140ab8b400ba037988000a08505c000c0800257045c9c80500b9504003007d62c001c0a3443700000c801e08001b10c24188270080a98b00121882a00801e2f075ca88090080266f0108a880200a44e8000a,
  0x80127d000c6c800c080010d05f6c480021f3688003c0800c6100b5c0801c4bb538007a095bfc000408012d10018e48020415c9400120802d07013898800c081bd99001db0802808000a7017ac080500801a2f003ca0801c1e0198001408082f90063408136080035900732c800208058c702e6d0803c08003f100c1e88054024a70003c04f8680042080062b0046b480a20801b9d01975080960803ca70094948210080c54100049c824608003c7008998800c2336000046080044900f0fc80440209e4005874771400304cc2cc00140806b0f003b3c84506a8a6c001008a148b00009c803e08168430001b88028119b08000c08020a116ad30803c238f38002a0801c2b054b94801e0800d852bba98804208003d701cc14806208000b5022cc080a608021fb001d34806212b390025008048cd00039080c60812f010000cc817408000e308001d3014a6d00380840c3700008c8012080e4710003c8801e0811395001c6c8042,
  0x8efacb00001080160800de5014334800203e9200028081192f00015080020a3ec4004601e9c0008a0803edb00a1c4802a080f0f100184880720800397010d9481a02de864034e01e5c80094080108746f6b0800c3fe6e8001408002a54693d0801c0b8008003609291c003c0828379000414802407d37c00360e7660007803dcb00260027bf0001c080065b01b0d88084b7dd10007808004ff273300803043a460007465f40800045ec170002a080026500de6c80201c186400061363100040080018db89350800603c81c006e08063c500d5c8809614041c001e26564000360807f6d0006748066c55e9800240813b79001540822001e4800030080004f27762085a6b7ce3400060811407000318801a2bfbc40004080023302dabc8006082c80004e08516bf00024c800e08005990fba8880300800e5d0ab568800a,
  0x802e0300057c80969e48e80024080413b03dad0817a0800be9014b4483780807f8d0140dc82160b0880012c0817a1f000d388026081b8a70011a4808a080496300057880727929d4001008013c300173480500801777029aa4800a125070002601e4f400ae08082bd010238802a080467f009a7c8036080050917a248803c0800907002ed08034080c1cd002508802c569ab0007c15b8f8001e945fe40006080bc8f002070800e080061158b0ac8054080976f001954809c08008db002704814e032838002a082c3bf0000cc829408182e1001b0c82540892cf500008c80b4026e6c001c083f3a100006c805a08132b50020a0802c08002870aab28803008280fd0002f880520272ac0006616fc8004a399db40012080501d006400801673ba5c02c608046d3000428802a0801d4100119c80960f0f68003c080071f9293f080a80707000082080116900519c800c0803c0d016af4804416aaac0006,
  0x80089f05055080200800dc9404ef0801608fc965000024801808002ab4614e4800e465f98000a08028df007e8480083508040028080030500d854801208001fd00b700806008000e508005cb0276c1001a080004304b5b480483ee124004e088f4bb0000a080160801c8b0098f4803e0af448001c0801837003000800c08e99800300800c8300bb98807e081a66b000144802a03a27800121a5bcc00240800cb5001b3c801408011630309a4806a100004305343080960803d030003fc821e3693f803ae4c02c4037695736000300802acd005340803208e3c4002208012cd0123d88008085d22f000118807c07b5d0005408000f101c3c8801a080b467001ec48006082ccb100048880460800d79007d64802615d8b0000608062a5000704807e0801147001f188064080062f00ac808008080043f0bd85080040b9a48002abc8aac0018460b0c002a08037450662108020080f47f0010d0807e9542d40028,
  0x80016705211080d20802f11007adc8164a4d97c0160080056501da8480740800259007aa480827d66e8003e08012af00526c803006131c00060800eed3c1a3080ba06a3240082080052f9645d880080f32f800820801003018444802c0802fed0227e4803415ad94005a08002bd0800871005c11003202c5f4015a06ae780386086b58d0000a48046b4a1a0035a08012b9020d3c80120459780038080236b0033e8802e080110b00b964806c080038b00561c805008477f1000124803408004cd005514804a0f8938000a940e54000e12bd28000a0c40ec002c08019ed0c2bc4800c0800f6b2c24d4804003cb6400148c3dd4001008049d300039c80c608017d500108080261b8b0400700821b5f0001448038a534b400a608001850125b88006080478901fa04809008485090002c4800608000257a8aa0802a0acd3400de0e343001f40801fe700294881da08031a90013ac8232,
  0x80047f00a0988044517810001007ddf00002023654005e0800a630f45f0800ea12c84000403b874003e08012b90010708046037404000608001b104a3588018302fe800801082080034080005902c3a08096080a75700615c84680800cb9003c0c806008056e7001a34801a080006d08003ad091971001e08b8c9700005c806049b1dc00760d6188025408010a307bb2080d8a1d79000361c0a9c000a8010300018080025f007ec080240800083031ff8803c080048b023d0080e008008155e0fc08028080238f03aef0807808000c7015600802c1151a800640800427006660806202a9f4002a0859f9b000268816008009f7144e8880ccad0eb000380800a97004900800404fdb800aa08008830238c4816c07e294011674fae000283a8f900008081a5ed000bc0803408091c9000bb8801e08006c5b47d648078080003b36eafcc0862f7ee00024080016159b7a88004,
  0xc7937400060914bdd000018803008002770162a88038ba251800480894bf500002880540876a000760836dc006e0800ad90841d880f633889c008e1bfb70012e02a4b4002e0808aa301414880aa29536c0024090e70900001c80d20800a394017c8c012085686100002c8168118e1c022c02bf1400020810a330013d880360e59dc006a08009eb032988813a081c9e7000274828008281e1000aa481ca0801e4f014a40804e08f822700001480707f14b4016408008e936683c800a0804337009a98800e09986c00060801efd007dc080100800ddb4e41a0804e0800d2b0406a48020081a75b0001ac801808200b10001dc80280804799041b5c8006191ef800500f49a8007603a89c004e08000675cfa3081c4080061f006ef8817808085a30030a88182675154013c085182f0000b483020800427071908802a08eacf700004c818408000530594fc801412992c005a09eb600004,
  0x8008590033d88132082980700036c809023c2a4002408016b508a9b4802008003730538048012080033d0122d88016080455500c0e4802a080521b0004688044080587b0014f0804e0415ac000c0800b6f01084c801e080002f093440800a08004d502d03c8134caf414004c268944004e082e5250001508170142d5000460800377c602dc804408036af002ec4800c0801f990303a48018078d2400a065a96c00320829599000290803c1f2ed8003a09a32b500000c801a08011a700fc70801e080795d00617c80100475140036080605f022d8880a406db80005808019b10022b080aad8e104012c07234403ae0804229006bd880ca3877a40018d8d32c000e08003ad1d0af8802e080263f02288480420802531016518802408000f108002bd0b6941028401f9a8011808004190c6168800e08000e508003770819bd00180802b13001a3c806a0804e850011b8800e0d09240010080066500390c801e0844aa1000210801e,
  0x80c64f00018c8008080006b082cac805a0e2588008808002e7015378802c0800757001e70803a08001bb02897482b43a2c34001e031b9800820802f45098a848002080177b1d62908040080008b104c708002080058f0437748004d6c2e4003608002d71216388002082db51000514805a080013d0161c08094080de9d00196884160807d3f006c04802410129c001608033a10004f880146f63b0002e08001c900e9f4800c08001c100ee5c8084a7715c008008000ad02496480fc0807c93004304804602811000242543e8003616098c005a0801d1b001188805001dae8000a3f561c001208003fd0568b0800208da08300002c804619908001881d2f10018a080358f05415c802c082a03d000874801608007f702dfa8807e08000b508001cf0363e5004407edf40124606d8c00080803a870006d4804224087800640802beb038d30804e6f21e4009e080062f00de0880220800ac1006f248396,
  0x80585b011764802408321b50009a4801608003550d8888800c0417c00056080373f000e2c8054080033707d6e48010080417b00aa7c803608079b100e3a080142d224800e41c2370000a04c554005c178ab4004c08021e500f624816408002a103304c8072a0a2a0025224faac00ba080e91500176882869991bc00740816f3900026c803408bf6e100002480a8cb3f040026479bf0002a1618cc0022830538001a022b8c001208083cb00d4608040080875b0002a080960801b2500c66c80f20812e27001f10803608130ff000824805267944000120803bd10041f4800c08000d30310ec802a0841d85000090802a0800805005c4c80cc080fa9d0001bc810a0800eb700859080f4c9b928003208027b30022dc823a080025f080061f00a0d1000c08000a3080026b137a69039a0817f350000e480800a3124001ca40a6c001823a90c0014096b6c003a126060002a080003b080010f03f33d0048,
  0x813c93000b0c80123da1f8007631199400066c1110006004d850002c08251810004a88004080275f0234f080420805ddd000cb4803c0a39ec006c1e6564007a080030104e66882ee0803dbb0004848046080089bbbb9c0804ed73b1400f048da3400780801a030027fc836e199c1800400800cb3016d88801808260330003a8805a037bb4000e08007c901130880e41b6f70000c16d498003474e1100090080233306c63080f0037e900024080050b009cd8800e080490301540c805409c5bc006c050dd4001c3ec4e40020080a32100445c803002752c009004519c0058080c1030001a4805a69cd50002608075e5009a64803634c478001c0800029065b8080aa01f2ac020201e31803f2081140b004b94805e08261e30005b8820008ff14b000028804007d958002c08028510a8850800a422544001408005110034c48054,
  0x80008906aefc802a08068bd002d7881ac0803941000ef080b8080089f00222081c209bb8c0012080033d004f3880123998dc005608ab7f30000688024748ba0000c0236380064686b8000140819d59000178820e08001c102dbc482c06ad88400b22da84800300802b33092808808608090c5004004804e08011591ac110800c655a480058d49dd80044080128f0062008022080661d0059f481d608043930090d080420d2db4005a080b7c1003008800c0800a8102e7c080180d78100010080c28f0002d080620496b401247e8b8c00aa080003d05285080520529ec003083d63c00180829d8b0003e483320bb5e803360800e1700a0ac800a10d418002404a970000c218ad8001e1a169c000208003cb00443880240800335013010803a01e11401d60816933000130807e49153c009c0804f6d0029a480402b740c00060805243004fb08002,
  0x9df90000a080404500060c8090047b1400a8213a2c00080800d550015ac800629363000229727a40078927b940024081a975000204803802b96c00760735a800ce100004706be4c80be080205107d2e0831a02418402d004db9c0072080061100dfd8804c0b2590002001aef0008e66c9b4001e03e5380032081518d0005ec80100800c8300207c802a0800d87085b60803608008bd47a6cc801e0db648007499b510013e08c6e4011a081b6af0000a080c00292a0001607caf40054080248501edec8054159bc40006225c78002a0801e250cfc9c819a0800a6302a67081240800df300130880a8085818005408001070124b080800325100028080107b27ce40828a032aec008a080078d0033b88022b6064c00241ec774000e3d2490001e08008410a453c8030080913d0002ec802e0800fd93ab078801e,
  0x4e4f80018466f98021c080028d0057f080ea080029505a9cc807a0800db7008728800c02e870001c080101f018ee8800c081101d003cc080780d1670005008bcd000a608000fb0800137313765002c03ace400422ab6180108080041b0c72f885522c146400360801807001898804201aa8c0054080157f00d8bc80d82dbd640040087688f0000e4802c08031b1040474803a7bd2c0003c4f62a8000c050bb00044096236d000028803a0810ab7002c348060080043f00363c808c0eb3dc00280804b3b0254348030af3344003c080010dde0fb48084ab2bbc003608000ef05b8c0801e0760a40018080049d01137c802a8d6d8000541093c80104080103d0059f0825e3b4e2400e402a604039a0800337332358809004d4a800185b2e88000208004d50381a4802e0800cfb2c0f8880329d2c7c00220802831002c40801808000e5080015d01d4910050,
  0x3bdc1c00c60805293034630801609b047900000c80560c5378003408d37ad000030804ed0ab7400a448061c00360804025002180813c027618046808027e309c258809802baf800e2080084101188c80120409e000380800f53295750804e0802089000c2c801e032458004612a344005a08002950800313028699007808001eb08003350222a900e4265b60001e0800469016fbc810416ad14002a0921b8900003880120800b8902470c801c0800a130049bc808608053ab0006a08030080006725f580843227b9cc008208002ef00e5f88018080dab300478880720800d4f03de24800808000b502d7948030043c54000c08000f108001bb05279d002a0848a8d000038800c080444500061080780774a0004608042730296dc803c0803d2d01116c800e08001e70800469020f01002227594c002677d8f0005aceb684000a081f9790009d880b408007ed02db40803008053410145e0805a0928c9500000c801e02cc70000c,
  0x8054e90043bc804e0800f250a846880244246b0001a08d144f0000148012080067f00bdb8802426bc10001008006231f77f0809804bce000480806b390199d08012032bb4006a2a63480042db75b401040800a7bb1e1f480b808004550081cc801e080d4e1001f20801808004ff1c8030801a0bafdc00060ed61000180804d5900700080b4080da7b00063880040b47b000de08026ef004c7480ba4169a0003e46321c00960808ff900900880b40293f0077e0800281895a1c801e08033b90911b88066093038d00000c801208005a7073de88020d39f18001001db3800144c83a0001e06beb4005e0862f99000138804e2ab73c00080801871001e1c80040807d4d0005ac804209bd900056080bd9b00067480dc0811f2d0013d4801279c338006c081a5af0002d0800204cfc4004c0ba03c00562769c80058080591700bf888008773af80036,
  0x84c9fd00011480144edd84006608144850003f880460806845011f4c801a08000a70d6fd8805a248f24003c0808acb0008fc806c04549c002808075a70003cc8072080008b0905d0806e10742c00880810843000ad4807e08191800140854e000547215b800e81c9f0800020d9c340136080f93700301881820800dcd2bc13c825e100006d4c2e68837e0db824005a08073c1000688802e0801093017d6c8006080297500ee208008050d10000408008dd1ae608806208001195e4ffc80b2080040f02a5a08006a6b47400180800ad9036b4c809201a3000028049fb00012089baa700009c80b408267bb0002048030128e8c002c0824c3d00045480400805e85002f04804a335848001e084fc4000c080f2a7001a6c801c08065390013bc80120809b6f0065b8806606566401ec08003b900f93c857803a5a400180f5b34002a01bdf001360804b6d0003848078,
  0x61f8c000808000e308000e5858a05001808010690052cc80585d801c0042080b69b00049881880a421805ee901a4401623d6b280058049368003608b089d000024805a080025f00a128805a08072d700651c80240801091005514802a080010f141528801ac1e14c0034268194000c08003f50d1c34802a294a20006808007c3005770800c080065b034fa8800c080587300296080580807ebb0087f0801808002bd0eb680804e0802be700150c803c080b501005a548002080013901941880a6c6e9040008164b0400b80806d61003a74802620c3300028080015143ad00804a10001eb03877c81d4b98acc00880802a8b00d7f480fc1a25fc00da04ffe804c0056e08000e14174c006a08009a32aa308801a080a1b700538480184f2c2c0028080055d01b2ac8014b2bbbc000ad6aef8002609278c003a08016c314a078801e08008510025bc81560800f0702550080d2,
  0x812173000270803208003b9010f24804c0e6dfc02c408013af01655481a60800043080006107fa810334306ee8013a0800313072cac80587525bc00500801d210017ec801206b7b0004605f604000e08000e30432e8803008036cd0014a88016080d60f0028d480122b363801b8081542b001868801608004eb00be4480083cc1dc000c451f7c000a080de4f000c00801208317dd0000cc80662187f00024080cff70016f8800e022564003002528c0024087af390000c480540801541155dbc802ecde900000c080bfad0048a880cc0800139027690814a08115e7001674810a0b4b680166082804500018c83ae0803a6300258080440805107003d7880184356080046080135700cb4c809e0cda0000b808000c1158c108050080358d00b690809a08007eb00ed0c8002080017f16ded880126c689c001e069718006a08000ef47085c803c49a5a40018081ca71000f6c800e0806c0500e8c0800a,
  0x800ef903822480160809497000438805408023c9003d8080e608009eb01166c804212ff7000120804e910101d4804007f1c4007845150c00260801169007850812c080004908000619c8ee9000a0800757008994801e0801ac911afa880c008001752a98e8801208000590bef14801e9d93380044467d40005208001b102e464805404f3ec0036080020900a4b880360805671019d64802a01fc38006208011c3002dec80124b3ca000820812ce5000294805c18886c012aa7f6700098046a2006b40803fad000c68804608316c900057c807808002570182ac80380bba0f7000004801e10ef1000882c1f00003208bc233000014804602c3d0005a08e643500003c8002080074b00698880521fc7f400a80800199050c64803c08034a5009774806008709c00320824097000148802e8665a4001208006f700505880389d95c8006606b24c000a0800d7966af08803c08000830bec808018,
  0x8f86001362ca0540060080ed2f00086480629e52b0003c0de86800280800ae514d7f880140801a2300a880801208000c50d816c80c095a7dc000a0801ca3000b88801a0702bc006002309c013204619004682df9e0000c031358000a6427ec000cb623a4003208002f93f46d8801008028bd00301880420c9ad4008c03effc0012081d6f3000418803402c6d0005408092d7000d38807208026650a69bc816a0805f65000f7080120801bd1004994804c0abcd8100000c80c2080156502a7f0813608030ef0028d48002664f6000467be04c00120803277000ed0802a02526c008a08006df016cf8804408006f7d38100802a0b090c04a4080092b01cda48040a8399c00260801b25001b28801c51cde0007208037f70031448036080d6a50031508060b21af0008c080047f015ea880060863671000064801c54393c000c0801f4b001a048044,
  0x53817c001e1a9718010aadadcc00646114e4002008002d700667480060800515002d20800a4dca540084080009d1c776c80d2080020b080022d018f61002c09306800180a79a5d0000088024151eb0007e04888c0048298e1c01720592200236083dabf0000a4801e08060850018c88036080183500154c804c0800c2f038b5c8050081012f002b0480660800d3f05fd988072080080f0045dc82d608024f50022d88070a5a278007e1428fc0024080201100ed24802427e28c004e08311f9000090802acbdf54006e0fd0c0001c0805aa1003888802a080abfd001644807a0801073007f40804c05fb38005408000df01f3808002026f8c00f479a184006009000df00002483aa06c38000240800065024c288046080af13000b1c800e139d5000820c6bf40008080c38300148c809a080248500067880c60697ec00f6080067f00ae3080de02079c00da,
  0x80048b0d08f483000c532a7000004801608000e90111c0811c080011508304880f008008294a073881980800d1f02df68800a0302c4002a5d4e300012088b61500009c802a0817380008d23478001602d1bc0006080009d029e50801208017a50c52d480022d57580034080090702cf408012082abdb00099c800802a07400e20811f75000b28804408005b31051c0813c2f37d800061761840038100004f22342c804802053c00340808eb100066c80785d243c00060805f27003048801e1ca21406600805441007434810a0808285006cf880dc080f30b003bd0801a11dbfc002808000bf07db7480121e1fc800120844d9100003c802003bef400060801f91001198804803f598000c0810523000170800c9c8518003c08013d9005ec0804e080452b000344801c0800293140514800e0281b0001e08000c108001eb03124d001008007bb012354803c2d963c01804ecf54003c,
  0x801723000de8800a90b1cc005a042ea0002a08066cd0031a48008080169f00c3dc800c0936f4001006e4b4007a0803b1100055080048c155800240800061080022307620100e602b8040282080553d002630804e1d978c001208003f5003a908004020a4800b41fe300007815e0100006080517101aba480060802acd030a0880246fbfd000500802d1f00299082100800b1b08ee108388080128f1417e080300801c3d00168080120800a1f0af47c80060251d000c81d75c0002e08003b90e17bc800e354518001008013ed032208802a088bb4004e25f4b80026019ebc0004731cc400960800517847698801a0da3140018ac34cc003a080010f043da08080382ea0011e081257d000e7c802411718c004808019db004e9c805a08008ad029148812808006fd03d5f8800a335cdc007a5fcbc0005426be38008a080032b3e447c824c,
  0x800cf1005034805a03742800360810f0d0018b4804208011c5012f78801e0803bcb06423c801a0983bad0000288016098754006c037f8c022a086c0950001f08012080064700258480c607db4000460cca7400c808007cd013d6c8030080243d009fdc803c022384006408006cd0025ec800210000135642808034d8307800121e4bb4003c0814855000bf480a2125da8001e11a80400500374cc003a61e10804be03dc6c001c5f4534006c6785f40018050754005017300c0040080eb6f0045b4805c2d9b140106081f0bb000738810a11a1cc01861edcd8006019781800040800017080003d1d75a10068038ed0002a0802c41008b0c803004c40c004e0800e6b006a4080400801bbf000fc0801279599c000c0800a7b048bc4801208c39a300006081640803d91039838817826074802d808024a1000bf880a04bb9580008,
  0x8004e111880080140836107000068802a156044008a01beb0003c0800eed03bdb8811408fbf0012c0820b5b0009f880ae04dcbc00840654dc005a080038b040e2080342df288008a08244c000c5785ec017a0804a39031a88800205b03402da0800d0f00552082c40814329001d8880126e898c00020801b590009108004239c5800bc080569b004c10801e086d9550000ec8034080224b00078c800e0825ca30000708006144f2c00225256600362100002f608ee4802e100001779824080721058f400621e71380094082ab51000870805408020ef000eb880140701e0006a080beb50002948080c40814002a85db5800942963700024089868004a0800aa97fd0e480f624ca28006008004cd00354880c608005e7006e8483fc0810e8b00019c80a2080181d0282808016073b3c005a0802531000660800808001df9f1eb080580ee3200042,
  0x80159b0661f0804865ce40000602a56c005a0800b2303a480800c080729b000748801204414c00120817d11001fa0802a08eed3f00001480466f9b40001e08006170f747c808c080a56d000334806408003730814d4808a0277b00390130bf0000202db4400248a53840016080075101f068805c0db7c0002eaa5b24002a08000250a45b08072365ff4007880c9f4002c0801fe70b3ce48042080d2fd003be0821608001fd084944828204aab000162a53c400020801b47000d0080400800eb1042480800e0800cfb0042d480060802ae30b1448804c081545d0027c08014218fa801e6080018d9d48c4812a0c8a480036080c6eb005ebc80600800295080035b014a6d00201fec9400f00f107c006606092001482548b0000c082b0850000a880300ad3b8002aa62dec004e080b4b5000348832408017950415e08026080c9eb0017cc802802b1640042,
  0x120700000c1dd08800460800cbb378ec480080805dc100ef74805e08e722700003080180800269046fe0803608866fb000054801401ba64000a0d02180044c618d00090023950011e080035b08003ad00b34d002c087e20b00005c87ec08080a50006dc801208009fd03598080120800fbb02b8348016097ef0000208cfa8700001c800a042a380020191258002e08d9a8300003c80440804465010e4c800a01fce0000608000b30800185026f65005a084f643000120803c034608000e080445102d88c803402e19400500801e2b033644801215ce60001018c840001408264070004a8805e080015b0fa02c8180205e0c03b60801c1313be30803a08015bb003e94800e1ebf6000400801619001ce080020801369000c44802a0a1ed8001c08008ad002c10802a1577f4002408053ff016b5485280800bcb0b4d1480140800f3100128c800a5e48c800021a20340028080134901485c8002,
  0x1a76c0026080007f024d60802294cb84019e08001bb102ae082520800df326759481320877bd5000048826c4807c000de080056500850c8052080087107bea0806c0800a7f00958880260801d09054d648066080013900ebf0804e081f5d30000c48006080040f008fc880048a39c000503604600016080011921e88c8014085cdc002808236e1000384802602b490002208003b90111cc80083e105c000c4315cc004e6b12c800540803c6b009800802801cb3000a806a020040e08002cf576b4c822e0809da90013c8805c08000b30340d0801e080368f020c74801803b134003c081e99b000bec805408001c904b10c802a080055702f710803a080047f5bda0c800e2f50c00016982a1c029a0f7da0007a081133b0009148042080014b019fa88004085390b0002a080660828b97000324801a082a8c90000a0804e08152b70002ec802a0bd3d0003c028ac8000a44acb40032,
  0x8079cf0069fc805a0800b7b43300880240800089036f608014080283d0006b8801808000c7080011901ea59000a080801d0002dc802c3a0814000627b3300024100035f460e38c02a08030df0051ec805a0849df500004080760801df5003a5c804476f93c005a01e3c8000c60ba80003669feb4004c1b10d4006212f8c8001009a488008c082204500008080040813edd001bd88050a3fe68000a08001a508001cd042c5500324abde00048080075500497082d008002c5c8f0f0844e030c9c00207cd5640042081604b000230805808007ed3704a080542a3dc8003008007795049488014080184d0da1b0807008001f3014c7080320879d4d00007480d2080ffef0028a880c40809f91002b8080060801615217ddc80aa0801edd009c20805408004fd003718801602a3b4000e326830002e08023a7007cec80440f4aa40046080b2a9000fc0801a2b1e9c001c0752f400741634b40040,
  0x8eb89100001c80e204c6800066cabe4c0044167c2c00400800cf70bad14809e3a105000121d9ad4000494bb9400380800a6782d0848040544b0c005003e8e40036080402100fec8802453950000060812c6b000154800c080181d0055f48096080267b0020508094171c1800900800d8d001a28801e080017508237480180806aa30018e4801e0800b2900234080d41465b805700808b0900635880280801d2102bd28802403c66000060802e5b00912c80060800035080067f04bbb90002080a76f00031c8016215cb800241455f0007a0809c230059d4807e080017f69ec60801808076db0001f08048185c20009a081443b00059482d0301b2400c827071c002208001cf031c9880081c2f28005e0ab3b40014080038f1f045c8078084e3af0000ac810008000b508002bd039fe500660a67b800b4080019101b7e082a83bbc9000240802b99000a488006080077902026c8190,
  0xf0f900018080006b027660804e0802b6908532c802a085c273000150806e0802cef01b344805208002410350d0804e080107b023994800208945000a6086481300003c8036080127d01a8c880f60800f1700cd8c81ce1c35f0006c08047a503e508811623fc0c031016752c021e08063b3009610800612d0cc001c019eb400860801d1b03b720803cbad058000608004c7500f5c8024092d93100002c80d802095400ca02b71000260352b4006408000c13c59c480020801ec50007d88042143fa40064036294002c08477c007e10352800100806a6700d87880563ec7f4000acbbc6800fc24e5800044080072700e6c880f402f430025e08184f3000924841c079684001012306c002c080c8dd000af480102daa7c0042080008305d3008090080016f241ce0800e164314001e07f79800060800d870044ec80100ba5ac008c,
  0x80006b52080c801e53d22800bc0800ad9004a908070072810001e131ae400360800fef0139388056080095f77e6fc804c080f773004a4c805c06efd400160800373027de08062080161500b14c8012080023b0398c8800a08003e501a25c806c080144502be248042044aa80060080141b010c988048087491d000048818808020b9006ef880fa08176b90003548018b0e0440072080080f007920804e11b14c014402fd54000e0800a9f038020805208000c7011e2c80120d4028008c23a800002808003c708004bd00a711005611c99c010cbbc1ac001a0804bdf007a488018080827b000338810e06518c001c0804531000ec481b806087404da20d47000660230d4000490d7ac0014d45e740054080364f0075ec801608001eb4cf8c080060b8fec002c01a0b400ea08019990072688060082ee790001d88012080292100367c803c79a354001c1a5af40012,
  0x8004270041dc8014081fe3d000794805a08030b900188880b201bb4c009274e580007e08038990004c4803008026c900b3d4802e02950800120807efb0057848006080065313a868803c08051a1003ae0802408010a5003dc8808c0281c00112080b32700836480a2058bd8011612260c0546080d4930088a0810e086188b00003480040800509005634800608be6d9000030806602349c003e08072170002788012080615b00085c80c008db5c0024022264001603aa70003c080045503973880026c923c001c0800a9f007fbc801208000c501f3988078338bf8000c042810002a08007eb01cf148032081048d001b988016080049d009ad4804439be34008208003051b38408012080101f008d5481b2447e48012c08349bb000220820202a66c001e080013d05c0a080060802c59000aec8008080946d0005cc80c60808fab0006b8842c12c16000162c2644000c08007f700a77c800c,
  0x11dd48001c198cc000960858fc00e6085375b00009880c408001f30219c080bc09c4a800a0886ae8006202a22400160812a73003768802608006fd4b08fc8058071874001a03beb8000408013d9004860801a04666c000608001677ad6e0805a08013df00f94c8070080c3250003b480de795ed000300897ab70000308486080786d00567c80fc080207d020b44809808000c70578548006688d50003c0800b150042688082080c9bf007e5481ce1a7a6800125ab61c005a08008a56075c0803e080606b0008ec80241598140054081c17b000404802e083466f0000a8802c651be0002a085d817000194807c03132c00140801c8d01d08c80a2080f7d3000118805e077ba4003217dc6800a0257fb801280d22a8025229d43c001e3d521800420801c13002e5480b202ba10009002eb90010408171130000b880a0082bc090002b88012,
  0x800d13004cd4821008024b5057e1c81b00801aff010cbc802c08190090010948046067d88000e0627ac000a1fc4880032081b979000afc8024082155d00028480ca0800b2311aa0880180812bad000ee8801a9c78f4008407c9e4000c08964310000f4801829f1ac00f4068f64019a08002ab452e48843e06323c000a20b518000e080575f00040c803a08009fd3e43d8801ec8399400320fe9980016034aac00e6080179b0060d0826a0800869004f4c816808007f7002c9c800a09409800260801229018d4c806418f30c0036081ca210003a8801208000bf057ef4800e02d3f8002e0814a6d002184803c08001f30800611011f1d008a080008308003a9090811001e292dac003808088fd001da4813208000c1080077901310100040808c17005178807e51dfec002008000890f3ddc83c6085d02b000130819e35536c000a08002810dfe6080483d047000542d1a28005c080175d033310803c,
  0xcdde8c00240800185437ed48026080076d0075a0800a0800ceb00789c800208029a7009a8880760801b6502f2bc81b80811c5d000e8483421ab67800240801b2f0057a08028080087105a6308072865aac002a09673b100001880ae080172301ffec804a25aea8003008041330004d88012080009770a1ec80100801d7b01554c80140cd9fc004e080074b0cf88083d6081174f0002f480060243d800300800175013098801a186c8c003a08000950c5f408002080c71b0020b480060803c010027108034085b79500004880780800f2900a0f8805c0830b4d0003a0808808000613fb3d08050080c133001090803408045f50010c8800608037ab00045c805a080077900cf4880360e68bc016a06e8280178899658010e02ba34011a08011d7072af880b40800b1548e0a08002031ef4002408006df02312c809a080e46d00042080080257f000340917845000018806e0800c6d0067948042080045d006ec8805a080c01100080c8004,
  0x33946000ea0408dc003c305a44004242b210001283df44008e0801223025cb08194080025105da2880ea08051df00272c81420800049080014b927931001402a4180022083e7f50000e4804a2ce130005e08002d71969a48078080065511060480308b3cec000e0808d0d00e48880180805507005b78807811cf68009a08079b700024c80b60801cc905bb98806002226802b00eed5800140886a0002809d0500006086326500009c803002f76c005c08035a1000fc4808878a1f401100804b3b000af48288081fac9000d3481da0804cf300ba28800408055c9005310806008021af0cfe1080121404cc00840845ef5000084803607fdb80020637108002809f678000e3e22d4001021519c006c21db24000208b57ab000050801205b90c029a1602f800be0800ab500f8f4800608007db05d570800e0811e5d000d64803a080001f2400008066,
  0x5237f8009a0f18e4000810e224004c080153d00c1bc8054080cac30004148008080013908003e5018f4d008409ecbc001e080065b027670803c08010930012c8804c109020006802c17000889b40c0033e03716c035e080021d011b98803029b3f8002008025cf0191188018255458004608021c7023a84810a0bc4f8010c02da80003e5179e4001e0800b0305b748803a08000a7146dfc801a0800b510a83a080540805f330003c88004611490002409753cd000018805406fa800008080002f05b4f0805408906610000e8800a0804553000f6c807208001190fb0d08048080024100d5c0805c0800829002768804603d1c4006e0b29a000127af47c000ac3b0b80002080240b00079c8058059394000e0800b57247c188018dd2a78007009067803c0060a680192cef5ec0020068594000a22725000320851ecf0001948006,
  0x80edfb005f64801e08004e17c2bd0802608a6aff00001c808408003d7011d64808a0806ac900792883900528c804a466f5c000ae084ced9000044803a080242911da508044059648000408002e30095a08006080006b155364803808057a100037c805e0806d99002898801e572304000608017a523bce0800603e88c005012dbbc003a080011b080021d0101410014c74cf800040966f0007811c760006c080015108001cd0dc0c9002a0800edb00599480260800641046ca8809a080358d063294800608071050015188002023f2c005208004fd0348c08090080430f009de081820801223016cfc85bc080f59900206480b00255a4003c09970c00160b9460007219115400c215acb80034080000b5d7050805a01a69400989bbaec002a0e25f80088084dbc300034880021e1214006c080416500080c801e5ec13000340800047080032906dea900060808a4f013ddc803808001fd02cbac8042,
  0x830ed70005c0809c0813a3f000848801c080149900381080d20800d8b0480fc8014091cb400040804c07000a5c8024055074005a0803d0d05bc80803c0800265026e988042082534900050480720800049080036d05ca6100a4080ceb7005518803a02252400aa0835051000050801c08006072390e880725b43f4001a1c61c0000648ee04004e0801b41019fb88048080100f05b08880be0810be5004fbc801887ff9c0006c29eb00140080055d0aec10801808000950398e0802a04def400480aacb4008eca12e0034e0947dc053a0802683000e708014a3a3f8000401bf60000843cd300022090ec400620800db7018ab8804e08000a308007b502803d003410068c001e08017f5056328802a1c85dc002c0802e25022f94804c080245f002ebc803808047b1001964808e08045bb000a9880aa111fa4003aa30c5000260802e0d01825c80725b40c0001201bf940028,
  0x80b5870090f4806c08e59eb00004c804c0867e830000e4802c08011f5006c7c801203859000ea082ef7500030483fc01b96401e60801df5004fd8804608006df03816c805408019fd00fcfc801e0802d610377b880261130bc00ac12cbac001e080040f1e52388080041d0800700800af300637880320809a4b0006ac801833de2c005409f94c0010a830fc001406ea440022080003548ab0080a2080089b002154801e0800047104e80807e080135d003e1c820002b634013e1097f8001602b134001a080368f04d43880100766080006084a5af00012c80300249cc004201ff9800240294f0000e037b9400400803c01024c54802a080075507206080b40804e0b000bb8808002724802f2c01b6c035c02e3cc0010724704003e0803469005b408016084311500057c80740807c810064c480820805975003288803e2e0fcc0004032b140032,
  0x800f3106f51080600f96f000309d3350002401be280072d94814009208032e9000ac0804c080e8db0054d880020800b110014e4801c080026b44f6c48020a62f64002a0545c800286e6e08001a080112700977c80dc08001cf0131dc80127993f800480802875004218802008021af000bd8804c2c9fd0001a088ad3300002c8054081bc37000cc4822608005d100cd68800e135b740048081015900109c80942625cc000608349610003a8807a307dd400b8080065b14cc7c812c1c4b8c0182080025108003b300f3e9002ad8edbc00c40800ae702b554801e0817aeb000630822202be0c002c02331400dc08533c90000fc800c0805f7b00099c808c0803c970008848048093e8c021a1a0388002008007b50030b8801208007611863ac801c0805a0d01d8d4803c09267a50000248006080f7bb000108802c081aa410013f0802a080092500472c80040801c5507107c80180d95fc0074,
  0xf5e540022080a63d0080d080146cfe180064080017b00afe0806c080240500b9288018080783d0003a8801208005cb06b4e480421a0f10005c0800c9531e18880340800af145cc90802408025930071b88098051a18001c08014b70313e0801803579005940fb0b8002058c0b8002808000ad08003f1067e4900d408013f90011b080422e507c001208042cb016388801604115400bc08a80d30000ac8090132ba4000698a458004602f5ec0002080023b01fa68803a0e53a400a478d664006a0802b4b034308804a166ff4003001c804000c0840a410001dc806c08177df000244800a0891c0009e0802bf30cb2cc80180802ccb014cec801c08002510886bc803e051aa000a8081e90d001310807008009d900a0b0804408015c1009f8880c0080405d005dc8818c0800f7f09fd70822c023fb800e00804d2900e048840c080017502a66080360804cfd00072c80180805e390036cc802a,
  0x80c7670001ec80120801f9700076880ba08003b900431480180a03f0b00000c806037b1ec007a08003d701856080043267180024080c51d00609080140790b80078100298005a08018d7012c8c80702c3ebc001a08f0d0100001080240aca0610000088064154fe00056080de5900071c809a08000290f2280801e04faac00362943a8002a08000e58ca384801e08022730789d880080800139d69fd880469180e40006080082304d0a081509f150000360800bdd019c7480121132b0003008051df02fdf0801e0769440054080079f0add6c8072099858004204ef3c00b00803c8500058c809a09309000561f421c027a040530031a0800a81118cdc80063749300012082e72900007c8078076de400c608017f504f970801e1b180400301eb29c00b408000f10997fc801608006d90c648080200cf3400190080120d02c160810a03976c003c,
  0x8b3633000048805a080e6ab000fe4804a15376000520811be1001254805008006650029e4800a08001cf0518e8806c18c8d0001a0801aab18e234819207b1d8006412a4d000d40e1ce80024080aa17000e20800c5735c8003008001151847f88034080006b155040816a1840dc00be080352d000b10835005a230004608000a7a98fe480144450fc0016087b245000090800813bfa00004056cb8000e22de9c002a08001cd02f968816044efc800240622e000b001a08000901abbe0002808000e340dd3080f0080038f0630f0801a080296904aa3480d2023fa8009c5064a0001c08026d5003ac880241ea92000120802c87000b1c800c112fd4005408066b50009848042088d48d00004880140806317001610801e08005151873048108080a5e300999483300800ddb01fdfc801cc774fc0042080849100efe881ee5afae401aa080115f05e0b8802e,
  0x3fcf00012080038b00bdfc8006080050b26dd208006a9a574004a054340002401ba5800780811b21000fc88106080ad3f0006e4822e01e960002c08030710457e880040809e2d000e408002100324000a080034700f528808c08000590958d0823a081039f00017c8004230b740558080968f00801c8014d6479400600a246c000408008bd69e094800c080247f00105c800e080191b00fac080101423e0008c2542a80024ba61c00004080465d000948805a4d7c6c00140811b0d003784801c080332b00237c8060061644009209050eb000040806c08033ad01bf28804809992800466b80bc003801e2bc002a080f68002408004cd03efc080060807ba9001dbc802808059030213fc80324ed28000180807a69013d5080402cb3b0001a08433c100011c8022087e79f00004880080385180048c9212800660801b65056e1c8010044c640012,
  0x8001eb7ccfd0801818ebc00052117d44009e505ba0005a1e1a6c005e02397000300800fa10011d080661b0b64001e029958002a0ada54004e02bc68004e093414100003c805c20000073f63ec8102081267f001cc0802a0800223078cf48028081b8db0001bc801e030c60001208001e700e13c803c0827adf00083480260e7008001008020a10172088086bd16fc004c2ef764004a01b0e0002e08002ab08006fd008d9d0012083ec7500012080d208014bd04083c807e08002411d8e008174080c8dd0087788008064b08001008004a900b5c8806c01cb30018e0672140070080003b106adc802a08000b30f2f40804205805c018e0802329033a60811a08019b502cc2c83106388ec00142a30a400900bd8cc000c03db1c0004080036d04cd048018becefc00e008002951dc63c8028080011900cd44805c0731bc001808001b7009a848016,
  0x801ca301a688808401a4f000020479cc000a0a2228000c08092a100036080e4361a58007e613b6c000c0801d89000b7c80ae080064d1e5d78804a01cdec003c081c54f00127c800c094cdc00043edbac000814f14c001e080d50d0001d0802e0bdbf4000c080004708004450a38cd0012082bad10001388056496f34004608004eb008d60818002eda002be1c866c01e208b3fb7000020805a02662c0010082737f00039c82661654c0004c2475a800680818f370001e8801e07e8b40066070130006004ac90003a2136fc00240801e950629c4803808026cb0019dc801e0deff800a00800373029658800c0ce7f0006c08003a90512e8800c08568af00006080620c2e84001208000a703d198844405f05000287fc9200030027e40000c08053ff002328807808230d5001338800208009c70022b48052115b900050,
  0xae888000e12fdac008408002bd0097ac803a0801bc510dac0801e08003fd08007450044c500240803437008cc480680819397000bfc807802afa4002e8011e0000e08003f50073048006083797300051880ba080c763001714820408508401a801fbb402ba080259700eab88028080988002a12a4f40060080cb990005dc804e4e6cd8001a0800f310030bc803c24b384002e336210006808029030408e0803608622270000c480280800359107f1c802a08004271102b0805408db28000602f2ec000c89f34c00242dcfb4000208001b10098f880580800d211ae9c880b008300d1000478810e080015b02b32480222acfa8002a48d35c0032080002b1072f08028080003506b94080200806409000680804e0800e9b0284ec803a080634f000450805c080162504fbc880a822313801aa0fab740312080002555e2908244083791b00007880e6082136b000104819e08027370109608004,
  0x800d870048bc8028080156b004c2c80022d2960004c03601800180ad178003c0809467007e60800c619c38006c0803aa50003f081e8056fe00250080c36700318080240817233000828800e083002300082c801208000b3545e488082080112d2a0684819208208cf000150801e21075c00505f5e44032a77fc600150080014b0f0200800a7c2264001a080161b0d9718804c02d960003008016c3053f40808c080058103f928802e3953ac004208010a5006f1880080836c0500045880400800757016338800610bb1c00b003e084001c547944003008029d70041dc806612e92800020458fc00be085cc050001c882760800f0b002a3c8030080a7d70011f4803c0b7eac006201fea0004008018b90518a080680c6c1001ba0800ceb04e714802a12a4e8023c0b18900024080170911ff088018083c9350004b88004717210003214588c000a,
  0x81a0290000b08018bab7800010036ae00020088ebd70000a08052833ea400247c9b0c00060802bfd009af880540801931034380800e08b3eb700005c80280621540012080078b007170800e4f6acc002402c54c002208d64f900001880b404d1600006509574001e0801ec50008e88078080019900a488805410380000180804d2f0160b0802c08032f300333880282340a80024259b60002c031a1800484bc848007c08000bf0d41008024080025928e228806239e61400fa081fc0300060080de0b48c400740e225c01900801c81009bdc8012080a0b7008f8881a014663800b8851a18046a06812c000c080990d0051f4807008321730000cc80320a2eccb000008801c0800067101d00801416c0880030080c3a700080880400800a633e6508801e08009490262d4800808087f700085c8066080142f06712080c60545ec00ee6a60980002,
  0x8109f7002b98801216193400020832d950006e080040b4cd800180eb3c8007a0800443373ffc808295d3f0006c08173b1002da8808408074a70002d0813e9e5c2c014609ccf800426fd114012625716800a83f3758061e0811d67001ccc80460800ac10322208002080a1fb00bb948034080762100096c80260821641000398800c0805eb7003230801c395c88000c080e81b0006c08020080016108001d300b501002408000a302b688803c01c340000a0805617016a948014085e57f0000dc800420b0bc0038615fbc005808047b1002a54804808001851aeb54801e08002510c8cd0815e08047cb00080c81120d0230000e86f97400220800509004890802608000ef01eeec803408001a3009f54803c0f834c000224f6e0006a080007f03d1948048095e5ed00000c818e652a200016081ec470005ac800808001fd0d811c804e0827e51000ab881f003cc48020c0805945007d3082d0,
  0x5bb3b80096081248b00050c804808000fb02497c801208027950204f88034080569b00372080aa08009ef00464c8010080526d002724804e08022e51331d0800c0800b3f010248803229228c001e08011a10089f8800c080038f78584080c60800071080011519cc4d001c08002f97ee994807a0d8d8804da0860b0b000074805a0801849003d60803a08020e303f534802a0803ec3000a98802608034a501057c80b4080043f0103c480345064cc003e08000f14cf240801208cbdc004c2a27fc001e077ce8003e0852cc300006480400808f8d000e1c8006200940003002dde000060fe6ac00500800b7b1c10bc8010080663b0006cc804a08168000962d29740004060cb40162080e35700172882000808b070035c8824a086272b00012c80c2080013d05cff0833a080009508005d10487ed000c0266ac0032080095905d28080662902e4003a080085300a5c0809e57682c004802c83c001e0381680058,
  0x6d47c02121626880088025ed801160800f7f00121c81245c87c400360c1248003c08000e9080017f021601000c080550d020d78801e1794540044a90c6c00487211a4005e080015d177a9880260805c2902ca4480100803e8700069c804a9390e800ba0337e402aa0d3b30015e0800c5f06d09c80b210ffb0001a04a9b400220803ca700ffa8801807d9e80110549148004e083af6d00005c819c30d674006e03480800245a18100076465e1c00380805d310007b4809c08004e10b3ac480dc754fa400300826081000f0c8006599238002c3490a0001008184c3000300818c08012bf0062e8805c08020890044b080302b2550002808049e1032280805c0800d87029b88813649160401aa0800977006438838401f500014c1ee7b8000402c0a000063e99dc007846788c00320800c89009100800c,
  0x154ce00168092a3003480803229004bc080380800aab0027b08036080098586452c80220242a0002008021950672a080701ae38000141fba48002408021dd0024b08136a295c4007803105c0014080042d1c232c80fa144ac800a43f3fd0000c622bc8000604822400ac08001d341394c800c08008710048fc807e0802fe7009240803e0801f4b00082c808808017770188c4800e350ed8001e27513400e40e8b5c001c082e1db0002c480ea0800be10048188146080a2af00019c814a080005308000b3551e59003c0804bbb00397080543175a8001603d08c003c080333500390c803c45c21c00320846a0300003881540831b3b00006080d808e170007a08eda4007608002e705f73082de023024001e0a0a70f000008805e021774004a138bf80034080024b00a3e08032080c8530017b480120802605019d3880100802f83002358807808179f5000798801e,
  0x801ab1000b08805208004070cc5f4804239a080001830fab00012080017b01a06480d4080f9b9000164800a0800a9f00675080800800713863e10800a03b2d4004e069b4000149940a80022080721101866c803c080082700426c80e0d5c704026208d228007e0800223033204806ca19e8c003857e86400040802ecd0040a480120800293008ef880140800751018c408066080326300ced4802a08009430054e0800a0809df100060c80860804d95000f808084100006535b17883d83b268801f808388090003b8802808075b5000468807865f358005c08016e51fcde08022616d34004a0808675003478802e080055d4e723c803c3ce7240006161778001808031db0032e880502d7f2800e4092e92d000010803008002a103eb70800cbba2780058080024b1522c8802a08003f502279480121ea050003608046c90003e48012080a27d001020807ed7b68c00c808062510004fc815a,
  0x65bf8000804c648003458c7d0008c12e878004608004c700db24806e26719000340801b9101648880120802987000b7c808ad36bf0001e0800a6712b8ec8006080059f03250880244416000050092fe00040a39fe000380898f000b8173100051c0332880222080a49b0041c4800c357c6c01b20c063800be08003c70d31f480362243a00050080cbc3005180800c080085f00278880960b890c0012080029308005d50098190018055e08000a082589d0000e4801a080d199000ee0802e2a5c7c002c0cf82c00600edd6c00a6540420008008c5513000020804c081104d000fd8808606d9f4007808044c900218c80f60807fcd0158e0836002c4e0001628aa3c002c0824fbb00064c80220800277080049d0064f900420807dfb00174c803008114b9000504800601df28006e080ba790025548004080017510959c806686047803c8,
  0x1be7000960801df50f2c0486fcc7be7c00da0b9c0800fa080788b012da4803c080e6090008ac800c194e7400386836b4000a08001d3080026503051100660b3b8c00020803afd00b84080120863d19000104801601fa70000208cabc00061e91a00070080017b00f600807e9e50a400740861fc300010c801803a1d4001e0896f47000070802e071814008c0807a270019cc8024135efc0012214370001008a3300026080149f037804801e080077300dcd880660c6adc022e66100004f808601a50001108054080cdbb0012b880720825a470000ac809c5715dc00280801c33005c648024081c3ed00033c80560803c6b00057880341e8ee00048080307d0008d0801208bb9c001208003a103e32880e4080072731c500803c1309f8001808001c100e2f8802697facc003c080b465000884802208016db025770808625251400840f7774000a,
  0x9e14c02980830aaf000264808a08047e10006008078080065b09813080e40800061b1f378803208b37c500006480180dad4c0036d347c80028080babf00b118801a080007f103444800408005d5003f6c80ae644fa00032080042d00803c804208009f7004868800c0800a75003520803a07827c02ea0845bbd00033880240804b650004108036080982900a9cc801208009d90274408204080ce93007ef883f657647c00060800a13002ec0801808f9271000010806a08011830012b4801a1c49a800047b3f00001a028f7c000a047c8800540c135000240400f80006602c640066043d70000c0312a80062080010fc37fac800c06a69c006a080004f08000a7081a3900801cecf8001608000bf08005170411cd003c863db4000c02c8ec0066212ca001b60800fa11b46a48012a9371000500540b000160800301080042501b45d00066eef98001408056330248908010,
  0x80594b000f5c80900829bff00005c8042c33cb0005808000716152a0800608da64d0000248048080163300189c806c03228c0048033cfc0012219df80032a4fcec00be0830580068b06a98000a08001611e809480420707d000fc0800aa90025088098080089f016228801089bf0800c8147c68002808000711826b8801e080064101592480060800b9914a54080f008447070002a080a8056b5003fe080098f2dc8bc814408132830011cc8048080076100dd2c801c0878e05000024800c091067b00003c80480802f81002acc80020d89b80040080241700073880aa0cb02c002a31ce5000c6080099b01b424805427bc3c002a06176800600dcd9800400803b230010088024080058f28faa0802a0800c9d0041c48014ad998400340b664c01267e927000c808017ff00ce60804801b530005264e174001e283650003016977002c6,
  0x8000a705469080ea088629d00002481500814a2b00032482b84affc4000808002a100d8ac800611e79000182d75a00042080ac61001c6c805499bfa402049bf9b4005481ea8c000622bea80058080175d0948a880a20fdd34001408032d100137c804c0809fdf004254809008065c5003d148018b01e34000c20c57400140804025000424800a080020b03a7a08002051f4c0076080071f04c770819a0801f0f0011e480b812cd2c0374080017f41dbd48066087524d0001b8800a27a68c000e080d4b100861880c4080000b6021608048080018d701a30801a2e337c029408065ad002ffc81080800269018f8c80480812649000cdc8010080019905904c8072080009508008ad01c291004e0806e3b0038c48006128148001a0dfa7400460810cb7004ba8806c080151f091ef0802a083ef5700005480d808016bd00fa8c802099b1ec011a081ab9d001f288276081c98d00025480220dce48001a,
  0x22c34001008023d50080ac809801cfe4006a9818580050081289b000818801e08016d900268c80889b9994008608018d712af40820e0802c57002eec81c20800e7503e9a080260802e25000d1c800c01b08c00420800eef379df8800c08080c90150a08136038304029c080946700ac6c8124080006d08000d372b97d00560bf58800640812c250000c0800e0f5a34001004013400ce080011b038758804e2a226c003008015bb00409c8070080d9f70004a480a80801b3118a1dc817007c8d40114567554010865c3b400900323e4003a080259300573080300801b6b0055b0802a080092345f81c80ae0800a7b26c40080ce03d1440220021aa40204995994001815d7340090080085f00237c8020080031d0226b4801e056f900016080040908006f100498d00260e6488001c084ca29000060807a081b30d000d0c800c03c2d4001c0824415000b7c807a0801fa50285e880ac,
  0x98ea4001e080008bd0d838819e080833f00033c8266c6cb000070080008301cf20803e6524cc000602eee8006a12fd8c000e0a5703f000008808e0800ae7004efc801208002419da1d8804808da6800140801f75000d7080b208a0b40020080b9a700259480300793b400640804faf0020f4803e0800cb30011a880be21a23c00140800199013e5c8030080002f080028d2ae17d000a08006df004890801a05773400e445991401fe24e0f800de08001e708002e3041315002810aa6c00180f5c640006080134f25c5908060080015b03f750801e5e1ab4005a20d5a00012080006509507c8006080028d034a10806202b0cc01c00800b990024548188080062b084c34819c0801b7f0682d4807e08002090236b8801e08016d300d6ec801e08005f3014730803c0803457084dc880a408052970110508028687f600014106888001c08008bf09e64080243785b8006e080063d0082cc8060,
  0x2fc3a4007c08916c04bc0801993000bf4803640a238001a080008908001c92562dd000a08014cb0087008026080095f29a2cc802e080125f002e08803c08000351a0e20800e2e40d4003605f51800060815a690011fc8022085710d00004880140917751000020809c0a8a5800104b9ca8004a0b7c4400780801ad7000b5c80e80a8624000ea3d5880030580b0801cc08008cb002820806e08003d707cae4801c0800f0b068e5c808008063ef0022548016080096b00ee20800e89045c01d408001cd275e0480e40800647068bdc8138080926b0004cc80c60757d802ee080f001001694800a0805a0d00061880360801a1701f65c8018c6e58c001e09412a5000030801e080751f01929c803c02a414005a041928005608056890003bc801c08059e900465c8012080065504146082489dbd300004080db85000588801e0801979179ebc800e8887f00006440ec4005e098d7f50000188012,
  0x8001cd080042d01ee890174085d8830000308084098538000858baa80006bb8a4c00040f63cc003008019ab0008ac805a0800c5b049110818629214c01ec0808e7f00836480740806b5f010684804208002ab0e7a608118087c0b7000090829a1a877c00861bc9500012026bf400164424a0000e08001f70800329039a85000c1de73c004e0483100010c0711000b001fdb0017a08002dd08005b3007835000608030df017b30802808054f700be8080e008295b7000340828008001f3324e40800606dd640078080088302412c8060080028d00f99c800c0800a9908cc7c8050080384700a6dc8060080096b0790fc8022080199900d0388032036d34001003d52400360840f990000488032080303b01201480120806bbd010630807008005cb00b7f080f85b4500026e0803a6700267c815685735800380808353000208801203434c00100802cff005c4c80323dc2e00010ca8b40000e,
  0x8018491ce75c801e02f0a0001a03c15400340804b0d00449481ce080709100c2e8817abbc40402600801bbf000c1c800c420a9c002408001eb100c54805438023c004822e80c002209bdd80036080357703336c812c0763ec010e0980b800c80800f53041ba880a208086c500046c807808035d50012c480182bf7ec00420801163101a40802407e47800042f4c90007405282800180802a4f000e78801019b5b800300b9bf800f60800cfb0603cc800e967930000c0808acd0011f8802208001cd43fefc800e08022db0850b880421d9f44002208000add322d08032081f369000cf480a60800ae70d2a2080300800065080010f036001032c1fa828013639380400b03e29340040080207d013bcc802605ae5000dc0801d9f003d98811a19ea5c006e0815aeb001e58801e100001341308c801808003b91c8d7c80660250d0003c1b52d800a0,
  0x30ea6c002a01ad7802240802077005aa081bc080024b068a2880e4030ce0001202dab4003421b46c0030080025903843c80780800b9310cd04808408001a374d86480b40cf234010a08004b14e0a4080e20a569c00060805cdd00087080020800335080035b02144d001602eec0001808055b701de508014937e880024c215e0001221e7040010093781b00000c80020edc38001e080497300debc80be080007108000e504c4a1003606c6e4017c027a0c027c08423af0001f4841a080375d004010813e0805c3300545c8046081f9f7000198800e080bb4300910480520800b032d3798801208071050096cc80302b16dc0048567e04001a08065710056008034d3b738003008019a30079f880481000029072a38800280075c001015ecac0068036ddc0010080035b2b368c80920cdbd000600324b000700800f4d2a02d0807e08006830025a48060048a8c003c,
  0x80003d08001677dd2f1001c0282780002080037700427c800401b1140024080013dad1e34800216e2e0003c08004cf0474b880fc042670001808b433d00004080720813fcd0000bc80ee080041b050280805a0800125492ec4800e08180a30000b0800408043c700b718802c068930001c5de508000e1de244002408024cd002fe48040cbd444004e0802cad001f0881380824b9f00055880c2081c8af0000c481a408027ef082a0c8384081bd5100010c818608013910063c8800a08006170800647003e3500ec0800977253b648120082e01500013c8010067efc000c03078c002a08008590083d0803821c0e0000a08004270088d480d40802ba9006d24802a04ccd0002e025ee400ae06fb88003e2cedbc012072b9cc007008f7f09000024801204b0a8006208efd1d000014800a7c0ec0005408018a7002ec8802408085d300f870802a081c1cf0004a4813e198c00018801ac30003a,
  0x3c7c9801463d281400f601bdf0003008feba900001080160c9c0c0008466894004608019b50396a8806608004e1036f9c80360652500018082d69d000420809208014d5123bec80cc0840ee50005bc86240802e6f01e85c800c2590b40046081550300019880a20678e400080808d0100f394801c0806fcd0092048072895ab800420a7e2c000202450000101000017891720805465767800de0800a218ea40c80360800aab06f6f08024080cf3b0001c8802408008ad14b6808002080486d000afc8066080085d004f708022026a3c007e636330004a03620c00540805bd500043c800c09b87f100001c801250d118000a7f1d2400201f48b400a6180000da566a880d238bf44003c26ec7400e40802a5500cce480020523f000308c201002d008008270044908064080549d022c388392045b2c001c022fec000e0801f0f0023908060,
  0x95abdd00000c8054206d8400b001e64c004608000ad11b62080440b3d33100000880c61946b40040080022d31b6b482a6080009d08005cf03f3c104580802b69002ff08022927dec00480805a6700198c805c08038400061a6708000a0843565000054802a08002590847b0800e0800755520f54807209fd345000010801808004550568a08028080b0690014108024080240b0028f8801e0803a2b015e4c805c2fa1ac00343ecafc001e08a1bab0000308008074fe000187ae6f0008808005270d3fe0806e0802e1f01b0bc824c8538dc004209db58000401b2a0003c080050301702880200814ed5001a6880460800407cf0c24815616a79000d408008690b2ac880547c35e0037008000710800265132fc100cc20efc80006237324002c08043af001f34805a0801ebb003df08016080b4b50003248012082d47b0000c0800c065c28009206845c0076091968005c0800295009a60801c,
  0x802f29043e78802a080ece90009e4800e0267f80090089f6c500005880480805f5d00134881f021d608001e08143c90006cc80203033440034037fa4001208000df08001f71bad4100bc08021dd14cc3882326e9b2c0596080341b0013a8801c08e800003c0b2548003c080007f1d6730800c08057af013bd88038080364f05973880100800043309c78803c02b950003201d73400240b1e54009001db4c0004081075300024c8014080144d00359c800c07fb5c007c0800e2f376944801a7bc5f000340801e070013c8817019c23800042bf9e0000e04b194000608021a102f81880301af58800243cc07005be02869c00ac07abd400aa08001c9039b98800a080d4dd000384801208002dd02c550803c080151f000a98820c080443f0016608076c50f1c002c0816c40058080021d103ee480380812fe90000f480960804c57011510801823b8200016,
  0x8003291abe44802e08077a70002a080360ad364000209a150030418d188004809aa73f0000188018088ae590000a8800c870a50003004f2300014080065b034b3881309005e801d4080175d021c00823c081aa37000598801c06c390000843e740000c0801bf700fcf8803408001fd08004cf01f44100b008134290001a080040834853000198804e09ab3c003208032cb01af18802202226c0042080566b003b10810e0812adb0038f4802c06364400ea0800bfb001da8802445c700004008034af056e808158202070005804f1a000200804c79000c20802e080535d01374c8048082ea4700012c802c080629b00032c807e13e02002644938f8019808005fb25d708827608188c3000a3c802a0801565008c0880102ce8d80014478de0002808016d90014d0807808008dd001f20800c088dc8b000078805008003e53361e88004080fef3000c6080240800edb0028c8800c01bcc0003c,
  0x8000b30a68c080545c61180020083c733000398813e037abc007c1ad384026a2449b00368026740004208250090000ec8082081933f001188802a080038f0097a480180816f7f0029c4801e27fe28006ea58fa4000601bfd0003008026b3002f90802a6944d4001c08002512b78bc80c8080018d1f10fc80460818e870022c881220800e1d002b04803c081d95d0000c4801008000a7080068501e27d00860800ce385fe20803c09298c9000038804c0800565062c1080260f3d2400de395d5800300812f4900104885aa0800d8d77373c80260fd0e8005e0800a6100192c800608013d9007440807808022670ffc3080c2080188f0820f4811e080092301c1108096080004708001f31b62dd00622210e000700800f5b0cbac0808a099dcb100000c803e11d5f0002212af2c00126430f8002008007e1109dd8804008001c104d5c8802417d3c00014080017f08003a10286290054080a2070051b0800c3ca028004e,
  0x8008054deb3c801e256128008cc28d80008e08b0c1d0000548186127a58000692cfac005a08000df0b920880c80836b95000118801c555930000c0800d010215e8804a020c8400180807d3300031c800608026dd09eca8800623995c0016392df0001a019f34000c08008c3006644803c041a64017a080002b08505884e6083acab0006948102080d3970025a8801608082f9000a5c800808000a705be64801cdacae4005a058800002a05cdb400549064bc001a03ee90001e150e14010e08062a500d1d88018b7d9e800b4098de0004c034f08000803ae38000a1241dc00320800805065d40804608322550002f48036033bb80060578058008408000c10b31008008045130002a0800373166f34805808071d1001944800608003054c1fa0806c08004a9034188806608000df08008230188dd010e15336000c80801b7f0071508028,
  0x7c57b0000e062a0400580819a470005dc804e0800c77013668805a0808eaf004a34805c0643fc00ac0801aab00615c805a083dafb00033081ca24610c0016080033d0081f08050080a09d00397080a20801459000f4c80460508800044d4cea800fcb2b40000a606606c033e0bc18801600801fe70188e880980800d79001c58801c1352100044080319f06e8e880040801709065880806c080763d01bc18800c1c149000449cf5480010080021d3d5378800e088203100016c80c00804e0500bbfc80460882b070000c080086febf0001608034010005f4804a0c3fb0002808004930811e080480200d0010408008ef00a8e88112080210d00c38480f80851a40204080d945000464802e0801bd7000d5081f40ef40800a00803dcf05dfd883124e4fbc00200f82f400480eb724001073f08c004a08007378749408030025e20003001d6000016,
  0x800b650bf9c48044285acc002a08010c113013880300f75b80078080014b06d6a8802a08008a500269c82d608010a5001a18802a08027d100068c829a4f7bf0002a0d82d40058080bb910026dc802a024d38007a4975c400280804f0700033c8050080701f0037ac803a0800a2106e8208008b70710004608483a300018c800e7bc8f8002e080017b389274803c082431300087c800c08a17400080b0b4c002e1a4e70000e080016f00a81c80ca0bd420001808075e50109b081a008008bd6af1308084080025f0124488642080220f0011248006080bc5d005708800a0cf8dc002c080001d19eebc809a081d7f10001f8801e08008c303302480240860713000204801e044328001a0ad0fc005a081ac690001908028100002f080006d1ac341000c47fc88000602c064005608018e50030d0805e27dd4c004a08027b3047b60801216d30c0022080010d1c3e18803c0800fb50017408018,
  0x3853e4004c0bf58c004401cae40006260c60005408018df006b988016080187f03aaf4800608001d3984cc0801e081b7c700021c8002080002f08000590e690100100802ed30101a0803c048a98003c08000df0df530803808008dd04e280808205e50c0012191538003e08001bb015d6c810003ea6c00180846a0b00045c801e05cd30003008107fb000db08038080cc61000220810805495002260d57d400e60800f0701faa880100b88780020080189d014528801e07f6ac001608017bf004ad08012d82cdc003e0800a311907f0803c087a0b900003880b2080028d04679480d4080045d043d2c831c08014e701212c828e312f48000c080694300c4208018080011b080094300d0b10050445e70003c15ac28002e0a5f37f00000c803808308a10004c4800a27f3a8005a7cceb40044036784000c35b81c0054080aa81006404806a08002f9028de882240885d2f000020802e,
  0x5129400120236d000060800d1f004ddc80662c9868004a027904000a48357000240ff258000e088213500003480040800c2528122c803656eba8000608007c97912d4801e08003ad00fdb080367ad8f400067142b8002008014b1004088803a9d932c001a8b47d0001208043eb0023cc801c2b97c4008408035b70005f4818c597e0400ce3186c8000a081c0550002348026270568003a0801a7b0b8f74800c097e8400d40a49bc006a0800da302e1d0816a082b17b00088c803a20f5f8013a0bd431d000004800608003b3032d98801c08000670427b0800203cf8c0016080856d001800802a080289f001b0c80063148e00098110a10020a149fa402340a93ac009a0252c0000c08069b3000ee8801871566800540801421016f508024048708004a08016db05d40481021f333003ca080015d08001cf00b70d0008,
  0x80025113b7f88018055158005602b3cc001c357f9c00020800d81003e30807c41bae8005a75ef34001408000df080013305322500100d4904006e52b200004808035e700c550804c4409280024082bd930001508072085a00b0002dc80023ace38005a074e6400960802c09003958842422038002a003834002e404b9e8001e077cec00160247b0002c080034700887880520804e6700585c802c189824005a2666980022083308f00036c807e1180680014080050b14c7e0800a0804be30109bc8054080496300114c802c088bb0100001c8010080006b07d43c801e1253d0001e098d50b00000c80241b07d4006e6f1af0001e08ff7bb00001c801e08013eb1d3618801e080089f00306480302ba93c001c080089b00783c80800803b7100ccac80d26763a004a80803b03006270819a0800cb3003c6483545d589c001208f2407000050805e,
  0x8047990005a8807808005cf092df880120800a1317bc34807e0d803800780801bd11ca1b880162cd1d4005aa285c800180ec058005a08035a101e4bc8078080af430010d480785c604c005608166370001b8808e37608c0078080030501e1bc800c080269b0017048128180008303244c8250038c6400ba080007f080021d0fc481032a08005cf2523cc8084591564002a08000112795108020718330002808002b3006240802c0800713003988808e0807fed00918c801e0802d07001770803208173870010cc80400c81e4003821f994009a699ac8004a1c6c840096223b3800040333c00002713b7c004e74642000602db4200048080003d061f30802a048dfc00240ea154016008000a739fa44811c080074f00ca2483fc0e1a1c029e080050302c838804e08000c70414b4803c080115902b89c80600b7a4400320804d2700047080060d0414002e,
  0x800a6f002cbc801e080002b080035f05c679005e0d2ef40060082fabb000414800208003fd03ecd8c00408015c109bc4080360b019c002c76919c000c117b84002e523cf800300801549004bd8805a3efe1400727ef930021e20f93c00d80800371158a748156080017f009898836c080813b0005608088080047f016fb0801e022c740024321414000c080041b012984807e031fc8000684ea9c001808015b50050ac804821d4dc0080035554007e083371900047080582ec080009e08002e301e794804e0823a83000178800a0874a4000609615a3000018803208005ad0059cc8042080ee810024e08064028a28000c08003131218c080784dbbf0007e08001bb08844c8054080085165336482d808e24c00280801253002544800e447610001808001cd038060802a08016c30029a4811807c3bc011a25fcf8008c03fa1001e6080206500153480f6,
  0x523870003c08000a70174f88004080023906c8d0801a24557c005e08000c703168080b408002e30aed6880780545280008172b98004c096180001816bf90003008089cf000c3080440382180024080022308002d70108e101200ee6a004a2080157f007cd48380082748b000a4c80be080052900a620801208007b50071dc801e7d97c00008100003d6b4d10800a416cac00360883a7d0000308056165db4002808001f36a118480b60800b1b0031e88030083a4890004d8802a0800359051fec801608012b509091880509ab86800a652c9d4000e125c2000040817d7100010880200802b270b4c58800c0f518000940805eaf0007088036080380b022cbc83503f91b401a40b8cb37000004836c08011390236bc800c080432500107c8012b167900052082e5470003fc810e0800029080018d103bf1001808022f7069600803c2dde78006c08086390001b0800c080139300aba88026030f940024,
  0x14f6a4005208030a3015a38811a31b57c007802d6b402ac026484023a1c7f58005c0801c2b0015e08022082825f0001d480ba143778004a2ed0fc00060808df7004bc8800c55883000c01837d00162083130100061c814a0811bc70009b8800c9d7240008208002e3045d4480020801cf9007768801c505c80006e0800281026ee480043729fc00360bb5900024080051b02cfb880b0080d5650004d8802a08002d704780481360800e7d01288880de658c44005a08d9480170492e68033a1ef5340018083695900009c809608b993500001880260832a0b0000dc8066641e70000c6504e8002407eb30000c08006793d1e48804c080210d031c8080d208006d3005a0c81f8080217d00c38480262600200028378390005c08075a700257880421e5fcc0066080017f00ee48801806bc68000a08004630161948074083ed290002bc8096,
  0x805bb10004f8803c08000a30a6800800e08002a501799c800a952410000c080005315925880182043a80050069ba8000a0800b89001efc8086542a5800540800883218420826208004c1022dc4801a0858d21000058807e0800b6f001814800a2a7f68008008005650cc14880101e9ca80002080266900cbd480ae0822dc500023881aa08000bf1911bc81e4059514004e080003b0539a08030124f80008608030fb000574804609c528000e08005ab0099dc800608000c549ae408046241c8c00aa0800581004ea080b80664b0000c0513d8001e08001a50a3f5c803c080457d0086c480440827023000c8c801e7641e000160802b33019e2480481cbc3c00b60802ff90180c8842cdb2c60001e04184c004e08015c5005cf8800a083f2630000b480142900a40034223a7c001a12b950003402bea800440e6fc0000a08378bf000594800608010e7032220801a,
  0x800aa934a670803c08228c70001688002080159733c47c804e01f5b8005a6999d4001e08133c3000118802a08de9a700001c802a0803f67000c408004100008313d6888050094298010e0295ac00701174d40438031fec0018080914f006abc8012571f6800c8083edc10000e8801070da48002c08000c7013390801e086cbf900002c8096083554500087880ac08010c901e57080b408000df085428825808005fb0d53a880320809127000634800a08003011d160080080801b25000c10800614fd2c0060034b2c001c1ef3e40038083243b00055c80042325b40044084a9e700010480960803eff054740809008001190b09208078080096b074470804e086aa0300007c800a0803ea102a000805a040b84009e080610f016fd0820801c2000044080089f18d118803c08002651a3900800a0805dc700395480200802969093b0c8148080c02f002b44842e0c9bc002323174b4006808018d9055ccc800a,
  0x80236300636880520801b2f001164808a0801fa516fa70806e080025907f20480c0221e0c00180800ab5329ef4809601c3a8068a080422901213480520a8240003008419e9000360800602affc002a080040f004b00801e08a3aef00003c80021175c000340800059080013712b92900566a6274014884e904002a082a2770000788084d0e3c00008024e500030be1ab000c010000b50613f0803a7eed3c0014085822b000034803c080025110fc5480240820aa90002ec8046028f6800260800dc909634c80b2080312d0038b880f00801709013218814408037d5001650803016f2f005820c27b4000c09792c001a0802a0001e0800277013ed480d60808f4b0006d8812c080017f016b6080a40800b230707f88042082773f000bbc8018129b3c002a0800683013b5080046fb5980008080607300a378802a23e4cc002e080009708000c507096900bc1292900036082657b0002fc803a,
  0x832ad100054880700800a750a3a888060031218002a03a83c000c080efe90000fc80360ed450002008001c1b140908018080051727d8808028a3f5f00050091fa9d000010803608000a708001a501f17500ca080003d080014b0e8e91002608097b10003f481084d341400160800bfb003ac8802408002ab0102c080125f7e1c003c21a1ac003c080132701e414801a098758005808004554cdec88354080003d08001eb12906100502b0d80001207b0c4001603f2d000da08002ef008a4c806a0d7358000e15040c003aa0408800b40800067023af081101790f002ec3a5318001267ab44000edb4cd800240800509003fb0803408000df080062b00ff79003e9ae3940070387aec000608077f900a6e080960800f5304815c800e08029a100398880220ca7f4000c22b6cc002a0800e09024468804408000ad080033d064fa100180806989008a50801e080024108002f900d3dd00a80801247023ad4801e,
  0x800095887afc803208000350bd62880120800b2901e9048006081bc5f000128801c080146b21cae0802608004eb05f2e48058241b3c0054109a04002a0800955003a08804e0278f400380ba814005223dc78005a088a16300003c80d408000b503c02c828c2baa3c02ae3cf028000c0800977005030801c025b4800022d4bd400ee1250e800441c3210001608000d308001c1230e75002002277402bc080092328f56c803012e27400500924991000014803a080014b080020907a1a9002c0880c0001e37200400520800043091560802c5496e8002201a0340008039db40094080034740d1e4802469e46c001849d57400729bc13001e204dcd40240c83e1c00280800c6d01557c801e0800b8d4ab6e08032166124000a080341b00cdc880324f84cc021c26cc4402c408043e1000a348028080025f010c7480065c17f80080,
  0x80727100ff10800a3178bc00629b5628001004e348004808047890009d88126045bf400ec8d5644009a0801eef00129085a608e52a300003c801e0800b230225d8807a08d53d300001c801e2dc6c8001c0853e000800800af15ab1a080180cf590000a080185500219c80207fd32400221c651800240800049b8d2508018080010d01d520807406fb68003c2e564000c62d70dc00342991b4000e048110000a03e9ac008404df940014080a9d9004b1480f40800df300b66480b4090264011c087f7c000a84dad0006803f800005807599003aa0801505051a3c806608010791b97708354021a88001c08219730000f0801408013d920c0d880540a0a80001c0b9c88007a03db8c005808001cf059bbc8060080078d092c04807211340000620803a2b000ab4800c11ff84000a02e4d00012,
  0x8020110091808024024378000e4190cc0034080cb590029f48062125d5002f8080002f08000476b8b01029608045130127b4800aab2340000205563c001c08004bd003a5c800e3be6e8006c080081500403080d2116194001601c2c0003c2324e800260d108c00460e9310006608377e700036c80a406049400240a095400361e2338001001ff38001808c928002a08007570021fc80180800e0900162c800e08097510001e8800402c190005068fb90006a0809b1d000ccc804a646eb8000a08008e902d4d4806c080008b0b304c84860334b00164080521300d7f88036080033b094274803c0801541000fa480dc153e4c01ecdd151c00080ab1340040aa1c6c001a030f50004c0800a670941e8801a06ebcc007c080051500564c804a1661a800a2083c4c30003ac8046c98e980002080015b00c994802a,
  0x800101039918800c01c6e000a208003a10562bc80b0363cc40012023b88004808044f9033a188054080f37700106080727c4a64001e1c294000240800347010bb880042502f00002080031d0097cc808e51c1500024062bf800aa080028324a99481d802da8c017c0819b7900035c80c6080103d016c008048080049d3b71d0802808000ad08000d303be21000c091f825000048802420004000b40800679017da8800208002950cf72481b60807f130006e880460824209000174807a394e28009408025971115408090080033d20d12080e69a9d0c00a20801ab9001550801c27c5e8000c142ec0001208005ad136fd4800809905c00120802b69000a88801e1a5514039c0802ab9000df48142039bd000cc080bf8d0005e88002191504000c12d984003ac4e70800120422c400180801c4b12bab4801e08030bf0004c8805a080046963543c800201af000040,
  0x47e38000c080004308005cf061081002658c3040028074cdc001e085d57b0000d88014052d80006004b44000cc0b6b2690000088096080824f0081648084035c8c030c0800f9500466482e2082169b000098803c08fda000280812947000e7080ec1fbd1801800bb85800100818011001a88804278fce40012080e1970002708036282f9c0122302e00000a0802eb7002b74802a07ccc8009c080570700a3208020080068302bf60800a08113ad00132c801e0b65b0006608075970037bc80060800209008b38805001f658003423d3f0001a080013d080022d05a87500184ca30c006a034c08001e082637b00020480060802d43002d90801e080022308009590073d50054081345d000444803c080017f0b3d84801a08042f1000fe08042818cec00709f60cc04e2080015d012ba88042083c82d0000f4801008005990047dc815e080004308000bf086459009a0800581580d34803e02e6580118,
  0x800347278508806e0246bc003a243798000e080013908001af01b40d00a8a0948401da01d0f8000a0807c69000324801813674c0056080055100500880300bd4b8007608062d700b07c80020a667e300000880280802069029358801e080163d00edcc8032080195115fb7881b00804b31000308801c0802a01006de0802608019a3009de4800a0800a3985494080a8461c10002008005d513c6d080281f086000de4aff7c000c53c9dc0018081edbd00036c8038080036d080040900ea4501000349a4033cceed04002403d5b4001808000bf080024101e63d00b00904cc006c3a1e24000a95ad5000240803277000738800208774c100006480727c558002940369280238080069d0022c880420b97540032080074b002500810808014451016f080123820fc00282a9c0c009608051cb0013b080507eeff0001e1341c400ac080540d001d94801e08005e712de608024,
  0x359f7000060805f990006b48060080a3fd000a8c80480e7564008c210d3c00c40801231018bac8032027130000a087385500002480fc99f00c00fe08024d9001cb8810001b0a8018891c1d800429726ac00040d0adc00989596b4009c080a18d00df0c80fa0800115121290809e025a3c00160800139014d488002080243d06152c80a61782a80362098bdc000631b0c8001c0802ba3001f50802008021e9000910804608000c71b0a44807840b564011006aafc000a06eee00024084a2730001388018121f9800b008002930149a880520802849006b94801e080006705d4f8806c080003d080056508a511002c080b52d0007e880101de878006ea3afe40124129ef4003202111000d01613d003200b3b1001e4080280d005148800c2a64b0000874bf00004c0770280006080017500e97c803208055fd002fc88010,
  0x1c5fb00048025060001008006ad00474080023fecbc000608003719bbaf0802e08000f1236db48006081172f0006188030d0f308006e080236305d1f48136127da0003211a574003c0802e190088948006a632080018080015b00d7488022089b14004808040910098c480f602e24800500800f7f0f9358800407cda0001415d928001cd356c000660800fad07d69480d8a1bb8400261a3a28007c0ebf8003e44e0be8004a2ee91c04620800ddb055520803a03471c0062085f25b000028800c328310000c08005650146788010cb04a800027df26400706c36b400061ec28800300800c2f34fc68801e08039bb0029dc800e02551000580c288000621bc4b40004080009702fcdc808a08000a705b4a0805c261b18000c085284f0001108060080794b0045b080280801bf70fb040808c08000356f2188801c,
  0x800a6f38891c804e0817a0b000be080d0080d159000300802a080019128620c816a021a580088132a980164861200031c080003b08003590599e9032aadb59c008aaca2e000023c876400661f66d000120800bf509c6bc802a02a7280024080cc43009530802a080157f011cec80760800e4b02e8f0800e18189400a6077fe8000c053250001808006f787f120803808012232561b0801208015f7027e7480360801021029f20803402dc78009206faf4001c08010e702421c8036080013906039080382fb540000aa6916400b60817e1500014080fc080022306b94880960d9d2c001c35217c00a82ad92c00180a0bfeb00000c802408018d100150c80140806c05000254802a4d7920001c080082915f07880fc0c6b1000262fcb5400060859665000088802408048970471d0804008006070029d0804408002510ed6c887300800409035b68814c5fe1900030,
  0xaa1be4002a0803d6f002ab8801608004e100795c80680350ec00401cd3f404b004aa0c00aa35e528004e2950cc000a033d38000808373a90002d8800a08013bb15b91c8002080094d87e3808054081108100473880120806539006bb4807e0805eb70023988064026670000205c38c001608cc40002a7423bc00060800139085020803e02a13c0052082aae50000c0804a080025f02b04c807e741b5000300800095024230800608007370050fc807817e19c00060818dcd0004788010a4b75802100800c0b0016c8832008067190018f8817e073104008008c549100004481260851497000080809caf268800460a7f0e900000c803e0801e25007e408046080089f013bb4804e0802501004bd880500809e0b004e588016080465d001e3c805002209c002209469b7000018801e0838c270006e4803c0800edb024594800e153d180040080f6cb000378805c08032cb0104608012,
  0x802803014ac080aa02974c00480801dd70021ac8040080015d010c74803c084dbc010a080028100b1d0803602d50c00880df584002a0801fb5006c00802008038e1043b40803610ce14000c2269c4004008008530039cc80680ab19c000a080028701d2f8802a0805bd50058d4802a0805cc3001dd0800c2fbf080042080005908000e31f622501ee0abb937000008861c080062f07578080140801f0d001cb8805208001a305c5bc807808051d3001e3c804e0800a9903637880cc0800b9312e1f080380800edb019a6080041b7158002a228ad40056046898000c0a6d00003055da20003403dc6800500801795001a388066882a7c000a0ec958000ea5b7c4002859fb5c00420805d0b0217088012080c49d0072848014080287500059c800604019000360d8d54003c21ea4c003a080051100499884da084861d0000cc802a0800d8500ebb080080800061080006b0c64010012,
  0x8000e908005cb0104ad000c08001fd00de3c800e0823b2d0002e080060803dcf021ac4800a0b5f80002416a8c8004a0723ac00220800af30091208020ac0c60009008019c7009400805e08019ed00d5e481fe01dfe8015808013f30251a88024110dd0000a0602dc007e0cffc0006c0802a550952f881141b05400066080b9ef00021c804e0a126801bc4895a0019a08011e70175f48084080c9bf0062e4803c08052090005548018080a9c1000434802e731e200014080c551000a18812608001bb0961b4806606a720004636bab4023a05a5a000509c7340000c080022d00d0588042178804000c192d3c0034080075100a1c4802027cc7c00220803feb0176a0805a09060c00240801a210171b480f6080015d080042701d26902fc0814ce7002b4081cc1357380062082548d00020c80ba073f7000100800481006990801a1ab6ac003610489000b8,
  0x80003509a380800c12b5c8011031d018000a080a6f10002f4805608111350050788018080025705166880300800503cb5d9880640834b55000270802a080ac8b00312c815c093bc401ec070014045c080e39f00029480a208038dd0005708006095010100000c809c062e140018080078b017d9c801a03dda8007e0801e2b009254802a0e0be8003c08004a904732080120809aff0009ec800a08000714b35e8803cd8f9f000201d9650002a0812175000c4c80780d9334004e4bb5f0008408012530070d8803608033cb006fec80160802d9d02a990805c0800133080015116e3b90042673024005a100d8000060810d93001544801e2f9438007e080a4690002bc802808064c70008ac80360808465004080801417e5b80024080074b008b1080483b168002be0801b41000b0c8268080384b002f94804a106ca00006061814003008019cf0071e4801e0800f4f0010288024080258d10495080ee,
  0x800ef90085d48080020fcc000a033a5000200f61d00016080006508006850474e500d40801afb08d674806a3124c802be925efc0044b15abc00cc089ce8d00004c802408022f70009748030080254b005edc81ce27ad0801e40800137021e40803208448c100025c80600801f7500503c80180802f5701c6e480184b83fc00180ab0dc001c08c88d500003c80a20818377000150804840428000f80df450002a087f3db0000348022080028d054cd8800c081774f0009608012080f21b000234802a08005570da2c880185b5d08005408003550043b0802c8fedf8001c0800199080061100c301021e0807c8100036482f409a655500001c8180104a4c02f408a337500002c8016080002b147198800e08013c3002354801c05da8c002a0dcfe00018080d013000450801e080072714e2fc800c02e11c0002b0a3b8002808066010003a880020711bc0046080012500f468805a08004c100e7e48042,
  0x23388003c082bf55000bd08026563dd4001c08000b3c20a9c807a02b328005a16e35c011808005b375b274822208018d7006210803c84dba80020080197902028880120a851400900802a9d0055348178410f0400360800a9f21a4e8800608004e103321c844408036cd007044803673aaa80060067368000c08206f90000c08026b089fc003c3f1204001e083537100014080ae090f65500004480185959b4001e04f8b80004080004903a230804408038e300e3f880300806bdb002308803408002a1042ae0800e080174100209c803c080025100ce1480120acfd8005a08046450007b4804e7327d8002211f0ac03e6084aac500024880940803631009f6081260804e4f003d7480ce377a58018408000d30a0110802a080007f08003d7064f8d003c08000c701a8ec801408024af000b2c8004332d9c00680c33bc00600812d2d000284801e080227f0007b880a601ac34003c,
  0x8004930097088062080116332a1cc801832d1fc003099f46400121b73d0000c0800c836fcb488034082e7290000908056657994008208178af001c2080720805e0701251c80f60800a1fcec6108086080075104742c81c80ab694000c08000951d74cc802e080136911de4080503362e0005203f96c0096085a2270000f0819e2859b401be3c4e9801c03473b800680fc1d800840c4940003008010030027e080e42a4bf800287071780030080dcdf000198800e1000043a84a5c8034030fb4003808008290126ec80a00809199002f1c80c6206268006608686cf00003c813404a2dc007c0801fd3004ecc801e0801f0d006840815008002abc1ae208048081bb2d0002d080c20806ceb00effc807c04c344018c1a8944017608fa57f0000108174307d98014408079f70007a0804c5de058002c1738300078080193300b440809c0ec3380040,
  0x24725800360f581c0006082c49500017080a80830ed10007a0801615c9b400540aa3f4002a080a5a9000258803ebd355c003a998838003629dbac003608dd45b000030800c2db838002043f3580070085536f0000488018080011900ece88042080006d08a81c8042080092507224080780814c39000690802a035ff40006088830000680bb840068088f07100002c8040080076d00d65c805a0800043080006b0413a10048d8c3f0000e13d6cc006a0806ac100cf60802641138c001c08005ab004164806608001f301afd0806c26af48004a07b2d400fa01e09001b80a3cc0025608007c3002ba480de080003d080032b087c4903300802b4f06a15880448b135000ba080092b0b140c804208017bf00d9a880640800a9301b5d08032114f7c0058080006d044f7c804ab86b3800461a6d0c0002080963b007988801808021950539788016080015d172014802a,
  0x8199bb0006a8808008003c71f1af880460800a390033cc80140814281000d84805e080cb03002ad8842c0ab120004801cdd000324b82fc004e0280100010080051b039e70803608113cf0002f4803c0800d3f141744801a2af628006601dc2c002a072008004c0801efd14e9e080140800ce5084ec8800a08174c5000e1c8056081a47f0001588024080060d09ec5080300593b00016080dee300099c817a03cbd001c401fec8028e22cab40268080436900e31c805a0803ee100205880320801ecb04919c8004080007106f8ac80144cc0dc0094080bf6b004f1480980805d950006bc80040800cc7825d8c801e0955f71000018800208007e1002ef48066120578001608006d9020e74805aaa1a0800aa08003d11911c4801e0815d690032f88036080374900376c8078080d4dd002c5c800c0801b2500dffc807c52ea5c002428000056da214803c3bccac0050029be40774080061f2394dc807e,
  0x55f140008601ab9c007c034a64004a08013870171e880103b06e800560802a9700320c80600c56d400160803e05002d908012080065b00ac44802692e700001808022850091d0805a16e1ac00780764d400f608090730001c0804608002ef189c5482040e544c006209d31fd000008807e2b93fc00d6080772d0042c08302080a231000d64802e08002e300e220800e01f5d4000a080006b080043f08943100080800959002620801c08010510199688042080151f02fa9c800edabbf801383b7ec80054080022d0ba9b0803c0c73d8001c10e60000023b54ec003c080540d00191c803c080bf8d001454803a080035b0051a88060080080f00c5b8816402a5500100080040f03435081b808385250006e080040800ddb0149b8809c08095810001e0805c866728006608001fd0e75bc812605c1d0008808002ef00828083ba0802f29008cc4804a0802e7f009658801e8530c4000a,
  0x8010a300674480560800a7f1ec1d0801c0801231485f2880120d26cc00b408013810025bc80021117b80070beca28001808016750111d880020800065024784805808089d10008c4801e0c7908005008016b5029df880400806dcd000558803c080035900fab080a8080037100f960800e08000ad08002cf019505005a080120d004af083c60800ab519a03c82460817423000818809c0801de10061c080420842cdd00009482b00c081c0042080460900040880660377940012d55d78004802d258003002bf68000e27e75c001608041650049b08038035d400034042f480020037c7800540315500004620f5800300819b91000d988012533ea400500803ff10021f48016b1154801a60800829010dbc804608000b5044dc0837845687000fc385938001418eb90004e08f63a30000148064080ba7d00a4c480960b72a00026080015b045cac8072da7b500058,
  0x22ea1c0010080919d00f03c80440805a01000cd4800408585230000e4803e0c81500028080115f4587c0805608005ab01b47c8028080004f04f524802c06a0e400d2080080f3f55a8801e08032f9002dd4803c08002c50800355009bed001002e4640018a9fb84001808000ef0800139039c85007e096312900001880064735ec00aa0f8b8802ee088549300008c854a08007550ed168800801c108000c08d4dcb000020806075bb60001e08013933909a4805408001c1207e44801c16db5c001e0a5b880056088401300007c807e080397d002ea08088080118100177080028303b40034080047f06780c80060810da7000f78805a165ef4001404270c001c0800b2301e1d4802a080719500ab90802c080632f010678802808005bf0123d88060080007f06a428802a18830400c808008c3002674820403c25c02be082cfd70000a080664fd2f402ee08004490862e8811814a978000230db7c0004,
  0x8ab827000018800647520c003208833f300002880e80885dff000138804e080006108001330cbf35018608041e7039e4081ec0801e3d1ab578822e0800e87042aa48002081c9330001888058080009dc165d880020874825000074802408059db0016dc809c01f754004222fc900028343c80002c0355a8001c08d8d0000c0ba0a8007462093000124bfacc00de034490005808325c9000120810e01cfec00c008094b5000fb4815c080118d0120b4806e080112d0077f0808212290403382341940198082630500026c80180826189000074803a080052f097bd880060813747002d84806608000b549da90804a2488ac00a008386410000e481280800a310038a480160800bb9001d40800c0319c8000809e6335000008801e08000714ca0bc800c082f60900004c809c36f8bc000c046114006408009e327977481ca0801a050b150880040834b650003f080180800cf104a8e0800e0b7ed40084,
  0x3d4ca4007c080048b1820ac802a97b99000c608209c30002c4813810b9cc002c08196d500088c801808007cd0045048052be3098003205e204001610000290c20b880480801f850024d880080be0a800b20530ac002a082b46900006081e808015b5167dd080de080462701ddf4801c08009ad02dc6c80322d813800a2080d6870004fc82b80803bad0120a482020800137015240806c0816a5f0011588170080092b002858802eb40624003672d740002ca599f8001002d948004a0811a250008cc801208003fd023d7080220800397023f04800e08008bf076af0805208001d3007e54802aa6d2c800120eff4c00bc080c43700068c828c08016d9010fa4808c091b0400400801c55032a548080080038b65ca7c811a7e79b8006c08184e7000260831e09e2dc00decc52e80006057434006a08bc10700001880920827ebd0004248004083907700008480180800d1f782b8c8042,
  0x800d550019a082e80805aa900517082b0047370005c1fdcf8001008030b9005a78800e08003e50044bc80240804d95017ee480220dc350001e0a32fc000808054df00a55c806408000490c7854800608115190023d080ba081e83f00009c8102082723f0004c8800c469680003c0804aef002688809c080127d05997080140801fff0dc9d8802808000950511f88242026e04004c72d1f40008058aec000c081a8630001c480060832a490000c8801c08001f309495080140800aab8a476880cc0ff8f0024a080004f06b43c8282693e5800480806a3d00028880260802d65070ae480a008067310042cc80b44a658c00320802cff0032f0805802f160003605c5a400080f8e94003c06214c0082080135d003e588314021140003608045ad01ce5c800c368b94001208040a900254880460695ac00b6080060d244520831625ff7400140800e4b04bbe4813e0821d970000d0802a,
  0x8012c1002b7480060800a311845c0800e12395c0028057ec4005402c724000208283b50000c8800a097dc4001e31d328001e080528102fdb480de08011fb09e2e0808c3613880010081a02f0000d8810802bd5801ac08003a14955c081206215800018083bbdf000310800c0801cf3009598802208001150b892c801a087ac000283c56d0003608014d5305d0c801e348f18003c0800427142470827608000f11e456c8092080189d009940801c08001250cc82882fa0243840162089a4b30000308024379ea8006c01bc90004208311bf000954800e08406390001d080060cdb5df00000480241843fc006a080043f0323e88084080b76d0004e0800cafc158000e0952cc9000034800608033cb0099e0800465ee7800660800305a8ba9c802c037c54018608037ab0033988006080bf930004c4800466027c000e080064900ce4880660800f0b011e7c800a08ce38017c,
  0x2becf00056573eec00480809b95000bfc801c064014006e0208a001ae07a3dc01ce084922f000048802a080ecf30012cc804a0a42c00088083f07d0000908008143620003a0a9344003e0807b19012df080600804d83000590838a27b63c00dca45fa4002c0800191017f74800608010af004040805408043cf028b98801608018e50533f4812c19134c000808419400100805a670004bc805008002b315d3848004080029308002ef01bdbd00c003cf3c00361480b00074052738021c089f7e100005080fc09c7daf000008801208001f368a31c800a0205800020080010f1351c0802a0800be902cf548004089fde50000cc802a08006a31d2ef08126082316700033c8012080006106e9a0801e3a19640200032bb403e808696710000e480088f87a4000608019150092788048196ce8001c080095f004ad0803c01f008008c08004fd0041e080220652740048,
  0x808077002100836069f6c002f43ff0d8028e05a6fc003e0844701000040800a080fc29000c9c80323d110800420373ac0004039bf400860801b910f2d70800606451c0042025ee0001e085632d0001f480483e9074006c3fbeac00520803ba701ab38800c080055101aac08092033dc4001601c290005604639c0006c4efe8003c066d40006c0800b6f2030688088041cb802a82039f8002e1e79d4001e08015910025b0806e0811b2100124480ae080cd3d0028b8802a08021d700a12c801808036bb0078ac801c08056ad00033c80aa1d8d38004608001a3080031d03c66d02d208000590afbe881c208c24c0018080504502ed44805a080086908dfb08040080c07f005790801e080031305018480bc08019db00260c801e995f20009439dd880060102a3800720802c3909a7c480de08023090054d8800822f138003408025070079e08018,
]

theorem S0 : RSFrame.seg 52999981000000 52999981997956 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114000514110410514410414510104114410004114004114114504014504004100004510404414414010110404100500514414514114500410100500014414114510014510510104500514410014504114404000010004510514514110510514404514510104514514114414114504400010510104414414504500514414414114510104514414014114504500414010514514514404010504104514514114514514510414114510514410114514514414514514505515515554505555505505554515555555555555514555555541555555555515555555545555555555555555555554555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999980991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52999981000000 52999982000000 52999981997956 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114000514110410514410414510104114410004114004114114504014504004100004510404414414010110404100500514414514114500410100500014414114510014510510104500514410014504114404000010004510514514110510514404514510104514514114414114504400010510104414414504500514414414114510104514414014114504500414010514514514404010504104514514114514514510414114510514410114514514414514514505515515554505555505505554515555555555555514555555541555555555515555555545555555555555555555554555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999981 * 1000000 ≤ n → n < 52999982 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999981000000 52999980991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999981 <= b) (hhi : b < 52999982) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999981 52999982 RSData.cov b hb hlo hhi
