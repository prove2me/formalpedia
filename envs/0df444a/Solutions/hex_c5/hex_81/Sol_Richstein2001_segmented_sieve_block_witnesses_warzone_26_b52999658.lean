-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999658
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:50.610278+00:00
-- url     : https://prove2.me/submissions/52b80c71-a610-4d86-abf2-025e7297907f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999658. Every even n in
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
  0x8016b500abf88006081193900316480dc028aac00660804c5703de78808a0ec28c003608020330098e8803e6a04740004081a5df000c3c8002081a863000b908012080319901edcc803cc1a9cc002a08183d9001540804e080f2b30012ec801808023d50819bc853a080207d10ec8081d408000a7080033d032eb9020a080079f3a4bac80120a9de0001e8db7d400600c91dc0006080080fa393288030099968005208000b50191f4805a042ea000f2080157d0015ec801611f9d000422d6144000c05ed4c000608031c3060d08801e4bd5e400061930e000a808003d71122f080060800233442d04805c0b99740016084cc1f00006080060800d790c66e480240805dc7011214809009852c009c133aac000608398570004388030156a38002403d440004206d9d40030080014b0170dc807a0800257a06e28801c080476f02ef50805408611410000d8801a08006651014c4962e,
  0x88cc50008c08026b3000a788022080083308d5ac811608012310108e8801208449f90001cc80b408000ef01a3ec800a08003ad06df38802a2032ec0024cb21ac011c0814b49000a6c8064082cf4500027c8044910d840066080d20d00137880280809bf9000468801a019e7c03ea080006d06f40081440806b23004dc880ee0476640116080039700a730800c0816165000178801c1a5c2000088e6810000a08180bb000aec801a1d2528002464f28000641d710800980801051052b88804c080062f016f508002034db400220cca9800305e75c8001e7a21ac003c08034bb0006fc80321e2fb0003a0321cc008c03337401b04d5aec0570cd886c015408128ff00101480ba080008908001cd0511f90072073a04000608002a528e1c88008080059f016948801808009490040e8803a09d38c008a0432900036080785900429c80260282580048,
  0x80035b053754805408076db0071c480f61b294000321522f400166306f00030159f3000143e1b18009008c7799000088800a080b8b70002ac804408029c30192bc800a0800c610d969880cc080092b0aaf4080260a9fcc00a20802519005ab0861c0802bf9001ae880145910100034080486d0035e88008b62e68005e082dc7900009c804e080007152a58080500803215015fe080120813e7700262c80180800dd355b2b4801c08222cd0000b4804a0b14c00010080061100e6a0800e0f962c0042ae8300004e19221400fc08000b302c3e480ae080035501f93080360804b7700d7fc802208000d3072a20806608181970001d480440805c09000c14800638fb00000608019b500b18c805808009050d016482460846bb90000a88266080501d002bcc82462aa76000ee06690c00fc080186700990c8008d1828c0004080030179a3dc807e080015d0145688032082ecc900005c803c0859c5f0000748016,
  0x800823c11b98807e0485c401400800337005764812608009898a03a0803a0df14c001808005ad012dd4801e080004308000b50621c100620805da3007b7c8058080146f0022ec808a08059e301c3c8803c0432c0001a3c884c00280802a550b14bc8114080074f00e394805408007db0976ec832044cbe4002e53ceb0003208020c50014b480641a7ffc001e0801639167da880208010f8001c02e1d000840569b80008765ea8000408034f102f9708086080107b00ca4c80f40800e2f34e27c8066023070013a080815f0083d480160800061080010d3f7231021e080611b001514800a08007cf0215a0806008012b90039608032080f25f0005d4801e08086b70001c0802208006fd15b3c480bc0804291003584800c2d554c002e08000a30822f0801401a7f80018080846500aee880fa08010bb0ab0e480aa077a700430080089b00f8d080860802881000634801855540c008416ba64004e1837d0002e,
  0x80201100d90c81500801aff000e4482160800a213df6188024080170f001880808202eac40018080988700ed3c80020802cdb03e3d8803a19bb7c00481243d4001a080015103a57080180ad4e0004606f6b40042023eb00144475c38000e08057ef0009a48372080475100110880ac080040900c690816808179290025208092bd61c40048bce60c0084691bec00de08002090c4fd88004080009780ad208066049c14005062d874000401a0340024643494005408c1fc005a22f75800360832855000144804808002dd287e2c8014064fb4001808061cd0026a481789ccad400620801537005180803662e5c403e40801d9f0e7cbc808e08020630a947080180801369008d00801e0823a8f000f9c807208036370016208086086adb1000214804215a030000a080023b605814802a2ac85800142df14000707d892000020a7564003a,
  0x35d820001c124ff8000e080258d0f36d4806a2659080026bbb7fc000406a1f400b6084b7070001788046027714006808007610338a48064087e4f7000114801e08009ef0ce6e8802a08001f700c684808c4a151400e425f514005e01b85800260be3fc002a080503f01fee881ec02def00376080098f0532148276071e0800f0026e08003697f83c000818ac6c00120cf788002212033c007802e494000e080146f133cb8800ca67110009008242ab00017080400801079003270807e186fcc0096080076d7761788038082d0f7000208800c0800713006fa0800608001cd03e03c805401ca3c00ca0805c750003188036080c1bd005f7c80b68e648000300d1620022c08155f300013882880801f0f01195880240800a8154ae908014029408002416ab0000124264dc0030100002527e00c8034052af40140,
  0x800377046e38801e092cfc004808001f3016a0c802a080926b000cb8804209784c001c080033d00969c8060080005308001f709b64d004a0803e650005d880365e0e94000a082bf0d00055880bc080101f012160806c08002a50140a8801e0800a8b4f6234800608008f52900c0806c01e7e8003c0551300012080042d1342dc803c3e5bd40022082a22700009080260800aab00cc44805239642001b2080206300269c807e0800e4b055340814e04d7b400140810a110002248060029584001c6a2c0c002a080208904c8308018032e80000e080d94f000c8c80102d095400020806b950170c080640805c47008ef880500813a81000c08804809c53bb00000880640800313020b8080deb849340162080037301080080b640a9fc0202080266510abb081fa0808e7f000334828c08053f5000a7480aa0800dfd0310708058080006b0958808050c99be000180801e490015d08010080134f009330800e085e0e1000034808a,
  0x66a6c000a0800dcd06c750801477201800120802ea5017e4c80900bc3d4300000480420800e59001ba080a608002810061748012080d8e90011708006080025f10effc802c080155f009004802e06a5f000180cf3c0032a0800a6f0354fc80020811171001d788024216e20002a086a4950000bc800a1f7028007a08009555358dc800408008ddaec1d48020080062f58d2fc80be1b1200026416af8801460800b65003e74805a396ec80018083852500017881e0482f7800a2080057701547c803608072710003688024045c700004080028d068688801e0800cf101bb1c800c08077d5004efc8032081fb0100041080400808fb300321080f008084a9008f1080140801543002c98805408001f301dfe0811e08000e3dc509c806805d75400247b442400f4655e5400cc08049df01f40481987d62d4006c080076d0034a4802a0800b93001770817408006476d5d68803015bf58040829cce80008,
  0x8008a500448880148c3b30000a1c086c000686349000140edff800780800fef004588807603d2e400060800017283080801e080085913361480ae08006d3009378803e07a8dc0112080044912a03880aa052304007e08000e9025aa882fa06b86c002e080413b003ca880780800043080064d05efc9000c0800a4911e860804808001bb0baff0802a252cb400540873dbd0000248014606adc004c048d7401080801c7312ffcc816e43aa180140080038b0191d8808201a19c005608018c101a108800c5430a00076080041900f3848062af2110001608003d700a1048026b63918003cda9680001008274a500006080da192a8400ca1c03c80108080021d080051500ce5900b00808ab3000908801008010032f1a9880360800e5d02a5ac800608006fd0082508044080048100425881b4080032901026083ce0811c1d00028c809a0801dc503729080741669b80090082de110007488012,
  0x3d104002a082508d000c60801202340c002008058d501227480b808145f9000144803c3e7a14000e0800d3f002578801e0858a8d00004c802e01ea20005c057a58013e09c6f4004204e2a800102df7f800320800f2900eeac858e2a5188000c2d9a90019ea2773c00169409f8000c08000fb064dd081140806475000888800202038c00040af4dc002614c2f0006a08aef950000848006080010d0800191130d71003c080094d01a3b880440e5c70003a1759bc001408e14ed0000148052dd6610010e08006850d764c809601a9b80020080015d08003fb0181a90022737ff400840800607b8734c8072080079d018a68805413b150007a3eb444001e5e45c0001e847a74005e08002d70dfd88809c608d3002d80804efb000c2080060800dd304d3a4800a43884000360801543003144800c041064006c0aac3bf00000c8006,
  0xa69880031c0800c6d00229880021afaf4011808270310003fc802002071c002e08001510677b8802c080fe7b004660802808001370353d080060f654c003c080130d000bdc80566a13e000760849240030080128f37e90c802a8ac60001a008003a134714081565880f40054081000f004a5c800408a7bc018808004a90148848028049b9c000e0801091005a5880a802aa48001c080001f100003513bd21008408000590b92c8c01409ab700006080455502c314804c0800cb544f39480e60800c4102d04080f0135760008808018d7054e708098080048102492081ba08005cb22bcb4808a4f0ff8000c08000ad156600801803b31003a85afd8000260801b3b0579948012a45010001221ce1400540800bb7004504802809a7ac020a3b6ca000320ce9ec023408036d100e284809601cac800040808e1f002220802a08127a9001b3c802c0e96140040,
  0xd2188000608033f1001ab48004bfb7dc006608006f10210488014080010f701f2084b403fa38002408000c1080011b4f6411000208299c9000074800a08018ad003fd8800202bb0400040c33cc00385a767c00cc0a5554005a0802eb703ce90801e080025f02ebec8004070df40006080015d080038f00c3c1008c068558001ec447c4006003484c0004080005308001d3159c0d000c08c604900003c8050bb1c3c01a808003e505a11481da0802db30131b880cc2083b000500d7d100024595f480004083c5db000120805a0800a7b004ee48050963e24003008005f3003afc831e0866300138080006125c880802a38279c003c0691640046094a2f9000018802a08064f10009cc8008da82dc003a8ee2700048045cc000020814035000874807608001b108004cf012bd1003808043cf04d5a08028080657d00057080240800e6b00d5d8808a0800035083c6480664171080134,
  0x3512a003660803d370018b4801408002a1080050900d0b500cc08006cd08f4ec802205e230001a0cbc99b0000048018167944002a082955b000308801210bed400160809881000a6880780800aed0397988014096478f000010800a03237c00300801ba7021c24808c0802a8300362c801e08005fb792a88802e023f4c0032089fd4f00005880280800265587c28801e9e0cac00780599c4007413b304003c080485500e6e480122a95a800fa080032b01956c80f801ce9401f20800cf139a8e082a00800e275984e0819e0325fc005a776bd00024080006b03f18880460800b2d217c4481e81ea204009a02fbc8000c09e5800050441320000a08037d500041480360d7160002a08005930a94ac803c080340101c7dc80b40800989248a9c805c080021d01562c80240800f0703a4fc8018360854000a080ac370013c880fc1ad69000180804f250018c081ce08003fd005f64827e,
  0x73c2e8000c08745330001008030c3ede0001c772f6800b4080135703b100800e08001d30211b48010080015d00bf7c82460802a5500190882b201d0f4002a080010101ae808042dd32a400262d4bd0000c08011ef00b88880280801ee30121388008040c88001e71da3c0066080018d015950800a1afbbc014a0225d8035c08023330081b0801222bdf4000c080141b00592480a8080079d064c84804208042e3001640803c08064010083088010080b8bd005c58802c6dc550000601b6d4003a0d17300014173588003608052b100aa2c803a0f65b8000e187a9c00062d0e60006608012fd00197c8042082ea7b000350803c038b28000a0af4940006080b249000df8808a080049d08229c80a813a48400aa080b0b1000280805435b138001c0800805002fa080f608008e9003f24805a13950000ba080a1ad004b9c82c0054b240196,
  0x77b5c000c08119ed003eac8038081b9fb00008c801e0a67c00046080021d098f94800e080029306071880120802159019bdc80e43bb6f4001c08031ff00057c802a0801393012660802a08068390004d4805c8384ec001c04611c00240b3dcc000208002a104ac90803c7afa08002206d32c0030061464009e08018770cd70882f8024c4801800800dcd005ef880a80800397005928803217c174001e12fd2800060811cf9002d1c803601b0e00060089f6850000e080720b578c0024083447d00027480460211c8032c7cfd3000ee080026908002e7033a5d006608ef08003008000e372877880fc54303000540805f9900037880a808000e50e80388096080683f000234803841434c003c08012412014b480040800e3b0026f48122080ecbf0005388034088417900009080ce02d2e4005a0e9200001801fb10007c1779a80038080c9790008d880a8,
  0x801d95002c58800e0e7e5c0016407940004a07ce64002e08096cb00105080380cba20002208f03c700006c80260211f0003c08001eb0e6b48801610434c001a095998001802aad800640800017080002b12d381010e0802e3300f87c80f008007e1147dd4862ad167f0003805d440006087920000c408006d35674088002087c1e900005c803c52ea0c00421a44180010132a08002408007d3002670802c7f6ca8000608030c700b20c801c080d01f000c54807a080008308000fb026981001e093994b000014803607d4e800180800c8908a7d8800618b87c0022080462700a188804808014e30035e8800c882a50005a276eac0026084762900005080583b5e00004a0b80c2d0000048096080aac90002c081de080890900c06c81d6036d58001208009355b24c480462593c8001a01d94400d2059b70003603fe74040609130800ea,
  0x24c48c001a3fac7800400933e0d000018807e053f34005c7fa81c0010098bd6500000c80860800779021898801e0800a8b00187c80107ded7c008c01fafc00400885fc00602ff394005c08009fd01aeb4817a22e1a801a4080391d001f30806a01c434002c08011691367b48456028d1800060800469a668ac80040800cc700342c803c100008b12c1d4800c080c96b002814802a080010d0fd4a0800c08000ef080033700f22900c808005570037a880220222e400660800a3101a0b8801e1f73f400540a743c001a0807b77000f50802208007cf00ffe480b0080302300094c80180961ac00060802b3300a0f08028080013d05136080840803feb001ff880600803b59006f78803802cd28005e07c37404e208006fd016108804c0805deb0007b08006081e4e5000384800c0801a030397bc809208000ad02a338801608001fd0084e481b20845bc900003880460811d0d0000fc80422004180030,
  0xce0314027008005770043ac807080fcc4000608006830560b8803c080052f0bb80080980800d3d087b5080427043e4001608001c9020ee0800c0bcec8022440eac001bc48d7c8002808029a7029958807e876b1c008015fcc4014e080249b023e20800656372400540800133618a74802a02e3c800060801d8907ef54805c0bd89c000c0805bb1020b64804213fbc80004080189d018e1080240224e800660800313008d6c805a1775b800c00802263005f58813208000bf08001610e2b6d0194225dfc004003d1c400140800977162f0480244a548c0004085decf000084802a08003cb016e90804e378e6401640b0834016801e0bc003008075d9000584806a0801615015b88800e0800923004e6480d008008692179ec805a08b06b30000788002035c54004c6a8594000c21323401da08004eb02b8f081340fe1e801540800359010080802a,
  0x80166d000bb0807c290b38008c08005ab20bf60801008ff40004807ef900032081c5d10003ac803c588694004675e568027e08007f71e938c8100146ea400a8080073721452481a0080153d04a2c4808e08002c502bb6082ac022cc800746cb560007c080045500be6880120815ddb00072c80260626d8002a092041300004c80120800bb711f300801c08007cd599568806e0800fd9001ef4804208095e300087880100811629002f5880860800cc7001354801816ce2c00dc2d564c01c403c3d40034080061100a044803204220001320803c1100dd84801034b6e400243ba54c001e7856b800c2080e42b006adc821615a5e80004840b40000c080274d0008588026085d3c004204056801360bd5ac002408004cd00f2ac8116061bb800300addb800820800295013ca4803c2f6fac001e080077903eb208030ba9900015e,
  0x84e1570000708048080009d25a14080460452dc017c0683fc00280800335012f24800ebf0930003608241ed00036480640a2a6c900000c80567407d000b40801f0100cbd8816008002f50aefd88264080051b8d6180800608010fd1137fc80420808eb1000750802c0849e47000338806a08005b301d88c806840c93400069c7498002235508c002404a454033e08004ff550ca0803a09533b300000c801a08003a118e0088010080017506c3a880801411480024029470005a541d3c00060800a21003fd080100815db70000f0802a07662c000208002ef742bb880120816fd9002924812c0818d6d0014ec81ec0bd14a3000004821606d55800060806317001654802e439d100014510c98000a508b2400621a9a10001002bb9000260807219013a0c807008028bb051abc801e0800bc309a698805608003712e44c480363309b0004c080157d017688803618873c000e,
  0x2c5f0000604358c009009de740030024dc400040801bc5032de4807210000d3119c28800c080004306720080260809917000544801875877404a2080615701fec0807802c2b0000605820c007808426190002c4804a0800fa332bdc080180784f000660c2a34000408000c108001a310a755002a03c168005a080404305231481f4080249b007abc81c2081a9510005c88096b543fc0012080b14d0017088018080fed7003de8801c080010f0606308036080564b0051e480140b4554001e080079f0127408040080002b068ac080480817d190000f08018080003b387180802c0800e6b007b28805243821c006608036af008cb880740800e4b028f308028029880001808000a301e6f080120800191080051700d2b5001808004a924069c80300807aa101a22c806c08006f1003c3c80e40803acd00066c827008073e700579c80de0804bb50013e082f4065ce800120800b99003954802c08005fb00f3ec8084051c2c0012,
  0x80018508003010202c102e8860710000a0800455080045d0100ed001a2b4888003c081604f0002f080a202290c01f808060cd006c94803002dea4003a0ade0800140811225000500804eac147c001632b9c80078080da09001ab8803c08000e3080038b01c6b100120835b4f000054802a0800b57005f28803008000c10751c880360801e7100081c80060810f75001c808018080010d080024b00fb7100300800071dbe7f0808408003f1014b08803e0800251009aac805812c75c001201aec800180803299000b28803c080014b08003c7012091002408011fb056ec880a80801dd7000c48802a080230b06857480fe0802e030084c880040a9e00004808001850980d080a20999fc02a627402000f81966f00018680d4000ee080065501f6bc80722b260000260804fbb000c04802e57e4d8001a38f24c0006080064700e5d8801601c26c002a026e9802340800119015c9081bc095e9b700001880020802615000e8c8012,
  0xc21d5c002008006cd047d34803410d4cc0024084b4c700003c80140814d550015a48094046764000c08003a100452480188fbf2c001e9f0e580014080083f0ce8d0808202cf04000608008dd02d3c080f0080099b002ee0812e0befa830000048120192634019e1c47f80010080018d0a8f4880aa081fbd30008d48096080043fbb3078803a13dd54001e17689800480800815299c58800eb1f7ac0028080118d05a18c80362be510001a08004cf0a3204803a0db558003c023670002689083c00942282dc0054080472f0218c481ca080044534c10081485a9f900020411d1000400802b6d02f5b0806804fde000360802c2f0632b4800c08009d959b804802e0800017080006b140a01403608279e50008dc80120800d810076b0802aa079dc001e0800287013c20807e100002b08000890b10e500960820d71000528804a080edfb003ea481d40801b4100097c806a503ce801f4,
  0x88db4100003c829408004812fb23c800e0875331000068803c28fb20011408068110025a88046080121d01997480120801db305b3c8805a3f6fb4019408007d306e33c802a08035bf002798801205bc1c005a072a40000a08010b10538ec8030080e0050006cc803e0904900264080103d0c56f8800a08597400720805147000750805a38d144000e07394000840a3133b0000088076029cc4002008f024009a28e6a8008c6880c0000cbc2ca8026a1211e400460817f830003d8807e19f3bc004201ebb80020085792f0000888106665f7c01fa67a5e8000c0800edb0011b080940801f4b00ddb880965d456c0084077ebc004e080085911f41880320808d0b008084808a01f60000220802d4d00053480304d6b74002c01a63c00721b74e000880270f000a808009d900fcc0827820b37002160801ea100851c8034,
  0x842d21000038806c034ea0040e083304100035c811a06001000b40800c5b08f6f8806a0808f1d00d6bc805403534c002408000c7035cac800c08003713fbb14804e082fd590003308018080050924d800804e08000bf01aa54c04e080c9170002e88038080067f00a778812608001af00e50c8054080063d18a7e4817a0d999000340801159003bb88030082b51700007880440c176000600801b2f0270a080040819d8002404ed50003c0818cfb000af8801e080127d00735c80060800ab5341610808a08203db0000cc80185946cc0212080312100054881f20800fd301048c80165184a80012d6d4cc00140a2ea5500001480041f61f4005a080055d009a508030080128f00d710817a080032912816c80a4080026501118c80061fb2d8003c271a50000a583c5c006607257002ea08469670001dc8028974de400e60820a010003e08028080025914919080205c0350003008005a701703080ca,
  0x800d4f05b38c80202cdb9c00b4080f54700034c80fa0732000054078f1800380e39d8002e223ddc008425d9940092080150500376083ae0962bc02d408030bf001614801e08003e50ec6a0806208010a5003694800a05a378000208018ad00378480100816e710001a480c00ebb8400382e0c64000a08015cd009ea0802a069bf4003208053410214a8805a080006d080020b0a891d010889508400180800c911e19cc81fe080014bd8c8088040ba6c780062080025f064ba4801cc8b17c000c080260b09a68c800e0f4b98009a03e69400361beb680084080a4d1001b6080240800a6f001f6880a4b1b230013c1008d80384080002b093d5080c208089390009348012166a18007013897800120328bc0074082909900040c80840801efd018164801206c5b0000a12c8940006080c98f00021080120800685d0e6e4805c0807ef100ad6c810e,
  0x7bbd0004e0803e0f05c1e4804e08014211ef52880de2ba22c00c608010a5000ff0806e080032b0c7024832e08002ab8b07e88158080401b005a0880065e6a44009a080003b03e7488048b51aa8006e208ab40078080179f1ce4f4809008002f538db54802e08076df0004b080860f75f4007208070e500920080601292c0000608080a500100480165a91f8002a8f0e5c004277a150005a08091f1007c74800e08018770116e0800408018b30075d8806e08027a70042ac800c6d0a9c001808001eb25ce4c804001c794025208701c9000030803e23e6fc006c080038b2e10ec806c0800ce50237bc8054082069500059c82385d80ac02c608003131eac40800c089d231000088801c0807385000630806e08004c7469ae480ca08000354d988080180802fe70010b0802a08263cb0003848032023ca8002a740524004e08000a708f138800a0800cf111010c80501a1ecc00a008b37c500003c800c,
  0xb53ad00210080008b02ac30803008005f3004dd080860818221001afc8028080033700cce480b00efbb400b805690401be0803a51005258803c145730003608000e5080015b085a2d0042080062301f40080660a7f3c0046095d4800ec02f77000700577b000e0082e109000a90821c0f2d6800580800595005388804208002dddb51e480e07e1354001c080233300eb1481f40819c1b000884800a08005570c23d0802065f170001003bd9000a4085568700018880340ca2c0004a0823225000fa4822611ad2001265392a4003293b090002e08005cf00273c800c080014ba7ea04800c0ac3a400606c396c005008001c1177b4480f6056c6801080801bbf01bfe881c808029d706f8a881dad7e43c00520800059080006507a76100c00800eb70062a0808a27ca2c00503cce54001208007cf202ce880160813f2b00012c800e08025f9012c40800618d01c0022,
  0x23a78004e034a4c006e2645f0003c03a898005e1062cc00da080009d020ff8800a08216050000b4806e0274e803a208004cd0032b480120804d6501e79080ae59503c0468080047f27dd1480e408549b900021480524bdbd8000c0803ec5008280805a0805c47020b8c8002080051b017438800a02192400ba4e17400048080166907e7508026074be400404b2604000e09ef08006408000ef02be0080060801a03000aa48030396ec4004205c190000c0281b8000e0dd9bc00766810300014026d38003a080c29f002ae4808402b8b40066080002529f580803c03baa8004e200874005c8bc8bc004e080003505fcc881b008024790c83f880cc0800067077aa081d83effd000260514c4007c081068d0049148002080ad5f0001a880040800029080013334a461003608003770239f480d40800ae7001b2c806a08959ef0000788054,
  0x808dc5003414807e0802b33000ae080560a3ab400720800647008650800a1ed98c0002081eb510002a88066080003b18ea7480100dadfc0084080042db8fd1c81d608005fb080083300381900d2085b1cf00010482460843b0b000388814867f3680018086405b0001f880b403d5000086080030508a094802a0802b69097ea0804e08003973f3154800a0814a6d0002708018080b1d3008040800c01cb18006e03ee3400905a85c400340b0d2400c6594288008c080da290004a080a08bd2e0004a09a381500001c80ac0800493004944805003a4a400300812b3b00022c806608428270000988010189b880684080121f004980801a8ee40c002e0805a1f00267080120280a4002a0801ca30007f880324e9184005a08001c945cc2080ac08125d70005588020080009508de6880f40805cf9005520800608005db01e0fc804e080682d000798800c08017b30106e08008097ed00076bbed74001e,
  0x809ebd0018c88046080070936ee5c80e408863f500003c80800a01ec010608000590b3718846e10014c006c08189ef0002c480200953fc0042080aa3900208080040800bdd074868800e080a2d1000e54809604b89000700800083080009723f911003cb56788001ea801ec004a080f40d0007d881ae08951401d60801f9101b5008040080098f00d380802c0ed1b80028a73aa80008877d78003c080317f001450807208013df2f6f2c80060551e0004e080315d0210a48052752e2000e0456ee0001c0800097bdd068803259d0ac00163fbe680206080236b0014d48352080e8bd0001f881460803e230003bc8046080634f00201080245825880008583058000a09f714005c53435c001e2863f000c66818e4024a08000b5419310812e0800a63001694800a0800cb3001860800c5526a800443fa8400004029d7800320802987005c54801c,
  0xb56660037c0811a950002e882a82172b8004008000350b3478800e71674c001001caf4006002fcdc001208019c70011288008c2a538001c08094e10001b080360d8d14000806217400780718cc00480816a0b00036480b40567a40070393b640132080136900a39881a4080340000e027fd4001208001e7784900802a0800fa305519c80060800119018920807608004b11acb2c800e0ac9765000008804e8f0ee4003c0800acf0b2d2c80ee0806f8f0132a880ea14dcfc006060dbcc007228d3d000260a92f40012052840000c0800be9006ce883963946c4006a0814fe7000858804a08538b50000ec80462b0f680002102bec003011d28c0028080275501bbdc800c080e3830001a4807a0835e25000058820e13625400720ed8e800500815f910001a8802e2a79a400e68d3e0000400801c0900c1808014,
  0x801993001000803a081e84b000474800c252ad4002608001f70418e880de283c6c00de08005ad2417f0801c090423700001880b008089cf0012c8803654ce740192080435701cfa8833a150dec00a217ea7000385cd76000a6afe93c001a080258d002c608016080034700b99480da02cb00001e08004a900a7bc80820800107221dc081380802add0314d0814602da0c000a0a2ff0006001c47000da10f2a4005a080011508006ad00fec9003c1e15d0002808001eb0078c080a808001fd79b03080020802ce300ca8483182e411c001008003ad00846c800e080683b011b008094080ebab0002e880628dc2b400165248f8007e17f10c0050080006b080078d025d5d0066080004f08001a3161481003622eac400240801f39012bec805a21f54800e4080346307d7108042080009d08b684801e2e04900042072c2c004005ea7c0030551afc009c08001a3080075500b4fd004a,
  0x3a91f4004a06a5a00010633d800006080006508000b5afe54d0030080014b07922480a21c2690007203f99c00543eac3c00e608007e11727c8802a02d10400c6041e48000a08056710063b4808c080033b06fe74800a0ac9f8000c0800277727a40800e0806a91019a2c8064027dd4008c0806f7d0110248010ced09c008a3059700162082861500009c83de092720100003082dc84ea7800e00800e21006688807e080e6390026248018080671f00ca54801e080c6910012d080460800ed503687c80420808ec7000ea08024080002b080010106fb5900540800397006f3080242d70f8002c63b510000608095e90056a480120802f270a0de08024570c080006080063d208654804e0565f0001e15488c003408260810005dc801201fbd8003248e8f40006082a88d0005d88018081a7370000b8809033ccb8000c17f8f0007e0802bbd001144800c028b74001e,
  0x800d3f0315b88024400b50001e2626f4003c7cb1cc001c08010bb0028ec83da081ad77000a708010080042d08005c90048310012140ebc00021e9218001208013ff00da548040863b2c011406e64c0054080008309677480420800b230044108066080023b02259c806804f41402fe1046b80020080cf61001828803c080099b00332080ba080253100197c808e08007eb059b5080a20802e2500eb74803e0800a7f00ccd08004080159100abd8808610f9cc003c01f2940024718f94014e0804fa50011a08026040d44008208006d91ab710817c080116f0072388054080008308000e303ce3100100801cb70096f0802c2146b800780b56d8002e080048108181c801803ec94000808006c52dc41c80520752b800f80800c91003e78803003e28803ea0803a2b0136fc82f4384e84000403bb74002a0881643000120805608107c3001f04801c06d71c0018087a191000054800c,
  0x80016f093acc81bc0258ac03700266ac029c0477d4004608130ff000708800e76d9e4002ea3aac0008485b8b8001ebd85d4001a21d678000a54465c0072080cf6d0001508012080007f04b0b48008025a2c0010080023908004a300771d000e080007108000d30276e1003605149c01740801cb501b77c801208007450265d8821c08054a9000970801c219fa800a80802291002268800cc7da300008322900005e0801763007b6c803e62ffc8020808002bd2a65b880800832a77000068801c0800abd4d058081160f8a4c012420b1c402dc756c2400020801499006b50807eb5c80400520805afb006990801e0849cb50000cc805003b6cc00660b75c8005e6d170c0038080102b00fc8c8010080018d00bf04803208073c9008278803a0800f176a2fe480a209fba0006208004e100d1bc80a00804db1026c9480022f6b8800520801733052f8c812e,
  0x805623000c00801e081dd9b000534801a0802197003a70803a0a32a8700000c806818be6c004e507170000a08456b500003c8080080668900110c800a081b4f10005e880900800a2100d338803008000df080019102bf9900c6cfcd14000608007613eded0808c080187f0ce1988150080017b03a0e880ae1da904001c0801c45000d8c804284bbe000240800e571aa0788026080016108001bb042cf50046080913d001080812e08022a30dc48c80be2df1c800062c8d64002c21a24400ea08055c9000dd0815a051f3c04044346ec000a9067e0002a3b028c000608013ff000b40805008000e58f4620801c0800d13004f988078080a577000d0880e0082abdb0008c88058364188001e08010a300585c80a20800a3d1fc308803889c4c800480804c7900f02880660bc63d10000048016080015d080016f1fcef100560800139029d74807809036c9000014808a0800329004d20802a08035bf009524803608091d900022080be080038f08003cb00ca8d0068,
  0x8026530686b4800c07a7a400641bf804008009409d500001480cc0eb36c02d003485c0078192994014a0908f000220bab64002a02ed880008b4f4a8000a081b8750002f480aa080049d0074808028b59cb0002027e93000220784a4006c023c6400600806db1006744821ed88ee801b6b42a4c00521000011456348804808adff90000188042088f32d00005480360800bfb5d391880740800db7002aa0829a08059ff00d61c8096080101f1a98008042082361500015480280808351008ebc80180800943027abc807e247200001e085a3400120801a2d16a2e080425a4a04001e27cba0003c01c2a80026083679d0002148010080009708001073ba175404808005db8e245c809803fe9c003a02aaf8005a08009253aaa848026144e080444081c11700014081240802965051468804401a770007c586ab800303c8e68000c,
  0x219e80012067d0c000c09b8f40054020ec4009008011c5015f8c83162108e801380810bbf000138822a0845b8100004c800405c24400e608001bb0800301035ea10084080069d02ff4880580984003000018804e08000ef8c76fc80ae0800aed00f7b0815c080017b0136688026080b8210002e4801c08001bb01f8cc802015269c000c08249430003f4801608005ab03d7d0800e0802195000a4c805a080a9b10017e0807008000531755c0804a01b07c006a08c2f8002608773c00ca080020912bad883b0b1c938001802c25800ba06af3c004c3ca104026a080008308000c52344f900600fb05801e00809b77002d48805a3cfaec001801bb04005001b70c002a46fa500076080189b009b4c80020800de73979c08022080134f00f15c8006648ed000020833ffb000094803029f5f4000c0802285000cf480ba480280000608052bb003acc800a08b3e0001a,
  0x8005572043d8800e62198c00240804d3300305c804004b5ac009e02fa3800ba0c0ee401420c82800002d664540016019e900050081a9c90001d080429725d4012a0810a8f001d58805a29c3ac0218055e440028080055100510c80123316800026080002b1e6e3c802a082de0001e0bf954004e080d013000d488054075d600006080476f023b54802a1b5200006c08a1da90000288030080ce4d0007b8801e3f0424005a080017bba8ba88052080bb2d000e4c80c80807aa1007d3c80640ba75c020a03d398047608001b71682a4800a2e4b980012080217306573c80c8080017b08001911553d50030080531d004f24806c080287502365c802e100009d43db80801e14e6ec002c0800b150044cc8010080085f00351c800e379130006405b848000655a46c0024d5ad040002048af0002e080391d00d464805cda861c00ea,
  0x8001b1012ef0802e0800eb100105c810e0802f4b0208f88006971094006e1290d0004e21dc54000a08010731a06408002b1c0c4008e0d4460014a03fd4401be080050b00c370802208016cf00234c802a0804df9003c48801208016330178ec801aba34a0005208009050044ac80860412f0001208030bf05b8dc800a080b69b00022880420693b4002416edd4031a08005b300ca7881c808000e324765881da080156500264480240800337253e34800a0800ef900a0f8804485ebb0001e08008530114ec80a00647f4000608010e71360f880540632a00050080046956f24080486aae3000040379c800780800259380a48806008052a5000a9880ae080e4d3000dec805a0801625001e18811a080b76d008124800808012b901935480a2067a2000ac083260b0001c8841a08003c7039dbc80328b29d0023808000353efd008014398b180012034d740028080014b0160148066,
  0x9e41080242afda34005808186790007ec80560873ce7000088803c2afe8000121f128401140800a3d00cc64832405f864002e0288f000540805bf10027a88096af284c001e080036d0b448080c6080003507fbfc801801d9f4000807198c001c0807f43002e2c80082cc4ec00645964fc003ccf8dcc00920800d8b855448804e0a43ec028008010c1003e64808c31fd9c00160803139000c788026080073700babc80be0388e00008cbe0d0001c08051b9000d0880020688e40004027f3c001e0800b2d01713080ba0e685c013a0801e2f00a268800a08063e9000324805a03b160000e5c75d400548dba64001602b770001e0800125048c84801e080c1db0002b88056038eb400d077aa2c0024080259d00da64811c373ef40162019f4802c80801ca5070de8801a08001e7011abc808208002870472208008,
  0xcaa0440078081409900067c84ce188878005413e530002e08005d1114f548054111a2c001808005773ebdac80240807ba10059f4802c04990400b40800b6fa0376c80c406071400240801583000d5c803608006490790f8803c0801acf00c7808018bc3c1000aa08bc0c003cc71b24005204c4a00012054234002c08001af010ec4800c0e650c009c2eb814005222bb100056080154300546480ea0eaeb002dc0801ecb081c0882ac086954500016080b4080222b06a6d8806a06b58c00060206e8000c08132af000a808048074fd00018080346d0006c0800e0e53cc019809dbd400e40808c7b00154c8010087de0d0000248014080037704b0f4802208014b70029a0807a251764002808000493a398c80360351f00024182478002a0acb54004e08001f300ccd880360d7004004216b04800180d7bf80120,
  0x1f7040020c9924400302b02c400220800ed5005a1880aa9d699c004c08001a3015c9c802a36fee8001401bcb000a208018b922292c800a080356f0008288014081d861000f70801255da340018082cd6d000094801e6af8e0003c03ed580078268178001e01bf040022100006719da7881ce087b75b00003c84da032b08000c0802f6f001b908026024c0400580800043203dfc8036088036f0000d8801e103e54000e5da1500018080fe00024cc06e800360801ab92235f480160800a9f003a8080c6080253d0024b48008c997940004080095f004e3c80300801dc500951c808a080045d13cd8880c808003fb00665880c00999380012062944000a39c7e00020047aa0001e3adc740058080efe90002948138044d840026079928003008024d700ec4880cc596540004208004930b4b3c80062e57f00006,
  0x8015c500814c801826f4f40042080030100a3c0801e08000656ee4d48012d4932000429fccc4002e08000c50b22008026081f93d000214803605739800581e6018000e0810a0f0031ac805808d3fc0008080052f080067f003855000c0837b73000124813676cc98002608abec0022080094f0041e88042080035b00cf6c800c09525db00000c80240800d8103e2d4801e0800209019b4880b00803fbf00ef188042090b1270000148004080014b01bbf480062110b000140bf4280012080008b08000a3094b45001e0800a8b0576f880060aabe4002e08000ef024ea0800211d1fc00120868447000028807826103800b4080023308003b300c9e1014808008c3547290806808113270022c081c001af40005c0804b43003478800c08015410113b0806a086f20900003c8002080812f0054b8804e0c06d40250080187d1d4b94817c08001b100d43c80a61077a80084082f38f0000f08036081325b000c248012080071f2101808042,
  0x59090005808099e5001500801e0807a15002f34804208019790033c080200c800000160b18c40056082e7c30009e8800c080085d50e8d080041e484800b4080021d4a62208060080010f016da0826c080e621000118851608001510296b480760814ad30000f0800c094608000255786c00300e4f2c001602110800060844ca100003c803e8437c00028081e1cd0001b0800c080074b1e1128801a0c58dc0046063678000821fc080082028194002408010f113274480269916d0000605c114011e0803c1f0296e8808c2aa5500010080015b06cb1080300811f59000210807e02ee0c01861428a80030059ec800080851f830001b8864c032400008c08008a5003418801c082f50001870998000240800cb90e9778801e080019908208c801e47e140003c0804ecd03bda880440813171000940800c0805243028f28803c4e9170001e,
  0x2236800072080187122476c807403ed34000c080031d006874801e01ca2000581ad870002a080545300756c800808cd6af00001c803c8fafdc00183a77dc000a080230b0217b08020085dac1000070805408008e11d25c880280808f9f007a888002344e3c000a8c514000cc080127d42d608815001ace802300800e2700363884a42a50200034080011b1894f8800c08040f705b92080260806139015374808408074b7008e7c803a02b458000c08035a1009000800c041928002c538690001e0802e5b000b44805a0800043080028d046421006a08008f501077c8026080041bae1b80801c08003e5415c088002025484000cd413d4003c0802f83000de48006080386f05d638801c0de570003c08001c9017358804259edc4007808004fdc7ded480c608004630175c8807e034254000e6d44a00058180001f2d825080500802e97001090804008000df0164d080240c28f8020c,
  0x1124e800440803121000700805a08ff223000044816c643f14000c08310c70001ec80ae080006b021600800e25b13c003c0804a6b005dbc800a0800c410152588014d82fb0006601af8c037608000fb04c608805ca06340031223c63c000a081ac3300013880740488e0002881a770001a090074001e0a49200030080032b65558080a007d7c0002045a10001a80800ffb5c4f30804e6c987c003808009890271548084c223c4004e080006d07e50080c40800503004ba8800e3c1264001e089f200004599c580012080004f2912c4808a0801b3b021c60807e080051704212c803005b10400060417d80048080025f028c08803c67fa70000e29701c013208005f3092f90801c0bc238001e08001cd01ef9c8368080006d05143c80ca0782b80002080a3f10001dc803608c918009a0805e570113c4812e02f3f8034c,
  0x8071fb0013b0802c061b2800400802983000c1880860805209003f6481ce080031d020bd080a00800d1f0415b080620863fc700010c80240800853010994807086516401162dd5c801740801faf039fd0804608ee79f00003c82a608e36d700001880421b720c002c20b8ec00480800335080080f0067fd00720a78e49000008801c0802f410005d08032026e84002a0807e0100297880460e5c8c001e08001bb208fb080300801c13006c3080c00800aab18e550803c0800cb30ae4f880860823da90001dc80540834b8300016c801c08000950800151565b6d001e08002a1045c9080f0080032b0098d08140080fb8f004e7082742d3648006e0802ccb00def4811a0800067059c1880c016fa38001c08000d317070080180804be3003a50804a080689f00083c802e0799200108080017500a89081a45f5f98000e080020b024e7480300801613008ad4810c080006103c984823c0800cbb709054801c080036d04c56c802c080142118718c801608003a100c240809c,
  0xa53fec006008003b90316cc804208063e9000c0880120a97ec00060800f29054cf8805e080242900ce34800e0dbb30000a0977cd100000c80260800a8b34cb50800c1fe5f8002abfcb7c002415868c001e0cfda0003c47f2e8004e08051df000874800c14b1bc006c082cc5100007480600800dfd0c1a2c810c08002dd080046900609d00b6db1e08009acb678400020811a1f00046080905f4980004e08121e1000f74802e085e34300022882781fa5b8002a08012b32e3d8482fe08179ed0000a880180801145002208801208032c901f11c806e0802a4f0939b8800c3d0300008e0a9015b00000c80ae43b2b800060801835000ffc80062098b0000208036f7003f7c8042080fb47003608815403324001640890b3500005880c4080016708002e3015631000801eee0001008000590a47c080260802a6d048554808a08000df0c3820800a0800295218e14802008023c5012fbc80c60800239080040f0066810028,
  0xbe8a8004ad343e4001c31fe0c004e3fabf0004a0cba1c00c00802ba90025f4801e2cf4a0001c0834b970006488008da6e480034080cdf1000750800c080edd70001088042080002908000710be9ed000208036e3006650802e8cc93402a80800c0b0120a4808208004a905a7e081680356700108080035b08d60080120802209007ecc821008001e70e933480360d24500156029bd4004408000670abbd480c008040b700081480061c70500004081e3350000d8801a14d7b400360801f51000c6880400800445510dc88002102b24003053a31c002a080cf550090b0800c080b5bb0083c880600800d810125c8802e081c1450001bc80447f027c00240f272c036a0881f2b00004883660fdefc00240ad90400320f16a0002a0833c0100044c800408011e70d0284801870374c0024080008b08399480360800577082920800c080cbd50018d88020080075702b0d88006,
  0x805d0b004a88802c0800de7001eb080d00801d350097508002080035f0207bc8046080d0ff000120801e1c7d9c0044080035b080036d00b445004e0800ae7013d80803c080044f05bb0880120803b5f00115c8040080013d02427c800608002dd03763888d60c321c00a40803941009e2c803a80d1b0005c080006b5d681880220800119015114800e0812d55000f988012082f141000064800c0802ab90009bc802e080341b005c408042a17c24002608023950355d08030080754d005d708016cd8324002a27a1d0005a01e624001a080064700e49880288b9f98000808498b900017880060804111006424804e080013d09fc2080160808105000ad4801e01a6e8000808013eb002cc8806c079090002208003379b5224806e08004cf01ce50801208001b7008f2c803a080092b00223880184eea18009c08016e519b630819a080279d0199c4804087063c052808008f906e3dc80cc32e4f40114022cec0086080062f0390a08064,
  0x800f6b000f408028080260b06dd108018c8ff40003c08021c7003468800c02ea70000e080a7c90003dc80547628bc0010039e64000e02dcb0001008000df011d30805a036c8400560802429005c5081f0080201b021570842808001cd08002c502db01020e080155f00155480300800241051a5cc0060800c5b19a958801e0801ab9180dec8006022650008a41c3ac000e1c4f0000340801d530015a88014080015b02a590804e08337e10001dc8042083f4690001308048080d9eb001f40801c08006790460f8801408d80f1000020800a0800425998094800e0b86100010c8d0900024080232f00c498803c0bb9b001dc8ba998002a0826b63000284802e666e28003630e784002a091332900004881d610000c003008c59c00942bf6ec01ee080064103c32881fc08001af5679608032083074500011c804c03d044000e080e1cb0019d880a20822d1b0000ac80221a5380000c,
  0x57210003e0f3e8400d008cc94018629d76801108ed27800de0805deb001f4c818a08018f5005c28807a080177718194c8096080084100728881fc0822163001500800c0800c2f61ad78802a78f32400e608001510192688006082ae6b0000d4804002da5c000c08001c902a48c808614a1a8006408031d50085508020084df0002a08005b300f9d480c412e9dc000c0801b9d004344806e0c01c0005a08002cf01366480840814bb700010c807e0801b230046b8801008019310073988012051ccc004e083bedf00007880aa080e585004984824c0801723000f44808e06b760053c265b380016080011901277480c6080025f009ab0800ed2697c006a0801475016f808048080094966cd50801e0572f400060e00580006517d940060080002f08001d3145f8d00141f1954002208000c70c1ef0804a082d9f500022480242beb24004e0800223366238803a080095902cb148062,
  0x95da400280827a870008f4803e0ef4080064647dc000960801d4100e7fc803605c988002cd38a30003a04e8f4000e0800511081140805807c23000260802ea300358480160801aff00bc888156d2d38c002408008dd028cbc8020177b5c0010037d1c0038c7d8cc0064080092f0b8a34802608004d5178240803408175e1000228804e0f27fc00d408099cd007ff48088437e5c000860cb0c001008017f302399480b4839f3400c8080b8cd000134808a0802b3f005cc880be0950dc017408451f100005482e20806647016320803201f48400763929700008080011515fec0805a0c7d0a9000004802408020e3000c2c801808000890bfa1c816c08041e701c5cc806ea057a000460859753000264805c082ef7500016480dc08376c001e0f21a8000e0332540010077afc0042080033b0800359005d4900da201fdc0066d0b26800dc,
  0x8046df000ba4801c16a73c005a08005db685260813a0480a4000c080002b1c039c8180081e61f0002b481620800be112a15080ba081bc91001ef4800ada701800200800277020be880700ad20800d84453c8001408001e702b6708004395cb8000c4cdbb000ce0759a4001c08029e9004ee4812c0abe1c00780a52ac007a08192000de337ed400d006237c0066cb0da8003e0afda4001c04fcd4011003a57c03587d08d4006c080045d02fa24802a0a69c8008c080094f00aff08034077598000608005f3c10e24803e08008db2f3f0080160802dc5046164800208018ad0023b081260800bb7a8613480520800bfb0014a0806e08007bb51fff4802a08d5f0000a5a47c4000808b8e5f00006480ae080007f045850811e080033d010f2c80c2080069d005810811402d39800724128ac0006034c8802a6026a04039c,
  0x801ea10670d480307e090c0066080103f084210805401e1c800420800517042b948054082021b0004d4801a4135480126219b2c0018062f6c002e3dd67000181001a001080800a57009e1080f619688401ce1e90d8002660957400e20801df900be68800e080c0370003a4808e080102100dd40800801ae10002a01ab1c008e1000107106ec08188080008b05467081c80800251080033b0369210120a8baa000700804111000780808a090b04009608017f5003e40802c05553800120804ce7003d7c804824d444000a0361e000661904dc00144b103c009a02db8800860800c0b10238c819002490c01380801607000c8480a809d7af100000c8048053364001808018b301b20480021b8618000a080153d001be4803615418803ce08013eb0044a480967478000034080274d043b48800e04795c009c1a3f74003c,
  0x8052430087c0801e08695ad00009c803808024cd00e45c80d008c37d900006c801a2848c001680810dc50012b080100803b8100a7d080ae080058f0063b4801813cddc011004e05c01b03c539c003003f3a4001e30c6b8001c088599d000030803608003052c3e448066150498004a05ead40042080175d010060801008250000900809ce300042080b40800071022ab8811414127001fe08018eb131c9480120800dc90017d0803c0803455000b2880d408030d7000b908016042a8c00c808006d300be3480580800167157494805a0801a05000ff08026968b04003406dc2c00a408008c004e03a0b801006c1788017ccb63e001ec3bf6c8001272bb6c00a6071e3800f00b017800da62eaec01ec0c5cfc001c059f7c004208042dd0041d080200807e6100253081800858a1d0000d0800a08013af0a4334804e0805a3b0024008012,
  0x800ed100422c8018080337900188c8046080aa6b0045488050bc52b8004e06389c000c3a7dec004003aecc0020080238f029d4c80540803daf000b2480240a19973000014800ab04a5000800800251007870802e08058a3000d448014bfd3ac0054914cfc000c080268f001b44802ab034b8000609b2cc006608012373a8fe0802208000e50185ac81d40220a400380705ec00ea2ca4d0042aba449400200888aa1000064805408021490045f4802e0800d0f006d38802ca1e7c000245bd99800049becb0003c53170800422b947c01ac0802b6f07d044800608074ab0077f08018081b5570002e0802a5cf7ec0018080122b02839c8028082f90300005480300807d4500543c802401d58c000c167d6c000284c9f800ca080034702b7ac80860800fa30fe9c880c40800049047b20804208007c90a8f84805c023cb40048339d24000a,
  0x800b5700ae9081b0083693b0000f0800c5fe69800481b6348005a0800eb9001d1c800e0804e1d0006288022080958100195c80740b42cc0036542500003c254f08006008028610013e8802a080007f0708dc80540802a4f0b4bfc803c0401a4001c080063d4749b481220800df373a1e880282a7b1800200800d1f021338801e0800755004bac80360218200028057870008c4b2588002e322194038a08001675be34884c2080244d00cdbc80020802f6f00c1c080480802353000d30803a080a6c10002948014080422f00076c801c0802cb7007fd4809c0ec99400420574e000140283e800467968b4004e080061702bdd0807a0a09311000014801265e9e8000a089358900006c805a02e71000140818a5d000e0880060806265003784807204f148000c0242c0001808488ad00017080367bcea4001e0807f39016e28800a330f3c00560802011001c888042,
  0x801d9f000cd4806c08cb753000034830a080089b002d00803c0808a4f00520880b606c694010e042b00000a080004f1f0adc803c392a54006201d51001840d6e1801b00801a3f09a218801404eca000780801159019a5080220340ec00080808d230003c4802808014e32f4954809270b158001634c95c00720964980030080033d199578800808005d5007918801c080096b00597080b087a3d0014a079d2c003c0800bb900d1d484c2080010d08007c301514100a206c424006a148cc8000c080037108163080140803cbf016e8880160801d9907af34803801f0cc0096080a6d5000460808e0801ac904bfcc80240801543080d848086032f30004608005d1030f5480d2043200001a17d59c0046080007f72804080b00800ddb006460800a19d694001208002c508002dd015379002404d6a0003626d06c00f0895eb4004e3007c8035c0805f11009c408328,
  0x3b2f800841dbda00096089ae7d000084800808016552ca514802a0803299000670809008010a30637308048080addb007760831e5662cc010e473a9800e8080008b01add880180804cf1012828801e0802581000a74805a04bd38005608042e3008d04800a0217c8004409251000ae08207cd0004f4817208026cb0093f0800c275328001208021e905fb5c801e0800d7909919880080801e1313355880040df740002608cabc014a080307905176081cc0800a9706ae48809c0800aa90117f0812e0fdcb40102080125308bcd0815652024c019e08273d300008881200802ba9003aa880de41f3ec003c08011ef0189dc801e147a88005e01d904003c084146d00008480180800c7702ebb4806610001f7081f78801e08013f304602c802408000d312f624801e0bce08000c08003cb0070508080080fc65001c70800a3075b4003c946e8400960804955000ca8801e08008213fa6748158,
  0x8008cb415ce880280800821da6298804236cb1c007a0fe11000c408010af0012a880fc07afd000e018fad000280800607002be0806201a65c01de0216600096960384002c0d930c006a080094fd2fbb8808463dec000440801b59009b78802a08007cf052cfc801e01e698008a080d7090001cc803c09ccd4000c09cdf4000c028b140132080682d00057880220b5fec007802c07c01f808009c70023c4836608006df0086b880020803cc7048ea4804854d51400060893185000088800c0800cf10e0ba08034084aefd0000d880264d411c001e139bb0003408000c50276a8800c075330005620353c000c09085c0016080050b061500801a0800049080006727b21d0016080a60009e080011900e90c802a08005293aff908222084b0fb000034801657cba001340543e80078d5d228008e0803e11004434802a0801625014fb88078,
  0x800305006a88800c080031d0d3a20816e0805bd50010f480ac03234c00b03148940028176bec00420801307014508817608ef0400b402b27c000a0800493003e108020080004f080007f18dfd1001e080e1c10025948054023c2c007236db5802160219c400069db590002e156a1400320800779021bf083f6043f9c002e05f568001803bdd8000c78618000305664600014076718003c08032ad00098080100831c790008a08054084319f0003a8801e0810ca9000b3480cc4bee74016a08003b907289083640801139001668803887b498001608009d90bd27c8018c7478400360807e050003f0802a080448f01746c800e080240506d8a080127459e4004e080112708f7a0806604989400340802593003edc803608054a90006c0804a2ff30c000c080b14d00121c8004bdddc400784b6ce400141dab0c000a356be00074,
  0x4bb70001408680d10000f88024630680008208009f700366c826a08005b3015e58804208fef2f000024806e08039af001378800697a624004c11bb24003e04a428008808052c7008e68801ed898c4002c30c89c00f6368a3801d2080065b00dcbc81ac15bb04006a76d178001803f34800142a9650000a04cca4000c080082300824480ba081e559000870808c537c080126080ec4d00011c80300801867003e0c801608086c5000c60803227b93c008257487801fa08026f500a83480280800167bf6a6c804a08005f30057a08018832210002a0801ddb00ac1c81ea08016bd01330882840626c000d60fc894007e0519d801c8937d58002a01ca6400140804577003b3c800a080176301fc08801e08003e5003aa48002080074f1a71288022041544001e176598005001bbf8004c08004e106f480801808006bb00f750802c,
  0x8009050022e483e81bd11c00600800551395d2480561832d80030b5022800100832e550000a8804408003a91a296080700804d1b0006008006083bebd0000b48002080058f57f43080580cf6c0000206f2e4003c0800883007f04807804a234000a08003135b884080300800fd9001fe0805c08030910123e8801608000890800449049ced0018d61874009241cab800460841ce7000534810e03258000620808ecf004604804c080202700dc44801e080011524b388801408000b5049dc0802e3c74c40032a9fc00001c0966d80008625a4800940801241162f9080240800aed97570880e6019e1c015a0800bdd2a3438830208021b50c074c814e08507d30000a88026080136d007aa48088d11ef4005a083e617000048800e08b70cd00002c80c601c9300012082ffbf0001fc8006039f400012080410b00289480120805197005168800a086fa7b0001a4800c6a632c001426c23c015a,
  0x80721101357c801601fbf000144900a8000a04071c000808014e7081db4802a0c42d00004080010f255f7880ba07e7bc0006025788004e080edd90007a480320803b390005988004080016708002c5017401003c097e480044cc8300004008023d502478080080800ce503b770819603222c0090040a3407b2080022d1f7bc0803007b8e000220408cc0008b51fa4003a08001fd14b9c88012080501d00fd8c80240a7dcc000601fc200026080e0f900613c805e080158f0031f880200801a9303ce18808808004a3008868802c01c6d00012082fc710000ac80ac04efcc000804bf44001c04f0ec000c0802629000d2c800c7e206400a40804bf100077c802a05e420001204b964001002e32c003007a7b4000c366a7400504f2b5400c4120bc40030080078b019374801895b40401e2080539f01cc588342,
  0x3b304c000608005cf00b388804e08001a3074c7c80b608064f100f23080a008000110800175169951002a0242c40044203adc00a2080244100143080d02345100036075e640302420740033c0bf768002e212acc0024080b03f000ccc802c0800a97367d84802418001c001803bf5c005a022be000041028e8001e082a18b000084803e0805fb3005560801c2af5e8005c08005a7053e10804c623928004eb1776401800803745009834805a0972b7100001880020905e1100003480060808d8500be28803a0ab7eed00000c806e1bdd08000408002336dbf60807408009fd002048814208002ab281a54808c1c80a407300800907001e3c80180801bef00669c8012080df4b007098801e0b67cc005a024e5800080804e190078c8800c0801fa500fb50802e019fbc006e46e518000c080098503868080180cd9f0007808143d70000e080c6ce4acc003c,
  0x11c544000839abc4003a0803b1b000ac88012080123700b31c807808004cd00cbc4808c35fe7c00061bc6d000040822a87000a08801407d8a0000c080067900566881a80b2c6800c609ca4d900000c8110a6c9c401a208000b5080015d017f59014c095d7001f80802d61022cc081120800a6300357c813203ba18003e0812e05000104801c08103e1002dcc802436a6d4000e08002c52248a0801656f0f400980d96c40006080046901f3a8804208c0c7f00007c802403c1f4000a08003d72d46c88020080139107c048803a08018d900099c807808001f3016c74813a080144509b84080882d0ff0020c4c60e80088080015b08001d3147eb9006c0800509017cd0816208001750b6de481f408001cf08002dd03acad00a2080268f0007408102080480b0003ec816e08007ed0b76a0802e080686901ac6480180801a17000b6480381f5cdc00280804c4b00ed24800807837c003460003c006e42344000be,
  0x1741e8004087bd78003c0526e0004a0bd8740034080051b4278cc806c08007f715fbdc801e08000652af81080840595380174da1c60001e082cfc3000534809804e634009a08000290ba0c08092080195101984480421002e8000a080131900846c80360805f7b00c8e88038171218005a080edd700076c80d0080f2f90000fc826608291a1000e4881cc0812f2b0014708084032ad800380393c80034080001d08000892d0751004408386c5000208801c0800eb70029d080200805fe3000af08046080000d1997048014075db400180808f230002ec811222ab38002009f358002208039af01b3e4800808005d1034624802a289be000ba08e673b000014802826613c002c5b5adc019640d9b801bc08003b900516080e09545e0005a0282f401da08029d5001fa881423091ec004208001158da1d0803e08417c01ae19c9c80062080077900260c8004,
  0x81d8bb000204801a2f5688001c08018ad0257d080560834565000044806a1cbe10004e080036d0265148002084f02700017080425e2eb400ee080023b1ad7b080540801655005f5880260800c110d514c80040723cc001a08000c1080058f01cfc100ea0800647002f14803a03b928032c086c889000160810008002a5216420804e153a440002cf5f80004608013f3094584802c08004c10271f4809a0800b1584ad88802c710770003455ac28001a05d6740012080028301fa3081080806f1700c7c080e8085e54f00009081580800133d7bc4080e2035a9c00260801093021d1081d40485f800280536880044080033d2056d080280802353000c60802008000b3dca96080468c2c74001e07a23800140e957001800804f87001eb080f00620f002560800af11560cc800608000f1026f58804205b49401f4080154100823481267621a000480800e8f002990802279dba4001a,
  0x800e4b00a984804c08723650000e480181a0bec00180800f7f0152c4805c26b07c001c082d4bd00027c8014080138b001ce480580d45440066080003b0800125060f0100120803e650111fc80480850d13000174804e0805d5b00159080d208002f900657c80300800f1716cbcc801809e0bfb00000c8030080045500972c8018080002905b71c80360825513000180800e08018d10090bc806086fbf4000a01a79000360801b37036a8c807a14efd0015a080085308316c80e6080c6a100271081200800595078ef080a0b33f7001ee08012c1019274821c08003b90220cc804613a430000c08017b9000cd880060800067042d748080080167510dfbc800a7a45e800380805da3022a7880043232e0003e0803c01000b2c8016144c78003c08006d305ea40802a085878d0002dc8054080a1050001d4803e08547430000c8800a08000bf2da3d4805a1d718002d208004ff08005cf004c950070024e1c003258b7e8004608001eb08003b300f09d0018,
  0x49080000c0803a6700949880123b250c00140800b8d007edc80100801d7d17634c809c0802e79001464801208004a3937c2080840605b8001408c7ca5000050801822d0c000280da6d0000608009fd00191480de2fab58008a0842aeb0001a4802a08015b531d040802008012fd005180809a373a4c00180804337024864802a08009ef005b38800e14fb4c00fa08051350022f882dc08000a705fa00800205e97c006c03a00c014808272f300008483260801c8105871880125391440006080392f007a98801001e1f8009208023510011bc801e083b3150002f8800a08005990029f480545ee6fc008a45487801dc08149c5000d908046080534100e214800c314afc000e080c68500743080100ff870002002e8d0003008018711a3830803a08652df000084808c146974003c0a874c00160299a000661521cc05d8080034710ae9c8126081d2850014188006,
  0x9d190006c57cdb8002e020a840024080970d000234809608007c3589a88804208006df086fc4802c05591c006c0818883000214804608016090140e88188081374d000508803c0800397107000805408002d70083f880e82a055800020801db70e6804811e299ef8001825def8002011ca680148782898037a7a4a94001c080083f3e72f48200080e7170004b4804601d7300014075de80016aec6240006051630003051ae30002a08001fd02d0b4c0a817c004005a1ea248000e080a7d700118480960802e07003cd0801201c6c400a0080227f000ce480500877e400540801d0905e0b480068d074800040f8f10001a08099d70002bc805a080025100624880d208051d3009344805e19a5f8010a56055402b202adf002ca2909e4006c08000c10800649030c350034080222b03978c80305d4adc00480dccd40036,
  0x8006850725f480300845c40030081284d000564806e03ddb0007037b030003e08011c300617c8004080662901617c80ce2a6770001808a5d510000408108cc805002640a34419000008807c081af8f000450814c1524f8027a080300101311c827c08011ab03357c80129d261800204d78080052336aa4002008000830f2714803c080260f0042ac8018080554007e080044f01a480801c080010d7f1c5880120802969001cd48018b663ac004a080037108006ad00476100041748b8002a08f49c006e08009710d1c388058566bf800da08060e9019d84801c080246b0beaf4800e0820ed90000d080ba0801a03000bec80de0801ec506d4c0805a1d9f5c04a40803d910051d4821c38f95400060800449004700803a080be25000174808a71b308002a01d49c0044080038b080051b00ba7d00761dc9d000b00807d3300f1108076080150b194f34800caf3fbc003068f76c003e,
  0xb1ab000120800c9d00368480440800d030111348022028020002408000e5080018505bd8900f08d32b8000c0803979000a20802408075890099d8803e04b2bc004059f694008608029230010f080a01d48100020080052f287d50801e0245cc018420b374001a080191b07b2f8802e0a701c001e01e3c0000817c35000720805701003bd4802e08bc500344081259f000ff883581c74d8001203a5b400060304380006082bad1000384804401aef40064080050b0032ac8048080134f0ec9648008465614000608164a1000200805808000250a06b080140838a0b0000e880340801c130018c0810408001df080030502b2b900040e06d000562cda3c0040057174030608057af00031880f80800d8d28e718803015a898000c8afd900216029df40252442840004c4a35980006021ad400622fb6a8007808280450001e8802e,
  0x8007db01bbe8806608001a506acbc804e080139f060ea080aa0804627002b84804e080926b010990802aa837ac00045450dc002c080091d13640c802aba13780034080017f021f0080c6069e4c01d0080bafd0001b481fc08006f1008cf480080b435c00a005c88c002a0800ce50349c8806c04fce001340800191029818828e080789501a3bc801e96772000460dc554002a0801511008f40803656934c00660802af1008b38802009c9f3d0000088034236e20008c216c080094578ee000200800cb51ea220804055f620000241fc6c000c049eec001e0800b11033f08804c034dd0001a09589c0022047aa800509911f800180812f9700267880c6080335f000bcc80704ab5fc001408000b3080017f01dffd02ee0c704802220bbd18700000481f80800dff002e9482a6264a58000a45f7a400080800d0f01f5ec80ca0800f67010e008018,
  0x864bf70001a4801808011a7084b64801208005d500eee0800c0800337042708808008000291639e880dc01e3f0003208055a9000874800c036b24000a0800bfb306c00800e1660c4003608001c901e548824610000432ea1348414557cd40052080c5d70088e0801e080524301917c80364e4d88000607f29c003608002dd39ff0080301972e0008c0d5ce8015408510a100006080ba08001e701f8fc805a021858005c080041b0a1e008048126c10008a06787c000a080007108003c7026d19000e0add1c00180f25f400180db8fc003a0808411001248805a08030fb06c69c804808000c7d5ed6c82c40a5f3c003e0801d95006610828c66cd68009e05553400dc082ce8d0004a48026110c38004e953b04001808004cd1fd384805208031d50051a8809208bb45f000064806c080a1a5002ee48054087df5300003480b4080076dd221ec800a02bd88000c02c2b00024,
  0x3965400360800ffd01a2e08092331024002812273c0014a529e400040800a7f0abbc4805a0a4c88003c08019ab000d5080e40802fdb000ac880a46dda4001bc05da580310080c3710005b8812208031ed05d10480580c96e400c6380d4800c044d798017610000efbe09cc80dc040b0c0026080011b017998801208016db0017fc8076080366d0091f880600803ebd0025c8804a3bb34c000a587f40002a44e22400084b5d8c00220812b6b000eb880a239c8040062080417b00977080c0080010701f5d0802e0a5b0400448e85cc007810831403601e524c022806a63c006403927c003c166b8400540806ca9000f0c800c02e20c006c080156704ffbc801404729c001848634c00660807dcb00ee9080280818f61000360807807a7f000549bcb6800660801df9012c3c80508a3e3c0154,
  0x208eb0001c080032b009fa8814a08000b30d253480a2080187f052800837e5c7684038a0fde30000e08e46d700001c806c081549300287c804208039dd0291e8809ab669640008029414002a2b9fa000061350dc005a02696000cc080d6a5000538800a037dc4001a22db40000c0800287006518803a1ace14004a0450a0001c578a7800300f7bd8002c0803a1f00295080120e6bcc003c08000e901a2ac8028080075100b0f48206165e9800063d48c400240800709002d14801c080b111000dec80a2072b280014080199912d7c080520896d3f000084807e0da460006008015050d90e0846a6a87dc003c0800337143d34807e089e18005a0811fdd0000dc81bc01ca44002408be865000014801c080006b0bca2480061145a0001203d16400260822d000400802fab0050d08008797860004c080069d0070c8801e,
  0x8b4ebd00001484bc03cb0c007823851400a6084df39000228803c080010d01eae080180800aed00ba308024080061104bf4880061068cc001e08023a7047160800e4f06e400460803091004ea880b604b8fc003c0b773c000a080082706504080440800aab1450a8802ec184a400e604fc700040080c25d00015080540800cc716ecd880140802479006640800c0800257007168801c081880b000270800611037c003208012b303c1008052049f5c0578032c4402624566180026080033b0237ac807e0807c9300aae0802208017cb005b5c80200e520400123fc5a80034080b7d3000a50806208003a92c3c14800c08013c3002a1c802a10d72000640aecd800248ee330008408161fb0013388080042ed8004608089ef001b8480240808bd500f624800e082514b000db8800c0800293007d008018bec330001c0801945047b38803c0b53e0000603318c0002,
  0x83114d00012880d00805ddd0009d8820603bc440156080336b00979080a02e9b90002004efd0000a192cfc00a28f5e48005a0800097058014801e08070f9002fe8808c080010f05b930815c04f32801d40809521000550807cb279b80072080042734491c802c10000c106c194801c08000bf08002c501e8ad00bc157f1c002822e15c0024040c7400ec048c7400128daa08000a080422900365480240f1dac00420260e800960800679040434804e211e3000780800db70243c080060800fbb0973d480c80800287080029503bf8d021611949801140902569000010801013f83000542c1828002c08004bd01111080a6080010708003df00f90d003008040b1009a14800608000c704c2188032080380b008cec800409ff3c00420800287029bc8803208010a527e90c80700800925795c848014080554f00116c804008007610a3e0c80720802485008838809008001fd009a08812208001cd011bc482c4,
  0x8002d70af910805e51d91400120800d8b0406b08008080015d276280803008007cf00b420801e08b43c001602dbb8003c08035dd00dd408032080232f08221c808e0801ebb05c34080ce73226c026806e6ac02fc832b2c011808010af01d34c800e0e0b9000b2034314001e098a3000260310e4002a023b90000c0805975000c8880120800df31a0c0c8076080008308000a70bb429005a74cd84007e38a73800ec3defa0001e08078dd014e4c8048153f1c00106018fc011c930ba4019608017b90e87d080a2386db4002c08023ef001544803c080cca300425c800608001a500e470807c0802735001c68805408004b116dc108024364788002408000b5026e80809e0865ba500005c80f6080253d017eb8806a0800c250034bc81d40800a990091d4808c0defa400101db0d4006e080039700488880040eb440001a0800e7d03d9f480100332ac0002,
  0x63aa8001e26855c007c0800061080006b3272dd00607977840054080013308003970603fd009008101810002f4808c060f44002a1d66c0015c0800be10061e8807803884803be825d5c030608021b507df10800e0803bb700045480286c1a64001e0b644800480800287165468801408000e5067570801ec6f854002208008410035108054080191b101568803801d288011e01d48401802b90140062083247f0006f8800a0800eb1014afc80ba030d50004a082ef4000c301e740018083105d0005cc802a21a66000188a323000720806f7900031c80040cecdc021e0807a690001d88252080a331004c1c80e808003fb004524809e08057c50294e881360815e450000e48006080201b01dfa0801811bd10000c0224e8004e4aea4c001e0414c00068080158f048b30807699c5dc016a0809b63002f90801208015f719751c80a8083cc2300040c8066,
  0x8004817e3ae08272080443b00b504801e08001f70076c0803408006f12d448880aa08aca7d00001c82040cdb5c01b002510c00040676bc003008000c7080016f123295002a038be000540d588800920824ac10000bc810808014bd1169748018080d4f5000494801608000d30628f880260d7fa4001208001c94def188052081bb690006b4802006e85400104826dc006c0800347004884801e06c360000c0800a997499888044080e449000e8080540804d410091b880100800a3155f8a8801808551d5000138806608017e1002e4480f84dcf8c01e6080017f080035b01e801033a08001b101ee1c806048d1f4005a080003508000ad09148900d408005fb036730802e08017a5052fd4802408009ef0194ac80080803dcf0009648010080b8c007e0b52600236080061f05bf54801ca0311c000c080ded700542480261038e800046beb900050080524300a030803c66b3f80016aa05bc002408004fd00b004800e,
  0x2194b800780d0a4802e20800727002bdc816e28c8e8003c025570006c0855aa100023880162b11840012080a7d10059e880b608027c50046fc80580801981001314801e08013bb145a70804e080169305e3bc80300800335cfd59c800c0800e270094d4800c080008b01a55c804e6f6a0800200800871184988801c080011b2cfd30801e0803ad500137480e08f2de400f63a5a48020a080038b423d9c8046080078b020868804408034970062c080940297a8001409c033f00001080220a9905300000c80420807baf005748803608003c701d3648002081a23100050882c2080003d126b648264080891b00108c800c7b437400143cf374002204d448001a1f301c001c2545bc009e080214f08fd40811a08000e90142ac800a0800fbb246c78800c080118d396c60801208095f90008dc800c0a25c4100000c8012a8090000620800455411e3c80180de1dc00d808003fd01facc800c08060df00181c8232,
  0xe391c0008091de4001c08000b309054c80660829e6d00006083a80802363000930806e1dcfbc000c0bb4a4002a0248980006080279b0005d4805e0b8c8000920801d09040f1c806408000b503c414809201d0f001f00800cc7049e30813408570590000f88036066464001602a090009e08000ad08d944800c2419e4001008005033d14cc801408017c900cb84801808001a5080055701067d00a82384d400100806efb000bc4805a0800a8b2bd7608020080023362a02080340841425000108812c4b0de00276cf2c4c011a0bf58002d635046c00183173f4001406aec4006a89e158002c02d1700010080127302cf10801808003cbb0100080742c850800120809f7d00451c80166e863800500383d8000408005fb0715e08050669e800096080015b011e9c819e1763d8000443f0b000420800199013224806e165410000c,
  0x801f850b9088800608002c505706c826a06601804805f2878004e080060d118434801a3e1a28001808040bd001318800c04277000ae040ab40012115e50001c0800ae509f588800e0394ac00040a647c002408021b315792c806893a1a4001832ed9c00dc0a4f9401ce080048b020928801e11de04000801ebd400121ead48005a080009508000c107f1fd005e17fb9801b20434d400660db3f8045007e3b800ba0800d4f00116c8028080010f103c2c80620259a0003c0816087000b4880520c37bc002a08003f102faf0801a080bb1f006b0c807c080394d001e84803818d5dc002808029a7008ae4801404df3c00640c0e4c01641a51cc00940866040200080bd6b001ebc8006080082700246880160800b2d513ce48066080160f005ee080c208000c708001cd0f0e5d004001f7dc0168080052712189c80060813b890006008006,
  0x8009f50018f0801a0802e1900998c801e0800ffd0f97c080226c89040104080467b0037048192080023b33fb3080a289618c02e2080075509701880040237c00054080097700cfd8801e9897540068892184001c1a6e2c00020803fd30026f0801c08001bb018d08804808023290006a8800c080016143ae508042554fc4001208001df019788803e08021f100c6d48012043f88000405aba0000c08000e3111bb8803619e8c40050252064020a7da488050a08007e10c466c821c080012509abdc800a4c4898002a399ccc00488a090c005006af6400542c424400041d07fc005c080294704a1a480780806e7b0023cc801c0812943000da480380800cb9039104807008a8a6300003c80120800209019f80800622b66c002c08053ef00068c80100807e2900555c803c0800e5700144c8042080006d0800175146401003e0af90c009408005090800883002d3d00c808019a3000b2c8202,
  0x80006108005c9044bb100501740d0060c93f448002e01d97c0060306d44000c83226c0008082338f0000dc805256043000740800f9500b31880161610ac00681e4d9c000a0800e9b021348800e080245f06ad44800a066bb8001e01c5cc001a0ca838007c08001f710c440802c080085103741883b291c08c0014227b34001608016d921543080b608d698b00005c806a08056f301e990804809b460000e077294028608003ad12f9a883420800593003dd4801a08003d735548080405b0b0000060800049080017b119d25003e0244a8006008009c7052978805408038350246508042090cc0700002c8006268880001e02e01c0022380a00003c080007f080011b12e6890006080037701752c80060800611092130800809686a30000208088b50230032001dc3000180800fa1009220802a08000b30a22ec80a00800b5700297c80200f26cc001208028c1005668801c,
  0x12d7cc010e08000a306cbf080d2023444004c0759b4053c038044000c04db0c000a15e910002cb6bd780060335f18002253fc7c001a0800dd500118080340b9aa80014061870000a0803b9f02520c8002080da090064d8800401a37000327f6024001033fc6c00a460508c002262bd40002a03ee4401b60800ef900a2008014080d2a700071881720809cfd0009cc82d2080282102f93082ce0800233008c4c804e080cfb3000f78800856e588000c05ef10000a156e040080075b8c00460800f671ec1b08002084044000c080050b34331c8010080930100a23c800208003a100c490801e91369c00dc0800eb1001dc48002080085301422882140bb7d00024dbee0800440800d6908a760805e6dd034008c081f73f00136480240803a870005cc800c08007b50081c48028081bb2d000dd4800e080312d00a1808088,
  0x80218500132c8032860f08003a080810d0005f4802608029e901e2f88054479680001e08027170216f480ea0965e050000108082403d4c002008006bb00a85c800c01a714000c08032b7000f34803666d7b000400238b0000c0802b3300253880420800329d9f404800208016e10c3530806608435c00060801e9500cc38801c0811a130003608038081244f004570804604fe24004e0802dc708605880d2060e1c0020a3159402b6082c8070006a880fe10162c008223cc58005c02c3c00478080ff49000150800c0ee4580020034c480046af33d4001e08005bf0f88b0803808021af003f4080426c3f9400580800c411533fc806c0800fef0c17dc802c082512100010c801808011270025fc802e064a1000387044a0003c0803a270122c8800a080062f01683c800c0800823004dc480140801391042dac80a8034ea4029809a8ead00000c801e080004910e5588026,
  0x80035b61e1348022080295d0212b88014080103d014d808022080085102a294807e08005e78ebe408024080005308000f160601900180808a350022f8803810000250a1ac880240804a1d000f50802a2e49cc00c4664df40036080c9d90087a8800c08015b500579080180436800018080137b065d90809808564250000e0802803f6f0007e083b78500003c8090080004f0d59fc8032080715d001b108054080013d19efe880480801fff0013d8807c0804f91004260809208001010800337073515017e08017bf094b008074063958051aa0113c000608001af0091c8800e089b03f00004c80041f83b4001e49de380056080a6df00055c802208004c10bbb78802a2d495c011c304ad4003c080109d4c792480129842600064033bb8001a08001df00dacc8168039944005a093d0d1000020801608bc2c0098077ef4003c0b341c001c08002a5065bbc802a08000350a3080813e0800043080006b202bb50618080010134ffbc8144,
  0x4034b000240816d330017f8800a0be134002408000d30156e4802008002e70f9c1480344a43e400d802ad14001206c9f000682adc0000169fafbc0006366ac80048083474100037880300829e3f0008e8826a08000830380ac8086a22f1800e4080035b0086b0804e0800b5100dff480061087a80082080025f06dc7480620800edb3904c0800c0801faf001168802262d6fc00b0c26e94003c25954c021c17addc014a206e40000a021fb4003808003771ee68c8034080163928815c802405ec74007e08001a50205508024032d48008608006f701396c80360c4f300010044cd0005408001b701c3c880200801d0914ce1880640800359049200806608003b3281d3c806c4c442401d00cfa0c01da0f9b38006a080172700d65c80c201f2b000223f8eec0062429938008e0801c8d01d1cc84a60800b7b055840802a,
  0x24ec58012c283a70006e026e6c01ce08028d9002c4882947d1fd001e0513af0006c03162800700441a800d208013ed046224805ca330ac00040f248400180801b2505eb8480740f010c0004080001714493c806c253014003008024f500156c807e080a6cd00018080b40800503007ea8800608059ff00a9ec802601c64000340800e2f043a5880689765b800100808d7100322880d208090c5000654805a080023908003f101a311002ca88ed80028080be07003708801a0800ed504252c8004080022d00858c81323eb27800320800d85013394801608002f902ecc8801208002c501ae8c8002080138b000ef0806a08000470d9d04807293a7e8008031c83800300806f3d00f238828c0801a7b07c560804e0487bc05a2084395b00050080220b4dec001e9505800038080118103ee9080dc0a2af80054715590003808026b3004240800c08009a9301f58809c,
  0x8005998dfe008078080127d00aaf080ea06c13c019e1c1000011a083010900006484800261a4000a080014b02d97880780815d2b000288802a0803edb00f23480120803631000c9080081b1fc0005e1da87c001210092000420806dcf001164800608009ef021c908050145d5000780809cf1001ac0807ea849f400d608002f50178088012219054001a080013d02d7c0801e0800b7b1a215c80101f107c003008a26770000cc80f00818c650006e4801428406c019013e6cc06061559d0001208036ad003474801a05eb08007c025e00004408000f1030e08805401beb00028080164f12708080742321480040080146b006b28804e08105e9000c0c802a0846d8001408002650086008078081d7470006d0802217769c00201e45c4001283ed6800360856f1b000034808836eba40002a26d18002806394800322a69940046,
  0xb72268001e08008f501beac8014080878f0057ac800a87783000660814ca70011dc820c080094f029c7481e4080006d3a41b480320805eb7005f20801e02280400060803f41001b28805a06d46c0016080710501858880300a3578000e12958c001e08000e908003f50293c1003a6360b40026082bd8900098080780800071047c9080220814cf500072c801e080085300651080f0533550008a08000b3080017504af4d006c080bbcf00042c800ed32668001c0800e7d29ef50807808006d3087f0086660800a310029dc819208002dd1439d0800c080008301b7688020857eb8003a3904ec001e080026949d418801408157c70001a0804e0800bcb006eb4801808009a90018ac808a315400002805ee3000121cdff40008c4099c0010080127106393c80140800095080022d1dd8450036081f2bf0000988048c2f1c800400805855007f68803048169800080806b7500c878808ec54f3c00d40749240042,
  0x1ae0800120812dcf0000fc802013f0f4001804b304001008efc4700006c80aa0803db5007960843c08006b9005d7880d8025de8008607fdd400060800d85076d2080360800e3b0013cc801e0800185024a488034080060d1d0f1080140264580040039978010203b12400a208003a90afda0815e53ddf400282aa94400383b9264000a184110000806dd0000220800e1d006594803e36284001aa081999100141480528501e8003c0ae2d0030206904c004e0322d0003a5407440048525c9c00260828b7f0000e0802a4cabe4002a046498000a01fe6c003208052bb0157408034082b5ef0005e8808c080102100bec0807c080017f08001af013ed900560803f0b01a224808811bd7c0018b150ac000608599c90000f080020c0a8400301a58c40036080063d00778081d40801dd700da68811403fdd00004,
  0x9984f900000c802408000710dcd94804404ba4c0030032884003a08000c528b0608020080095500d2a0805e39c75c00e408373c00120806629017958808c0806109004a608030080345504f7008036046574002a4ae1c0002425f32802a60800a991637cc802a049a980028028c080098080092f004408806633a5c400a610000292916c080e4080009708001bb052429000687a14c01020800bb702f538805008004fd15a598804c074af0001a325e14000a83fda800180801a17009078802c081bfe50017e080c6080468d01bdb48046246378012c0827037000a5084e2081ee95000104804608005ab5717a080320815a99000d0c800a080006108000716b7949000201c18c0012080004904d080800a4c7b7400a25c10a8000808557890000c880220a1e7400180b1c0c0006080268f039078803208080c90042dc80ba080d1810006408064080009d0e9a4880b608007d3010e1c8052,
  0x17e6380060043f08000e368174001c0f79ec00024bba8000540801c550024888060a28a380036080366d0027ac801e0801d71000c108010080004308000e50c90f10030cd9110002a0801ce102b254804e08006493639008012080184d10c6ec803008000e3010d9480240806d5d00219c8132bbca1000b60e537c03d20238c0035a08000b50c27448006957800000a082433700006c80060807a230001e0804a08065e3000404803608021d703dbe0801047ea40008a080549100e55c8006082a683000060800608001a50c55d4803c0cd0a4007e080035f79e1e0808a02d2dc00140800ac100298c808402748400220592c80018080052f020c588084080b53f0001e0803208001c900f6a480481d2e94002808041bf00621c823c48863c006404166402b2c4fd28024e09cb540018086f65b00003480342a5bd400ae0803401001c6880380805b4b003688803a,
  0x1d3024002e080924700cb588018080223100e3e8808c35a4a000280800655008490801a09edac00b8080001d0c58d480200841ff900011c803a0843d803b6081fe4900023c832804d9f400aa0800cb300ae388012069b5c0022080019900b640805a08008dd0800c480020800101059ff88046080247900a0bc8092080026bc4989881f208000e301317480047ad6fc001e08000df01b330802008689b70001108028642660003c08004cf3724c8805a04821c008004c89400ca0800eed00fde0800608023270a36748008552c34004826e06c005e065d18016e3c632400bc20822c0270216734006a0800a13003e10803808000a7049d80806a0800dff0caddc80840800e9b02fa9c802401f74c00680800853001bdc802a4fc168000408045d90402f0804a08175f3000e3c806a0adc88000e080023904c09483f408009355b821c802c0800d2b026fcc802a08008dd1fddf88040,
  0x8728c8005002730800a00800d8b0697f884f8080211300979880f208000b5080016f04c31d000a0579c0002c0800c310051f88016232134004a080020b024148805a08089ef0021648040089614900005480368974f8001aa1db44003c03c3ec0082bf73a80002083576d00042480182164f4006c30ba44017a08000b5080014b16dc09007008009c7006d68800c08005f3004e60803c4924c800621e9104000c080a723000194804608001d308003d100af81007eb70624000213eb8001680c6f10056a080472f007ebc814208001a3080023b014a790014381cb000160254c400200800af3006d0c801c08005d103894c80d81504a40024080685700f08480060800419008e08800c12e370001e08026690025a4806e08018d7196ad88010108a080024080006706fcf08108080029301ce6080c27216dc004c0f4fa400480cf4a4006e11cdf8001e080663b00035c800c,
  0x24b298006e21ba34002208532790000d8802a0801ead003e1c8048080052f0535ec802a08156590007b0801a035f0c0022542c88014a08277cf00048c816e7828c8000205b7540066080ed80024080205f001630801c08410fb0000d8800608004d5ceca5480140802e57008d5c80ae08032ed00380880fa0802beb00fef4810e0802a4f0006788518222208005808005ad0027d8800808003b300f8f88024673a60001e08005fb00d1e4803608038330161f8801008428ed0000a8808a0807f4300eab4801a0802615088ab080ac080004907ba98808a53499c00923812000018a7d3d00070445110003008000ad37911080420cfe4c0078080004f08000b50412a5009e080015b0800209049721001e081bc3b0003f4807e0803551001cb8805e080138b00d704805ca20574001c080abf50098ac8026a61e9000702666d0008008002c501289081260867ec0112080089f002fa081d008006530556c0801c,
  0x3182c0004081345100042c8014d69d74002a08009adb3d568802e4b80ac0014080074b002d8c802808018132436b4802a08042910005d080a808006ad003fc080200800061036080800a112d7c009e080281f057e90803a0810b79000f54800ea16ce0001001db80004208090df00525c801a04d698001208006530984648360080759700029c80460800be9001c0880060998d8d000024800268a5d80052080a0b500c894806c0800b3f2f2ca48026050680003408003d10e1e888012084ee0f0003b480660807525001068802a7f062c002a080269f001f80806008145430003c0805488c878007816ef480018080156700727880180808c8100a7888048052f980018082fc950001388020051478000a080d321002ae480a4080009508e6c480460800a61006f608024ae7518001e080abd700981c8032081b0a10006b8837c080007f0800161117001009e37a26c000a082dc8b0000f0803e52946c0016,
  0x8010c9004d5080640802753005a188038080a0210001b880300800a9704830881600802db5001248802a080085d0fe52c806e021ad802a003ff68000a08070750019ec84a6080125f36dbf88054632ec000040e5e18002412c6f000ba0869d0d000174803c1cdd6c0006080a22f0045d8803c232080000802131000060814c23002d04804627e44800240800757002c10804e08c2903000084800605c4d8002408002770ad520800c08004ff01b888807e1b1f44000c204144008a836fa0007408001af05b91880362c91ac005208005774f0218801e08001f70650048002761ca8000aa4e824001401db1c001602cac0001a0828ec700042480040801ca300510c8012080366d001620812c0300180038316868006a08008bf05c61c80ea081dad10003f081fa02d27400548c54d400700800d690026ac801e08007e103bf8880bc0802b55005a408582,
  0x4d5c10003c08018fd06c598803002bbe80046022a94001816cb9c00080800859005974800408006cd110c6480140805e27008ccc8036081548d0010f080fa08361b700027c80420801aff029148801a01f75c0084081db210001fc803a0801b59002e6880a40d60c000220801b9d00fc24843a080dfa30004888172080026b00792c811c0800b8d001484800a0801b47056a4880900802b7b006df88036080012508001b700fa75000608339850000c0802c085819f0000f88024112d60016c03493801aa093c35700000c8014021704000608035bd004f4080540800da3026558802e2f24c40026080023308005cf007b1100060808281000b3c807c08012970a6bfc809868c26403e23c6bb801040a4b98f000010805ec29574002450f4e4000602eaa0008003ad600016080027701eb4c809c080263f0256d4806e29a860001e12c1040070137f1c00260807c8002a08021f102d1b4802a,
  0x80d34b007890800608004a90238d4802a0801feb0106508042066354000c0805cc900099c80084aa454002a075cb000220858b4000e081316300067080a0080025f7ca610833e0d43fc01ec0fb464030094d6a400fc60773c003022b7dc002808115c001808021c101aae4806608002570561d88078061338000809bccf700000880520801faf000cb480260803f670006588012080052f3c224c80b20892800006086c43d00002480180800be94a2e9c800c08057d1000ec4802a080023905cd1880060378cc000e084795700029080160718d4004408093e5000ee4803a1901b8003c01bf30001808001c90470a08036023a240110026d2c01480ce79c004808010c9001914801e08032e9010338803e03446c0096087c1001d208043bd015b34828aa68a4801cc08000c103f6008018080055d04dbb0805ac35a0c00c612fed00050,
  0x2ebc4800060800293011754804e52c5f0005c08013eb33a2f880640804bf10009f080269e81ec0066080232f08c458825888202802e2211964008208000fb03d500800c635688004e08007bb0f2ebc802a0804d33000e2880240820ec90000f08008080055d038f60813208006a303c8e4802e080010114a9608066080102500768c818672ed78009c0491d0003617a3b4003c080dcd30003b48066080259301f32080180851ecf000390802a0800ad900efc4804408085a30001b48010280b8400140803e7700122c801e08013670f8170800610016c001208005d50043a080480809ea10007d080520802089106d7c802a01b3d80054083eb002480312200258044990026ac517b4039c081f9db0000f4800a0802209018f30801a3c8c1400280874b870000b4803003240c0006080003506aaa0800e0802ba307154c80060b498e5000008803a080d9a9000354801e0801bc5000c18800c,
  0x81d55d000e4480940801f0d0025bc8014021d7c000c0f25fc002402912c001e0c6f40000c7540b80036979964000408000c105ad4480aa333ca0001e080023b0f6de48006109bf8001e01b68c003c080e969000a34804601ba680074051310001806ebc0001c08030010078d88012080035b14e68c80782000005a5e0f4800208006f7017810801001a9d000d40b7098024408002ef03732086d40473f8003c5000002c0d5cec02e2ca2c4000664da48003e045dfc003409e7fc001e08180a9000888801e6c02f40038083aa400360802ea501f3a0801208020e70039ec80280803ed700456c800c755c1c002c0807e9b0005bc80600800c8900537480420800eef007be88046080058f03438c800296b5780012080ada500116c80162a51180024086d50500003080c20a0624001208007c301ad3880220445740036,
  0x13eccc044a080005311efe0813e0804e190011f48240080008908000971194e5001ac9fb3000520802bbd000c0c802007954c006c08006535fcfb480300800f5916e2fc8028123edc00140800af1006f7c800c11412400420ac7c0004c080051b00e958800608009d9001e3c8008adf33c004217c678000a044544009008005d1004ecc80a208032c9008d90803c1000007a5025880260508240214079a0403ba96d590001a8a0e6c00b8083feff0000cc80740800371009b8c808a080051501d3b0827c0815f790011c8808208005bf0559d4808608004c72a22a88018039d18006402c7300002571ef40006a11d00000a08008c300b7fc8018080017f08004a90095dd001a47c188001c08050d50329d0802c0801fe1149408800a08000e5080015104263d00d208005ab01d940803201f6c4001c08002091a14a4801863609c065a0800281300fc081ec0667c80150aae1b8000e,
  0xf5f34001a097627f000028800408128a1000db0806c03ee3800605ceb7800480712c80002080922100cd8480282ad7340038084516f000034807c0809d2d00041480260801c1302828080ca14598c0008081640f00035c8058080758b002a3c80248869ec0042abb3a0004a039ed4004e0d2bf0005208023ef016974802c98ad94004046f59c0074131c9c0136019f2004a0b8cf60022e08025bd01e9c480468de89800a80761b800680802f7d0033e880460800b6f127f7480b00801a2104581480104fd1e4008c01ff34004608009eb9a48388006bfe71c004803f63c001e0b92b000080800805086d80801c080157f080328803e08016150524a48028080001708000c73ea51d001e08002dd01c5c0801e082793d00021c80140807ca30129948012082803d0006c880604e9118007202e81400720807255000430802808014d5008b208096,
  0x4a08680018082965f000e58807e0801f4902c2ec801e0835d890002a0800cd21f6800440815af30005808048080395b000730807c0e098800060804f91000474800e08031b10085908004080022d5026c88024080199900f18080aa18c9ec0012080037100c958800cab02f0001e08060790055e481262ee328019c028d700206091874002e08051c1018ca8803608030e5001ddc809c08036af01758c80da0813bbf000b50812c58209801920808fb9000a04809c080550d0030ac801809845c00580806faf0162b4800c0800409aafd548006088428003209cc115000014811208017d5023df08008c080e000b2028f14003c08007f7097a7c802a080157d000e70802008002e3047e9080960801ff30f4f3c80040801c55000d2c80c0080008b04ccd48066080065b65c31080303bbd70002c08002092896888072080016729b51486401a7edc000c08004cf0146f4808c080161b0012ac80340800f952b82948048,
  0x257f38006c3247d00004b4364800020801b4100f2548040ad667c00b40801b550e3e5c803608064f7006c30802408009f500b2c8803204ff6402980800761569a0c80320801c810015d0802a9c010c000a08009590883688068236c1800400459a800020800d4f0015ec80046c1aac009608054df000a20802008c49f90000a0806608026ad09028c806a080704f0095408056080085f008954814e0801f4b091d288072298d4c0008dc3afc002a08079d90011f08070080955f0003f082180800ed51a64e080be08002514e30cc80b6080368f01b7a880a206314c00180de2fc000408007c30169d48066463d10003c0800139080022301702900061c26cc0044301b440036082c3cf000c8881c25e1e0c05460453980010080e683000ee8801e08001b7008f6480725062c800324e19f4000a02dd5000200888d000220800685cfd3a4807e080b069000f308054,
  0x84ae8d0001bc801e44aa6800f2080035b006964803c080135700cb0c80cc7b5e24005a08084af011f90801c08001a31f3938806008003fd2fb788807a0800281006f04802208002c50c04208026080732b0007cc82b00801ecb03348c82700a4e03900000c8038081a1a90009ec8048080b69b001a248028080038b08004e100705d00060813fff000648805603707c0004b4ef94008678bdf8004804c25800b29c393c033c08915d300003c805a0800125573bb88018d1b6f80008161f3800a8080215b0369e8805a080051700382c8018080281f003e9c807e080040703f458802a01e56c000c1a902c000608115430037f080f408001a506be08800e2f48bc000c080161911cd448004081bddf00024c802c081b77b0000a4804601a868008ccdb7f0051a245844002608f274f00001081cc079728000207b71c000408017c9086bd480684d7694002e08072fd000cc08018080f79f005f108044,
  0x1791fc006e0800b7b024fe0801e03320c00280802aeb04b4ec8054030c0c00e6a19560012a1b8a6c00b60805a11000ee0847201afac0186086247f0000308044080017b08001cf00a2f9007221a0f4004e19e74800b2080c70d00030c803003d674002a0801aa7004dd0802008036f7008e9080120803dab023014809608039a7005f00800c0800e09011d088064139aa00024461ad80056082ccb1000254806a08006a3002f588090080075500a9c880240800bc3013a10802608018350076e480541fed7c020408552d300028c8144112714018408006a106525c802c31cce400244a018c000403603c002608025cf008270801c6ad08802660800d3f00f8b4819e0801b730073d080ac34f698000c08002ef08a2408042081681d001074802468442c001403975400220800db738cbc8809801d768002a096e90700001c803a080227f00573080360804db30010bc8018,
  0x80008b9dee14809014542c02ca067010025208015291ab93c806a080014b05d64880200803c43000fc8800c080151f008da0804601d064000c080122b0b9fc480aa078b98001008026ad0029b88002080760300083c80b21e9420001e0801885004f74802c080c92f00098c80dc01a394002407d0dc002a095d18003e0802c69014344805817010c00300813e4001e080035f080039700e5b1001806ff00002608216f700149c811e67ab98029a08000fb080023911aaed02e20800a81010980806c048af80032080425503b4ac80362123a800280856f8022e306264007a34c258000601df74000a0c1368002003485800240cec500024c2b3880010087bb800140803259000500807601e81c01140800b9b072b34800608001337bc1e08026080020b13cf2480240b485400240800da302e1e4800a0832323000690800ec42e0c004c,
  0x80e9150001b480480f244c02560801a51144ae0801208001b709036c8050030a3402d008012b500959c824c08047dd0013848042744fe0001008000e908004cf02148100080814347000170802e0825631000e04801a0800013080001d12e261006416dc580018080f21b001b78805408004a3b95d40801ea35b34000cbc5b24002c329c3c002e08075bb0007f8800812330800b8080005316d7d8803c0a98c0005009a9a00178c8b6b0000c0800cfb01dad8805a0397ec031e08005112c191883ae1af8ec00b43eda14000e0aa4ea3000008807202c03c000a04ce3000020774d4007808030fb02821c80ae0b49800042080c93d0041148018080de61001a14800608007570526c0803408028030005b8800623c43c0002050708000a0bbfbc0026064f48002e021e7c0044068f3c00c608013ff01bb48807c0800ce3001f8080540802c77003fa8807a,
  0x258dc012a080003506f378801add93bc0054029a34001e0cddb000820fcd5c0086080082908b040807e0d27fc002e080fa25000318800608013f30ae894800e080238f003a4080822ddfec00445a7b2c006a080236b0e0820801808004690cd65080380897231000040800c0803d91001298803c0268900124409848001e1280c40030556a7c002c0b3444003008099f1000c4c81aa073ac0070e083d5550004848018083b5cd00019480ac1e8b740068060fd4006c080012502938c800c0800175010714800436ef1c003c0800a6f00c98480960800c77001e30800693bd2400240804ce70043448012080050b71f7a880360800b2359709c808a08002a1278aa8802a080a5d900510c801203c3c000a2027b4c004e08004451bcba080261a88d400880807019001d7c80540d7784000608002cf007dd08018692ca000d492cae801ce,
  0x1ca6c00240800d4f01e7e4804e315260002e08892c005003c7f40102081f22900022080f008002f500e54080822d96fc0542080461300053880160801a2d0dcf8c8050262d5c00b80ba0e4001a0800c07013718801c022230002a08554db00003c805a0d1e980018023ad800140800ed11bbb308018080ae050007008070021a20003c08b6c80014080017f10c48080ae0800943002b2480540804a6b00073c80041ddf3c008a0803dcf0005a080300801b4700300080900800a31017760803c01f45800260a021c0046080002f054e70808c24fc98007c08002812d198080720802e190026648056080187103c3b0801c080033b0efd4880ce0802e85008204800c10c82c001e0803c170011088004082f2b10000c080da080042d1394cc812a080032903e23880729d923c006caace8c0044060e1400e809e04c0188a37d9402448799240128,
  0x4008c004a3c8378000a0803455003024801a53d2f00030046bb0000c7f3f1800221908240020141874013e0801bd100f4188006030a2400120fbcc8002a2d33bc0028080033d00cec48014a796fc0012294418002a3bb4d4000a08e36f9000030808c0809c5f004d988010534af800140825451000730810608001d321a794826a08024d9023550856626e1a400580804d2f0003fc80da080090500250080400800337008580802608039eb003dcc8036084e82300008880062f1aac002a1f7ac800060ca214001009d072b00000c805a9e7d080038327f580022ab987c000e0c0c68000a080152b03a734803c0746dc000608001d3b998e08024073b1800147fcf1000b40801d75067d68800408001af53fc40801802c0d000500809215005330804c070278001a080021d0083cc8048080061f0ca5c48048,
  0x2b30e0008608005110311a4800a09a08001763ad9d4001608001f7095e98802008021a10006f880160811f89001aac80440822da7000a2480d8072e74022c1991ac004e0800a9300207081820806c3100f89c82ac18983c0016053e6800c8081938001e080847700164c8058dc793400500867fd30000a48084080154100113c803a3f23d000060803cd1055aac802c080246b06b9e4803a08051a301beb8805c081f693000b20801c44d6a800960800cf737d0ac80ea08002e701e948808c08228d90000d08072080091d18d90c800c080143b23adfc80040805a7f02570480184b7adc004808003ad005eec846808014e300d17c81da0800a85002718803030e148010408ab6000185d5650000a8bb2c400f008005e7010c8c80240802ec303f2dc80441713f4007209ea36900000880603cf6980004080016700dc8080269e9a4400120800fe9007e70804207b93400a0,
  0x50808000822f32800120806cc7005f8c802abd00500010049470005408b6683000048801a08010b10052fc80f6083d0fd00005882802fb968013a01fbdc0022042690004e1e5c1c01f47c559c00360808d010016c08018080242901f190800a0819d9b0018e4800e0268a000dc0372d800122174c40012032d600056b7bd740058081285d0004d480da081286b000730805808002650860a08036080010701329c800c08368c500066c802608009eb0087708066197b9401fed9be3800a805004803960803a1f014a64803a0803a15003eb8802a0edef4002a0801dd70009f08006085be9d00006c8068d2c964003a04cfe0002a12de840048ac0c8c007e08058bd001a40802a0804643002ba4801ec5adb0007a08012b90df154802808005cb0296ac804a053e78000408009a300765080f80800557034c60807c08095f9009f488024,
  0x8017d5181818806c0bb8f0017408005ab00856880960800ce51628f4801a3488780072046ad40042080d459006da0803c08002690800335007659005abaa5bc00060ae0680012080043f0119b480c6080003b04adf8801e0816cbb00058c800a080001d3ef5f880205d6b9800120803bf5019e74806c087f34f00002c802a87228800220829bff00009c802c052c6c00a608001a308001c1019e9100680800d0f00fa6080de0808fd500682480960800ae502c3f88340080032b02ca4880d808009e308f7a880660808cc5010824813893adf4006e02ec1002080813069001b60802a080009d038ed4800e08058c1002b10801008e2f000ae08003d73c45e4803c080701f0050ac804208a4491000018803208e98400180800cb3001d0c802a06d790002808000470675c080500800acf00ad208012080061fa7355480046c23f4006201f6d000f455dd4800e024bcf801ba08008db009984818808031a905d35c8016,
  0x80079d79068c8026b3baf00048087620009408004a93425888062199f64009a0f36c000120800f4d2bc17c801208021590083e8801a08001070cec9c809c09f614001808a98370000bc80120432b8005a080127903d3cc848608023b10012e8827a08054a901ec9c8018080085f089ebc8036394a880002158a0400400560dc00920810ad70002c080421a593c0082101f5800862b0fe4007839efd40042080023304e688800a1463c4003008010f3140f3480c2080035f368b40800a01e4d400240804fa9008ed4801e080599900c768800c080a63d009330800811d200002808160c9000390803c0800119070818803603ed84001e083927700015080440803d6f00f2a8808408007db01c100800a021a74004217b1e800247f6320002c0d25d80022080398300041480e40805da300030c834809e8a4014a5faac80120070fc80018,
  0x6be30000614728c007e657808000a080026905c25c80ae0800241009e8880920809fe50065bc803606d0b80040080033514c3e880bc08017f3001a90802a0e1fa4032804bf3c002c16387c001e024d780010641568001409a8d0004802d940003a08084af0004ec80a802e5e4007e080f2bf000a80801808156910033f0809c08003470130688186093ae4b0000248056080078d28a1e080d00801f39040140808c08029ed003f6880660816735000c9480964279d000588efb00000c24e98800620808a230026a480f4080089b1e701480060803413000cf08078080006506084080020800853002a4480160802737000bd080020818695000cc480361de5a0016e0800a61031fb4829e02326800c8080345508c2b88028080d5c1004578822e080022d0302c4808c1127840030082ae05000adc80d00801733007f8c81920802753000690800c0812347003018800801c8680016,
  0x800257010e60800e08211f7000214802e0801b83008c88802a08012df0038f4800ed6df68000a087f537000054801408013df000ea4806008001cf020314800a0802795002aa8801222db74000c0c680400b40800b1b002274800e7fd37800a008005a7135438804e0801b59017514802008711c700003481c60800e71048b4080ea0800ce300234c82c404815c00de08000efc986b8827c080314500ba3080540830a99000858803e3779fc003c080fb17000e8c80060800a8b0c5878801c080368b000450803808011ef03abe080280801ba703e070805601d45c003008001751b8ee48066244528003a370fd400060b44f8001e2841fc000e080a5610005208010054fc0001205208c000c489ffc00240805873007cec807a56913800c40801a6b002ac081500802eb1001f2080380800b8dacee50806608008e1149e248094c501fc002c6eed9c005a0803d7503d0708006080534102a88c802a,
  0x80003d08000bf089ef5005e04cd280006cbc7e4006c04da84001e0b527800380804d1b02b70880a801c978001cbeb81000620807f1300acc4805a084eb9f0001288006032854001808019b10271ac802414ee1c0058078d8c000860985c0046080018516e018804e08002d70de00c801a0d6c78005408002b30c2ad0809c15db080198674038027608019810014e4844a08000610389c880184ab1d8001808001b107db7880a043f5480006b71dac00500801607004c34801c68268c000c08053990025d48072176c58002a84b30400861b8c48000a08022e1009f6c8018080453103d29c801808001af08001b704eec5009e8cf0c8000a08045bb00d32c803c082fd2f00021c8260089790d00002c82da2db2f8000c080146f0010e0800c082ffbf0009a88012080509301e0b480d408001750280ac817a0800133080033b00d3b9022e0881c0100001c803c08004ff04ed64800a,
  0x906745000018801a54cd4c0018080457f000be480300800f310038bc807e08001eb0254c88130028bd8000208013870e5c3487f80800dd54ebd64800a08001df0117c0803805bf9000400235b0009210456400180801ca3006cec801208018c7020668803078e768000401ddf0008008162ef00025080840d47b8001085f0980012089fac000c06cffc004868495400120800fa7001c98801408009a3068fb0801205cbcc002808029210016a480020800a810015b8800a0dea4400aa0800b230157708082080c1ff00029480080821c6d00078480160800053080043f03ae31002a27246c0042080e5210003a8820a18fc540372080011b1ebc4081680e4e70001e0804ce103423c80560b73980070280000536a308806e1e24a4001808000c5080026901498d005e080033d0112e08014bd5e280060b9bad800060800125029eb480460c80a00026dde8c40048,
  0x817513001c94809408001f31a8e84803612b370000e080371b001f0c800c056c84003c08041b700067c806c0807e2900055c83f60801a7b020420802e0800be1005c7c800e080040f007c48804e0c7754000c082d01100016480ac080ceb700018c8030080026902387480240e589c002a08000a70221a0803008009430e97c0801eba0864001e0800bb90b6298804a2b4b04003408067cd003fb480ec08001af00e524803a080016f0db000805036f86000285bb87000247613e8009208055b700114482ceb721d803ae221a3c001408003471104a48016361d5800601ce9a800320c467c00646e189400360804c33004e00819208006d900269480140d560400360800a3d010378805e08033f1000f0c803208001670da99880060835b4b00037c802208000670273788006082d6a30000e480060807f190008408078153d5000320800329307ccc8046080b8cd000a208008030a300034,
  0x800869052be48008082cb010001f4805a08a3e97000028821a89e2e402a04c50540002080215b04865080100800071032f1080060800151080035f00f355000e02e8f800220c6e3400200a4744006008001c907f51c8082080094d0a2a8080080808551010d90801e77664400180374d4005808004a9843b0482c001c67c005a080cad90030a08012082b6df0004b4809c2a3614000a144e10001a081027100025c80400d424400aa080015ba5f448810808010c908e4c880c008002a1145448840e0630440016a62030000605cdb4004806d80c0060475cec000e0429e800422ead04004008d2640030080092f61bcb480625846f0003c13ea880088080759d0007c8801e053bbc000e01c5b0004c28e108009608a57c00fe49669000d80a38a0000a159c54004e080017501a2b0810e080095f027cb481b8,
  0x80115f000f4882880800d2100130881920803209092d6c8008080abdd00223480108a64bc000c08468400a8083dafb00023480c21ff7080142511dac00500800eed066af48006080067982e628803408001c938e3808062080002f079d9c800408301c001a08002f501a180800c0800b4717cf0880fa6f34bc00240800167026a3c813808003a9009a7480aa080063d270e9880a00801ac9026ef8803e6373ac007808103ed0013ac8010080022d00b15480ea08002096d042880ce08033b900241481120804723007ba882ee913e24002630bf60004e2999e4000a0804c7f03ba30800c08001cd4e7de880c88590a8000c0802d07047ff08010080019903087080a4080006d0c41c8800c06de1000400802b3f000990805408005e7073008826a02efa401383308ac00141628fc00780800b93015574802e080025f080044901f6b100500224b000640800c6d01f63880920801e2506f71c8018021bfc0004,
  0x822ab70000a880540800c25431a0080c6080555b011c4c8020089d8d1000044804c02106c00022930d8003c08001cd00cb20800a08010f30c3bf4804409c854000434cecc00202b6a3c00305c75e4032a0247b8003c069770000a02a0b4002416b63c00aa0800c310042a083c008001af1b4060816e0801c19010024801e09c4a800b2080006508000df777ccd00bc0800cb9003cdc800c03364c0006080af4f0002c880f42965e000082eff90000a080075713572c800c540e04000608a8a69000018800609e40c0072065328001e056ed4007e200a900012178674004e95d210004e03693c009808006f110bb0c808e083186b000228803006e3e80026080115900587c800a08005cb0220c880240800e95001440800e080f5030007cc806a0801c2d113490801e080146f1784c48056080006d0fe7b8800411e7a000384d10700004,
  0x3eef0800260801517007afc80583e862c002c8f5eac030a08001b10ca920803208033790045ac869608003a101cc70802803c9000032864014001e09b26000460e15c40006022518001408017e1002020802807fbf000180803607009a20801a08696fb00004c802203ac98003208023b1004cdc80420800dc90b29c08054080103d012e18800a08006cd04fa34800689ffb8001a02202400040807a6900428480240a89e4001e026598001808004d5133638809e383d5c003008096a9008aac819208012410010888048873b68006c0400a0002e05fbec0006080b0ed000c488050080043f0e6be8813008437630000488048080121d05fb68863e49670c001623fdc000b4080038b0150188020ccdfd8000c1000025393e8080042f3328000e83f8040034080680300039c806001b9cc001208001d37303b080b04e37300004,
  0x44534002808000bf080038f01ffa500900312e4002c02e6340034080008902673c800e0665900012080394105028480240801247412f6480221aa420000c080093523e368802c0801273198ef0801808013071454808048277510003a0fb66400080800c072e6ae480220800dc700196880b008050e30004d8800c0804d8d026c30801e1a1c94003a0800011789600802c08015490d9d3880b44d4440002e08002a100f99c80a4b32f1c0162152c0803fc300fa00124055ed80062041bdc01b0080033500cf1c811a08d340000c2475880060362d88000a2d5f64000c189564004808017bf000dec80540801ead000a74800c01f4dc0036024a80003201acb400220800821bc5428803ca01ca00024c43b48001e08007273aaed4805405e5cc004208005270047d0801a01d59c00701d5f14002408076b500555c8006,
  0x80016f03325880660803dab002c04801ead14e0001a0800dcd247cb48022177a08008608018a700130c80401e65c4006e084b45500004080421218c4016c07ac1c00086ad5c4002a01b200001008021e9014ee0804808000c10c9db080500800853002990813e1fc0cc066a08002230076208014080045d006478800414079000300801cf90aeb1080b60200d4002e080008908002b30605b900144056a0004601c9440008081f3e50000d4802a11f210002a080061faf08c4806a9a8ca8007a08041f90089e4800408052c300078c80120800d3d05ce388002934534001c080006508003a9038d0d003e34c390004c08002abbc4a088036080592101da0c8108082663f00024c800c0809ff5001374804418ab7c003401a7fc008c080076d2777fc8076080316d001530810e0b4bdc064ea3c7e80050080e7d7006d5881780802b3302f0b8809001d77800020846d3b0001c48024,
  0x75bb000fa080066500381c8122080076d0035d880182939f8002a08015f70088f480166d49e8000c080002b227190806204777400460800c41028a4081b60297fc0050026f84003608013ff00468880060801675001694802843ab5c00bc080e791000d54817e0800a9906b7d8826a182d84005a08000e9104850815006bd3000f00b673000b071a7f0000c0804813000a8880780835621000418801206809c0166021d98004208005cb003e04803608016db00229880140ae7000018158b900058080005308000671ecc61005c08014cb0018c880e261148400f208017b30175c08084059e280030080010d010c488090220d18003c022cc000540857155000068833a3cc90c00300d2ffc0222080e61500210080f208016970294dc8012080116f08dc8880409f28c80050080a0ab000188802e08002bd02ab64800e08011630166a080b40262580028,
  0x801c270066cc808a3db7b0001877e8c0011408066c5004308802c081bfb50002c0803a02d774003c08000710800283116e8d00420805243002370801e3af16400720e66100014081056b000d28804c7b9e10002a08059f5000c6c80c809b111d000014800a08000e926e1e881080a8b2800f03d9b78006e08012d1028a7480420801f91000758810c1faeb00162082692f00017482580800773b5446c832a06c1680044080771d0017c08004080078b0d7b38807e01e744003608001252747d0803608004bd1debfc800208008592e6120803667045c000608011fb015838800c0803c970007708010080010d02a270807808000c502244080385abc90001208005a7002cbc80b40801f850017e4801e08043a900081880d8a876d800d60c32f403660800503008be08110a31540000a081dcc3000d748030086dab3000024803e088850014e08009550dc8b4800e37cd9800580838cd7000348802c,
  0x802291002ac480280801eef0016748014080316d08f37480b417293c00340813e8b00015c815e0801bf7000d88834c080a3970004208126080d531000144807821b3040020080055d01a9248004164934005008a5a6300001c80420801db7000e788010080043f177ca8805c4789a0006c8166b800a2079db40016080008b036af88014249170002408004493a464880180803b23017e28801e034c84003acd38d8006e08006b903b51c80f60800b7b006f80815a0806c5b008ae480d8080024b00684c801e100002f3110a0801401be18005202361c002639b9a800488e6c480028026838006e93692c04b6164f2002d0080057705a1008006082861500030480100800f5308f3f4800201f6f00016080243d0017dc8014080036d02488c8004097d24700002480240800b471a0f1c8054080064d004e6c805008088eb0001c4800a46a3100086080015b018154809615a498000a,
  0x98b0ad000018806c080001332a7808036715a04002c84c854000c080007102be94803a0803491003870800e0375d400e20800293210270800e0801b25001274802a3c8d20001e9b4b6c00220826beb000060807e83c94c00080806ac9003e2c80a80800b8900265c80362ae55800180a50dc500000880400800ce51e0ee8802a080715d0044dc806801f244007c080055d0cdd1c807402482c001808002950ba9a48012080089f084c10807c0801b3b000b88800e08021e5000c7c80cc08033eb0431ec82f40b17f4010e4c1fe0034006072000180800955a81f50804e0800b6f00f09c80302817fc0030080172700321c80180800a99029db4800608001af01f2a881501d2488000608024df00a53c802c8b160c000a08aa8000c60802203000d148012142e9000a4a27be800120806b27001604801050f9ac004208007cf0039c08014080085d018278803601c9540018,
  0x3bdd8002ab61384005004dfd40012080022308002e70264a1004e08280d900071c801c0800e5912a34480aa023cc8050447d0700058080050b014a0081ca080db17001fe4802208006ad00c258802a080c1cd000bc4807e83245800320800cbb1c7dd48012080625f0020f080280800d03024c00804a08012b907a614800c0805e070046ac800408000bf2929d480b408053ff001b9c80244e644400c60800d5500165080f8080008b227c2080044c03c80018147078000202e87400044496dc001e06fa2000240800b1b00b928809e0802c39006ddc802a0777b8003c08042830014f080ac09876150000188012080377f056a54802a0802e7f015a80802a24e9ac005a05cbf800d801b0a8005a09432c00ae0801ca304a29880b008004a908f6d8801c39d560000c0ea0d8000c52c8f0001207e7d400480813d830003b4809e080013d018b008022081bc4300008485b2,
  0x96188000608008dd0db3ec80940d833c035c245d2c00e84b5f3402840800edb00244c80f6080acf7006398800608013ff02498c810e01cca000180800cb95470f0802e08a539b00003c8020071974001c080001f333a7480e01b8984001c0820315000cb480320801f99006ac0800a0804c79000da480660829f170002a080140800f5b001078806a08000fb21ebd480a80eb14c0002080f403000cd0800a08047bf00c24c80360803661004950829a0804aef00693c82be08035bd001620805008010af007f40837c098df2d000018816e080975d002c4c8048080763300234c802005b244001205a9e800060bdeb400360800047080009d03ec81004c0bc8380038080395b008698804e2d71e4000652531000041471080020233f3800540800cfb3c0260802e080036d01251c801ac17e10000a37620c004461837400061df1b80018081e62b0000b8802e026e140012,
  0x51e5a0002a089338f00005c80fc0803fe901c79c8510081409300247c810c025fa40042080064d11d288802c08010a304660080167464cc000c1b4a64003e056440002808011a7025d1080f0035c10009c0813c0d00025880080c8eb800164b7e5400540d2e0400242282c400200d317400280802b3d00a1dc807a17ff780060080e2f300039880300955e800400254280012080952100120c82f0080bd610018dc806a3bacf0000e08075a1001354807608008530038b881580ebe680108081f5c100077881c80803607000458807e0a35ac00e4095def100001c804601ea38000208039fb0009c480160842341000138801e080085900d86c80740800f7f0024bc800a035ee0003e084937f000424800a080013d52ac1080c0c1aaf0006c082f5630002588008080079f0220e8803408003c70102c080900803c0d0103e08030080166d1a8bc080242541480140,
  0x8015d701519880d40847a5b0000508040121d70024825978001c8817ab001f03f9f30001e06f48c013408b1b0f00007c8048082827d00015481f60c92d0000808002c5088220801608208310002048024080017f07ee1c802c02028400b208001cf01bb70803c1265880018543f78001e080006b0ad10c8018057744000e08d20bf000080802a2e434400c608000b508006170380610028080fca7000390808c02ee68001e2d121c006608019970e6c90806c0807669001268813608008bf110bbc85963fd1c0002403f338001003c67800d20cac1400320805aa9000f70800402d8b8005a05799c000c15804c0116081048d00067080062082a4001eab74380060060fb8007806d808002808059b100bce8802c07f6d0001c0800cc712c9488012080141b02e91480b4080016f07c2cc800c26843400a8329b8c0212,
  0x80279b00523c804208005ab0032f081b008015cd0056308046020dfc001a2ad8100006080416b000cec824a08003a9134bb0813808000ad1756e0805a04fb0c00020852e3d0000388028393798003c088e17d00006080440802903067eb8805a08002d73645bc803408001cd0186fc801e08005fb08a3c08018a47cf0004a03afdc005a258ff80012080336b001acc805408018d9000fa4816e08003d108005930042e1000a083fafd00021c8126162fc00134780868003a08037a901433480685d27a40088080006717891480a4080044306f074821a4782480044129580003c080011b04530882c40805b4b0003808106080018d00918c804a080085f148120803025a7800016080397d057cb48014080023302927c802802193c0042080001d0800071a3ebe9000c02d0c00008080005908005d102ce710028080164506306080188428500018080125f009480814c01e2a8000c27eb70000a2496fc0042,
  0x1ac09400060905df90000188018080149f000cd880300584580036d547dc008c0c3fa59000004801e93fb7800720807b71019cac804c080546b00d68c813a244d3801c6077814035c0d1c4403120802a0109d00080240800b6f003038801c080c1bd000480807e0801b050105b4801a0c3e5000060807d9f00053c804e0801a69000da8800a03acbc0020019ec400640811b370015cc80300800137046dc48006080042714826080240700f8003212d57c001808006f10683d4801c080155f052b9c804821309c00680d9484004602e9200032080067f00310c8010080150b28f1c4806c509154001e2cae8807260d47b4004410d1140040ad903400240fcc24000e08049370027d0801208050710040f4807072783c0050080062f72260c804631dd60000e4762b40052179b20006267417c000c0871540018,
  0x9186b700002480121a1fd8007e5e656c00020803071014e8880340809e27000360800c0913d01000018806c0804ac300381080bc16172800e808029e901fcc881e0084a62f0001088152b7d34c00122ddea000400770a0004208026dd0036e480240906fc00360800a9997bca883b0089d08006c08000710a0eb08004080afd50005b8808a530bd4000c08001510173c480260805cc30006d0802a0f8ecc000a0ba5e80006083d18d0000b4800208009eb0066288012bee22c01ae0812247001d88802008208cf0001a8800c0804db30024a08064088638000e2c84840282ac5ff8039a0f33e4003008053b900a884802a1b543000ba08057ef00474c80d238767801d00800f170033888066080e4e9002b4c802e08000b302b2f080260800f6b00b62c80100840255000234803808008cb1e071c8018082ed530007548004c0bd9c001e0461a0001a0802a6b0012c4801c,
  0x800ceb012260806403ba480128080729b002918800c0807b5f006cb0809685fe4c008a0800557012e30825c064db802d808007cf0130b8804608007eb00207c80064f8930001808001cd0800251023f41006608025ab006384801201ddf0025a01fe7c000a4b53b80038080151f058d1880160800ae7002afc80064db9e0000e73ebcc000c0803edb0250f48072025988000603f83c002208013af00bc28801e080020bb2278c800e084d0dd0001a0800a080040fbc652c800808edfd300001480760254d0000e1456340028080371b0180e480aa08002ab033dd08088080004f31c14081c4039aa8000c080108700c86080300328c000d2bd4ebc007cb6b5240008317ecc00f62382f800e808004d5016c3883b070167800763dbf84008002092c00120828d63000dd8800c081ef6b000190801606ab9c0002172a200004023bf800f6,
  0x81804015e40617806040807741001c80815c08008e90090d8801e0802e0100111c802c080098900197c804c080007f08000e5d86595006e08000f1080017f01c341007c0e5b480054080cd93005220801a23c7d4001e080496d016150806ca54ef8003c3c2de0002e21759c001401e7cc0048080010f080045502b82d005e0c28b000140ba538004208001cf16781c80040891b79000084806008001f302394c801e0801ddb000960801e0800b7b036ccc8032080011976994080545a72b80166404e14009e080024b08005db007c11010e080bfb90002bc80de080202d0d30a88544054510002a08218030001ec8026048c10004e0813f0700201480160800f4f1c63f8800e216d9c00040c5124002405d36c0030080045d04c9d4800208163f7000718806a0800713003624807203cfc0007e082d1b100012c80080592dc00400800e75001e0c803008003ad69a9ec802a080552b000300806608002592e3f1480aa,
  0x21e40000145acb380054349b500058080078d00bb8080c208009777e052480040c156c001808062dd000ad480446d5d6c00300c3eb4002a034378002808001a372bf28805401e6300072080055d00dd348056080028d00c10080dc080c101000d3880081a9c980012080035900a6cc800c1636b4008e088560007408006bb0a8ae880520230f4007a0973a00058b7d71000c60804c7f00279c80a208007db06f1e080800aae6000d0080032b00aec084b2034a4400e40800de7001ef48010023bd4000e08400cf0002188004083f06d0005d0800c08009f700c3d880080837841000388803a0b0e14001408026ef00067c817a080bbb10005a8803608021af0017cc80340800d810055a4800e080075709b76880700800233a04e9881a6aa3cd4000a7aecc8000c1fbab0000e080608500043c804806f07c005208004cd0ef580801208046c000c,
  0x383a80040080317304beb88252080064700aa9480f608003f1603c4880020800ce5006d9c802a080260b011f50803408008db1b11b8803674b824001e08004c101c260802008009f50fa1e080340811183000378800c084e71500012080863d0d44005a08059bd013ae0802a0800a13003bec801208005d5012b7880b4088cc41000080807808038d704cd90800a090bf4009008000c50800133023c7d0302265f18001243e00400220801b73023130801a0803605010fcc8390cf625c00520800133025db8803808001a5021b38801c10e750006e0800c7305fc5480e80800a1f0095c4805408076630084b4801a08ff7790000288022087d6d500018c80141487bc005808000bf015864803e0808a790001f080100803a1507341080669c5e74001408063f5000c8c80340c49a40042081fc7b0000f08090080057700699080e0d683b0004222028c071257574800060800a931ec594800e1e268000240801afb09b938801c,
  0x98e72f00000c803e08005290052d080480829f650000e0804808004270cf110803c0a63a8051c08d9531000020824c251368014408000fb024880801e1c1a2c00540814ca7000314800a3b5ed800aa08010f300919480341e989400140342ec000a08097b10004b0801e0aa1cc001e0809c2b001f68802a4e090c00962de1a8003c0c1ce0004408009a3027da88028212d4800de0800c7706ab54810a080022d035798802a080bb4300125c8018080fb7d004b7480d00f39b4002a18de0000780801549001cb0804a0af0ac011a081002d000898810c08044bf0019b0846408010b1004b988070262ab8003c080006d216990800e08014cb00648480820802c230213f0808c0b3d8800343117300020080e767000a708028aaaea00038091683300001080040803e810046f88026220204008208001e7d1f9e8805a08000e30800463016ced002c01a0d4001e0e6a10003c,
  0x801fbb0035b0806022f09000a0052830008c080026bb096488066089b98900008c8496080008902c340801214234400120800bf53e8de8804a106c1c00401f4454000e080187d216838808a0af3340048cda414000c01a25400be08000e5080015b061c5100aa4aa8ec000408328670008c4805003d91c002446204c00b4bb85a4008808001391a0694826a080013d022500800c0800fd10151f8801e08000c706bdb4800226336800600804b07000a18807e03b294000a0815ddf000198809010e468003608013490073d4848e70d5900010705db0000e0803c3500a71480060801387012968810c0800059029970816e082dad30003b4806e08001c108006170080d9003617b144008a2f0698003408051e3002d90808c393d880012080509f0062d480a01a85240018080033d06e934800632ae8800860806869009644800608061790006e08034080350906c2888006,
  0x3fa54021c08528d9000034811e08396e90003a8807a893b54001e080024b5c3668801e08004490641a481380800d7900947c80dc08634c004e080001d128a188032125f8400162bc1e800020800a2101103c802e08b268100007880180800095d7d8e8809c0800029119d60802c01c3280060080119b00782880280806d0f009a388036080024b00a04480065c0580002608560401b025f2c400164e385800060c4df40068c6586c001c08033c10007bc80320800a8102cc9083164ae494014a080b1410040b0802a23c334012e0cc640000408005090306788086081b4d300064c80482b164400fa083f8801f408003b908008590055c1001c080556f0005e880aa18b64400160800d851af89880540a902000660807e6700dd7c8026080010d08002e7020d6900720806c670003048082110ca00020057820001c09fcd80024080002f08001b10afb610018099d500050,
  0xbf8040060137b54000a0800e3b24c7e0800e0aa824004c1df0640014bceafc0022080038b0678c0800208005f3009d6c8036041e70008ab89924008a0800d03148e08803c0203f0002a08002c500972480422097c80006080a1410005bc8006082d683000140803a081090d0010bc801816fe0c001e110e200066095b5c002635ab180046083cda900009c809e01f1800342080029302189c8270080035901c0f4816e08e54000602fbe8000220370bc00120800137080017510d1a90006598e0c0068084eb7100005c80e42acd6c001e4f98b8005e555984003c08001b108005ad011f050008080986f00b78c80280800c7302d36c800664baf8002a08001cf07b4bc800279de4000100806ee90098a080b608003f10a463c80ca0800dc7547020803005e740005a677ab4002a0800fe916e91880e41646d001ce02283c017c,
  0x2847f000180c516000d801c3b0001408003a191d3d88114080082101a720801608002510a8b7c806669d4b8004208001df01faf4801808527ed0002dc8056082ac9d000208803a08000c70b7bac801e064ab8014c0800c31a0e4c0830408004fd0e3598801407af9000060800dd32c3adc801e460f88008eaab73400960800071080022304a101004e09962cd000024808608019970079d880a6084f2df00017480a2080006509e0e881f210b3cc00920800bfb009340800624665c003017c864002208000a301a190800267eafc006a08028c100a5788030080010702be488048080146b011d7880140802b7b0024e0806c153478003c09468730000108034056dd8012e0800761a1477c80a21870a80018080062f0128d8800a0809b4500045c81623de9c0038a080102b0bd41484b63a59c000300609600002081d7bb001754800a1d95f8001808008bd00c1f8800e7dbdcc0024,
  0x8943bb000028801c9b9d60006608004fd00db24802c020cbc002e08013af006ea0804894bb7000240802beb015b88802a074694003c08184a900012c801e154500006c881118002004607800642f256000c0032220010e1faae400a208029d5000fc080563b7acc00de0210b80060085b580054080007125ff90819c5250180014080148d0558b0801e0853b07000074800675357800dc01df100072056d6c004e89bfb0010e5f3ff4006c020094003007d5a4001a08018350d5b4880ba080094f186424802a080349108914083a8080010714baf0803c27203800ca0ce4b40008a9b694000c08009550021d480b808086cf00027c81260201000146080586d000d648126080092506755880420801069005774800a,
]

theorem S0 : RSFrame.seg 52999658000000 52999658997584 0x410400041150500115050115500011415451055451555555450414555444511055555051555555450555555555551455455550555551555551455551555451555551551415555555451555551451555555555555455555555451555555455451555555455555555455415555555551555455455555555555451455555551555551455555455555555555555551551455455555551455551455555551551551455155551555555555555551555551551555551555555555555555555555555555551555555455555555555555455555555555555555555555555555555555555555555555555451555555555555555555555455555555555555555555555555555555555555555555555551455555555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999657991808 0x0 D0 7639 = true := by decide +kernel

theorem F : RSFrame.finOK 52999658000000 52999659000000 52999658997584 0x410400041150500115050115500011415451055451555555450414555444511055555051555555450555555555551455455550555551555551455551555451555551551415555555451555551451555555555555455555555451555555455451555555455555555455415555555551555455455555555555451455555551555551455555455555555555555551551455455555551455551455555551551551455155551555555555555551555551551555551555555555555555555555555555551555555455555555555555455555555555555555555555555555555555555555555555555451555555555555555555555455555555555555555555555555555555555555555555555551455555555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999658 * 1000000 ≤ n → n < 52999659 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999658000000 52999657991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999658 <= b) (hhi : b < 52999659) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999658 52999659 RSData.cov b hb hlo hhi
