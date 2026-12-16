-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999824
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:19.166365+00:00
-- url     : https://prove2.me/submissions/ab395fd0-f59f-40ca-89e5-46873a9b4c84

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999824. Every even n in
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
  0x800061080049d028909003c0872c91000030802a081dae300018c8008080636d011e4c801c19f6a4000e0802a83000568804608010f3001d0480320f38f800ae8a083c00160801feb052bc08018080177703ff90803c0802d61007ae88006340b0c0032af99e8000420b92001e00800455326b2082ca08005fb010c14845005ced400200803e3300ae14801208101810044188028dd0d7800021dca5c00182b4d34006a08068bd0005d0804a43f9e4001803cc8c00880804b0b00075c800e07538000423f4c34008234d5980018031908001e081aac50002ac80080c083c004e08007ed0d0a60801809b244100001080120800fbb005e24803c0805a7f02be948070081762d0006b480144b1a5c0058087534700003c80326a14b80030ae43d800e8080074f3c41288030aa6b68005c080020900fb90801e0701d40046029298010e0867f6f00003c946a,
  0x847b9c016e08004930037f8827608002ef0775d4834a08003c7535e5880480827ebd00008880160ef94c007e3ac6e000320802a6504a8948022080f8d70001c88012ca320c003e0302f800784813580012149744000644e768001609c324005a0557580008081447f000358805427e8a000a808009a3127eb0801608004c15a54848044133e04000a055938001408000a7019960803a080a26b008a24801808002231f479c803e08027170878808058182070004408020c30016a881a408002570800823009b01001e0800ed5003afc86480288dc00400803bcb00084c8008a0948400700b5404000c08342770000cc80547e6fcc0006669588001258743c006001af1c000e3ad5d8001609ae24007408080c90018ec80340827b75000264802a08008ad04f458809e03121c002a080151f142478800a080234503111c80320800abd00e2a0801c,
  0x80246b087cbc805e021258001408008bd009cd0800a08005ad0ff3e4809c080063d015054803009843c000e08002b30089d8803404686000080204d0004c08050e3000fd8802a237e7c0086080227f0019e8801c08002cfa11ba0802a14e1c4003209b7e80030080202d0152388030080006d0800139034f59001806f7d8002208004190083dc801a217c00002808009ef004050807e0800f293cfdd480c60800977003d3880360c5e14000c08083570009fc803c08dbf400180805c0500420c839e13b1c003aca79f5800e40800089080018d03486100242f49d800f208c21c000a02ec20000e0801eef003004809605f308004e0dd854000a08001510525188002a2fe44000a0830bd5000810804e0800e210cf92480440919fab00001480220801b25014fb8800e080222500340c80182381140024088770f000134808e04abc8002a0895d050000248038080425b0011fc8040,
  0x800c0b14e470806608000e5080026505a69d001447fe8400580898140170080e0d7000734801e06ae1000ca080417b003174804e03bac0000c1b1728000205b534003c08031ff0018f48058080034704016480840800f53002dfc80a208000650ee770802601af5c058cc1494c0026080005908000c506ce810004080493d031d88804a0809c7f00214c805a0801f7b01393080720800d4f1d6a5c803a0aed0800480805a2f00b4d8801e080325d000f24807a2ca208001e02dff400ae209080000408007091fad488026080102b00e3bc8004080b27b00024c80c2039aa000a001d76000a2080006b08343c80200800dfd0018ac80b208a72f7000078805a080028d010cd4806c36b55c007e081cebf00015080a4080554f0163d8802e080031d86a33c801a08bb1e7000028804e0800de71e9e2c800a53a258002402d4e0000e09965c00100a9dac006208006ad00836081500588800606,
  0x80501b000614809a08002b3230340804208008690b1dd480980804d29007ea4803c032cbc001208012290ba97080240801105128a3880d6080754d0008648036080c8110019b082940bc808006c08000c508001c1055b910360080032b0c4dd0804a080279b0009bc800a01a3e80002080064101c7b4810208004b10b3ae0801807333000064da0d4002e126258008c025ff00046080f137000a74801803345c0036096f43f00001880304866d800320823bf700024480363a21d80028042bb8001a08a5b6500006481240800329004e5480202b95ac00e4080a9fd002a7c817403692c003a080503f00d15880120804faf007d6480440802e7900069480420813b8f00012880220ce51400060800a21068898806808007610ad1f8800c080044921160085da0800c6d0034d48006080026b01dac0804208022bd038874803208001f700f898808e10382400140800dff2cae7480240822c85000ff480040800b11076824808a,
  0x1b540c02de08016cf0111408016084902d00042c801208006df004c5080200800e8700b0f080242b7f780018080763f00e24880b208072d7000954806608009ad00cf788018080049d019128801808001c103736880020801f510db0a480100800b23040074806808042050092fc801008006a33b9b74800c080050308b1948002081afa500026880460802f6f04a964802c08000f14ea604807008017f3000a8c8020080035b9611b4801c0800371039d8c80780800515058494809e0402b000e8c92ac000b608024af00e8f480ca08008cb013440804e03888c008a0800061080051b0753f102304a4d90000408002e3440ec8801408380ab000580803c992e48001e0823de900025c802e150f90005408001a5010f38806e0432640150080018d46c4548108087200d00019c809008753a90000948066080109320a530802a081c3df00175480340800af34e4e3c80c60289f800300825877000078805a0800959004fec800e05fe4800040800259326b50806e,
  0x802dc70004ec800c08bb0c002001e3a40046208f98000e0a7f2c00100807685000f9c80189f0f54004a0a8088004801b9580102080306700093480a80587b400cc768e74000a04ab9800721fc5240054082e54004e08016750639c080b608001cd04147c80be080041b8c2bd8840413a8d0001e1478b4001c08001d304782c800e080163300c5c0801c08002b31f1508800c080468d0134108012080136d02897480080800a130523c4801015c6e4005a01f39800ea082e6e5000054811408000c105fafc8018022d3400063d245000447957d800120802fe705731480460801d630165a88068080079d001ee8803008024850043b8801e0800ab5001e4c802a080161b00b7f88030058fa8004c423b40000c0307c8003c08004b10a479080901b1ad00086036a3400cc081a4b30007ac847a0640e800a608058f90002dc8018,
  0x31390000a977244001408294970004848046080bf6b0002e8809613a85c00980804e3503bb64824cbbc24400fc3fe594008a0801d7d00c8f8801008082b500463880ae086a5190001d4800c1728840078080176306cf84801e3f40f8005a0496ec00ae5715a8000e08068d700034c80823fbce8000e03a36c002863cad400c6088e0000fe0800c5f0e686480e201a7c000c80800029080009d05de31005408002950800737005ea90004039c00003608183cd0022a4801a082760020802655000ec555448008208003737fe35481be08fd85500002880fc12cb0000e20409ec000c0800c770023dc80365e0758000808811ed000098806c080004f08000b50c58f1002a63ff8c003408053830027e480320800a750cfdd0801c0801d95142b78801408039a1001c1080ba402bcc005e0802eb1074b2080240803afd00eb08821e026cb4044e0cc3000012,
  0x810c33001818801a03064c002a0a55e0003404d3880060080007f028c08811002903805528be824016808223a5000a1c806c04e1cc00580800eb911826c8032261b7800040803d6f002370801228a784000608010210282c0816e08052c9002604808003a70c002a085d6e5000070801862f320000608f986b0000348010b77e24001404252c001c08053b9003e34807a2c902000ca0a509c004e08007c92f85f0800808000351acea080420e80ac00580800ddb147c6c83325903a8000402da80002408001b721d158806e343e74000a080016f029bf88020618bc8008830c948025a080901700049c800c0802875036004803a0801c4b001338803c0803d3f003840800808044fb014e3080040800c6100d3f881020837dfb0000b48032080035b05b54080280800683cd6ef0808c08449270000c88126085c7b90000448022103ae80048080009db506f88044,
  0x89211f000040806a0800da300de8480ea0ea468007e04edec04e2080470f00b84882260c79140072094e78000201d27c002807c8e4001e0800029080080508a6d9001408097cd001310801216225c009a0800eb1521e38809e0800a6f0634ac80180800a9f0b5264801208301250003b8803a04f524000e0b4b66d000008802408020ed00271080820800061db4fd48036345fc0008a09cefdd00000c805a08038a7000a3880380349a8017408001cf08002a1010d610120080049d008c208042080009d080024103d72d00d26ae418009c03f980008e0800cfb37f404802a08e28770000308018027de0030808004b1003eb0809408001cf011838806608006ad653b5c80600801b2309c57c806e08017b900dac08012049cfc000a080006d048798805a08004ff6952748024083de710000fc806c0de1bc002a080121d01e6608038174df0003a29f27400ba15ed78006e78e9e4006c08337870002548016,
  0x345bc0003a080625301c9ec835408051470014648032087b3f5000140800408001cdd2a21880061adb640032200000742c1d8c05a0809eb3000f14803c19652c00b858cfbc006208002e70a5b9880780489e8006a05979c002a6148b0003e080dae900050c80ba04dde0001e080916101224480100800371020a0c80386d57cc0030080e17f000434802a0802f810006e0809a08004e101434c8026081bda300026082320807b01001ac483d4085b07b00011c8006080440900c968805a08158c5000adc801c080013308002cf037045005c08dbf8500001480dc2cb4c40050105d4c000c9cdffc000c0801e8905770c80c6080169709f7f080105a5670004a080dde7007924801c101f1c000c148ca4008008116ab002bfc807c02a9e4004e0804549031bd880140800c2f042010802808001f7021000801e0800be1002a3c8024080080f054b94805c0801fe1004f9c80ae080d46300332880220377c40032,
  0x80c4570073a4800608002f9905be0802408000610b6d78802608060cd00031c802408444c001015a91400620ac1e001240cfbe801160ad554000c081fadd000c1c81a80800251080064700bc0501462a9c98005208008050074ac80200469ac006c08155150000ec801c08130b7001fa48048080095f31ce0c8024080011bbc946c802c0800f431a6ac4805a507920005208004bd03e694813a04aaf800e87cb70800cc1dbda00392134b540036080038b2cf710807e068e94000408124cf0000cc801e08029f300ad10804e0807c31001554808c01e2e40066502d90000a0800065035cac800608006791d42d0800e08027170031dc807e10c8c80106080040900909c80fe52ccf0003008016c3001790802a080bb43001dcc81001fcb24001408013d9004de4801c0806ffd004d04809608143c9000210800e02b4ec003a0d58400080080080500d240804608001af59c6ac807a,
  0x1b7e24001a080a0d900027880b8aca448024e080dabd000574800c25b4fc004e01f4f8004e042914000a080083f1bece880aa08044bf001964803008016ed002464807010c6740032050b4000c008001afb8904081fc1af838003008003d7004e78803e08001c10339dc8082080046305fa7880540975c0018208000e90485bc809608012df118eb080169ad2d4001e7ddfa8003e0575fc000408013eb01212c80a2080371b000960804a043964005e0801c09006150804808001b7373200806808108ad000110801008024bb001590831a08004d503469c820e2036400020080035f08ed808046080005305367c80660807bd300e598802c7ae670000408147650000d880120800067d5e3dc805005b66c007070bcfc005c02a89c01d40803e2300398c81540802b970448ec805608003e50238908040486a50009c74f4480128b8d5280004989ca0005a,
  0x2d2af000140815bb1000f6880540801537002a2080c40849925000048817c0802029119a20854a086e440024080243d0642cc802c140854000c08001e7080032b00c2d50054031564002208003fb006fa880027831cc005a0a59ee5000010801008016190121b0808408123fb00310880420802861004dc48038080172700548c80067f2178002808356b9000078808608005cf00787480d80805c4d000a3c804e81e1e000041e30d8001e2810940038086cbc00de08001a3038450800a08005c914c90480361f18b000f00807cdb001fb0806e65fd4400f0090adc01180c0294002c081c45100032c8070b9a3fc023c8a8944021a0800af33cf3c0800e08025e10122fc80fa0820bc1001530802408019b5007698801e0802987005334800e080109d0e905080280789c0004208022e50080ac8054080d84d00240c809208615000045911c8004e0803f6705613c806208003ad01c4f88016,
  0x1d152000780831e530003b08082080075135250c802c7b47e4002e0870601000048803c080b81900084081a4140568013808006d90644888062d8a7bc0186073eb800102c4a08005aa6ad6c00121fb3c000aa08009f5021f8c81a20865c4100007880122c7aec009208028070012e0802803771000aa70e26c000483a9e40002bbf0d0002a535c84005a08034370125f88016081a02f00081c8162191c88005c682b80003c80fd6802d0080a10f000d48800a080133700d7dc804e03ee380006081969700075c8032080099b039dd88094230d600060080409101cc20836c0805e1b010188809e061c64007608168df0005a0810e0801df504b30c806608008a5033b888002080a1c50028f4808a84c8e00030080016f05aa00802a07b0040006692320001e0800d696ca2048046080003d1a9748805408006ad0072308030080002b080075508e7110030,
  0x800dbd00b8c88056141be400900800b93078d9c812a0d74a8002608007cd00706c83a00737ac00c0080b5730010a481560802209057a2080c6080012539303c807a522da00006087d1a300016480e80800b6509252c800e083668010e4185c40094b2071c000c08061c90097d4802644df800012ba430c00300800e3b00fd248060080011b258e2c80540800fa100f82c800a08035b7087a80801408003296d8218800a0813e970011c4800608a22b30000188026232d2c00963f2d40012a7ef66c0338231a0c00128bb068002a08119ed0018bc806a08005bf9d251080fc0800301029d78800808079690002f8800a0800065066d8c800c080758b00f024801208007c3ba24a8800209145c00f676dd08004c08000a308001cd06705100e608002ab54d23481840800c2f001a1c801208002651ea3988018d71a3800120800577079164802608f4f8001c080087100270080249ed9d8002c,
  0x8007e1051900808006aa00020a0801e0109ccd4803a080dd0f006948824808033f10729c8806002d80800040802e9304a160804808012292943f080320831dc90000ec81f00800cc762712c80720804291007308800e02f854005a073f4800160802069002814805c3543ac000c16ffdc003a3b4528000c02a51000922d74a400348877cc00623cdfc0001208044f902b15480be080569b0052e0816408001c10099088172080011b099b1c801803a44c006e0e2c7800a20804903010784806408042050053ac833e08005ad004420807c08001cf016d5880560802d3b018c2c805208001eb25d5388002082033300106c804e080018d03b0a880581425a800020802441000ae4806c080dc990031c48018081c217001ea480040c2304001a08380000062f91bc00343eb62c007a0694b8008808028ed085cc8806c080222500f4508002194ac40078038dec0022,
  0x5f0340090024fb4008a080033726f250801e0800a6f1357a48008035eb40156080127100a6b8818a01fb840096081ff6f0002b8829a080892d000294811a085b9d500009081500802d49000ed0801a2472bc001e0800955005fc080589bfa9000504bd5b0006a0ad7cc00141665ec0006a3c0b80018106e580028080a6030004c880320800233c468a48028898af4002a136320005c08043ed018f58800c080a0bd0024108018c8dfa0006695095c01fe080310301ecf880dc0c22e0002a09dca4018c39c6cc01be060b38001097399801680805ae5007b4881fe082327f0000b4800819a0d4001e05ca400006598874005a080ada1002480803604006c00460800fbb00cb28807e0800989002b8c80320958d8005a67ce5c002208ba097000090806001a2b0004ac04c640028080f38f0054b48246,
  0x20b0800140836bb100011080940801591015f18803c08007cd13533080781a27a0003e7e006400a02957940230173a1c00949280ec004e0804d4103ccc08006085254008c03407c006a08017bf0bd1c8802a03cd44000802f6fc006c2eb4dc000404abec0044081d3b900010481c6080110504d790829c0569f80016080092b020cac81a4080019921b16c80062b0548000808003371ceea880660800d8500bc5c809408006a300327c819e081875700028880980800151034ac8801010dcb8004408390d3000160806a0806ac90153e4801412b174004e04db78001e26f4ec00ca08016250058c882ae1137bc012608004a90071b080540800b7b0061e8800408023950086a0805608030fb002fec802808000ad080028d11109d00740a8de4001802578c006608022bd001180802a0807b19005f0c804812f5a4001202fae800582273880012,
  0x800e3b04053c81a087e434003a08004fd480d0883860813865000f14800a02398801040800b3f0050f08004024858001e02142c0008021f44002e0803d91038b2080060815b470008c48006081f4c9000168800e08059ff00041c800401a49c00680800815001ea4818c021154002e04caa000140800dab003e78805a08000fb095b24802808003b9008ff4803c08007bb01d07c8042080015b01a38880c2080521500223c80d608003550121c8802c08005654f7930801c080602f0007f880e4021ff00018087cb530000c0800608a6f6f000084807e08d62a7000018802c01ada0008208152e1000dbc8110080055d02c18c80960804c570293b0807608352df0000e4806608002b30b4f7881381f6ab800620452cc00e8080111531962c804408005ab1da9ac81440800d130149548126510bc80118080085d785a4880180800a39092808805c080fad900242080060800833003764801208c1fd300007080ae08060bb02945c80be,
  0x800a49003e5c8016087371b000078800c08001d305934080eccf2698001659b2e400022259680016085c1a900006c803214fc48002e080bf89005fdc805002f56c0012354ea801560801bd90c8adc80c04f039c007008008c31d9604800602a5d0006e74d0ec010209869000c40803f3d036648804e080d1410042b4803001d57400780baa2c00300c6aec001a06b098003c08443210000d0805a1d454402eebfe480015a0800119059b8c803e61ea700016080cd6300246c8062080a12900196080340a30f8004e3e3cdc001e08001c908001cd008be10032080019900eb0c81fe507140000c08001fd00c2f8800aa1ee54006008026c90012fc80a20282f0004209dac40056080bf4d000d608088080001f10b03080140800b6515d678801c061a70008604189400a851dde400580228b40036089c7b50000188066,
  0x80028708004c700c48100240326b80014080c4730007d080b40803a2b04bfc88018045a48004c62cfa0006c08001d307d2388218080a2d700126880e2581d6c01f47d0f3c0198089944001608327eb0002d08002080064d01888c8042a395380016080052915adc480300800a210022148042080098f33acf880ec0b162000be0801085002814804808000f1080041b01968d000c0814dbf00027c809e158000008aa00a3c000c08024d7000944801008029f3000c24807a0801e4d020bc0801e3bd904041870dc340104332e8400400416c4008401e024004402c914012408000d30b2704803008066410008f4802608aed69000028802a3c7afc006c0800e9500193c808a1debc8001812cea8001c0800259052620800e22521400241db564000c45ae440012080005308002810f410100780800be90de35080400826977000090800e123044003653fbe80042,
  0x1b18000140506d8003008c6a8005a0a37540046080107b0032e8819a0800de502497481d2080236b09c8a0805c0800f0d0140c8801608038e3011064800c08014b70036548024083854900012c80144921cc00a2031fd000283bfb2000480801e890030f080a40805a7f0241b88010080035f43dd1880a408001af098560800c08009890024b8804008001f7224928800e1cca24005a08020fb05d0c8801e08003a900b314801084c2dc004a0800d7900332880160800047098f948108080116900d7ac803803fdcc001805d79c004e0800239080026500b0510070081480100015081b20803a4b05b444826e0800d030075308030080458f036750803202d554005a080d45f0040b881e03b09c8006408274a5000510819e04b27c0014080bd1d004a2c803a049cc8004a06104c001208004e10068208052c19194015008002ef00830480680803d97005584800a080022300d2a8802c08005cb0138a08010,
  0x80004f7a0790800e0806f9d00983c801c076e6c004e18f780003c0806053003fd8802c08098f900c830803408004c1080059f0032890050083bf0f0000b880100804fb7021b88801408008bf017b60800a0800bdd0025bc80de325e90009e080265900c83c80e41b1abc033655b0e0001c027c48002a093514300003c80180800a7f004ee4808a375ab0002a1c46640012081a0c50015a88062b16ee4000c080406d00091c82e008009a9057dd4811ca5babc000a0800a3d003a5080140806ca1019a088024025b80004c080012508001bb053aa900545fc34000025088a40046080032babad10801250e55400480806fb500e574803c3ae9cc003008024df0011ac810a0806ff1004db0805e3ac734005c17c3d4000a4fe5e80032085c3c0364033ef40090080008b05e50c800c06a23c00560800071025cd8803645b0bc000608023dd009100802208293b700009c801e,
  0x82411b00048c804e08000350800071340bc1003208006fb0187f4800c0801003151ff48016865cc800800800e95010aa8803a464a9c001210b480000c07b138006208001af0a352c8034083cd370001a48176080228500409080820800c0b1a6cf48180068d3c00180800ffd00216c800c084e1990002f480380fc47c004608004d5b38878817004c0d8029e0825bcb000eac8020a4504c0046046e6000120800b8900d71c802c242e7c003a119c70001e117dbc004808000fbd3c88480380905263000034801e03ee28005226bac4009842e894008a081fae900023080220800a1f0063b480086c6c34002a08008bd002098807c080094d00525080326a16b401aa081eb6b000cb884e0112fb80010068ce80066080b93b00021c80900988b0f00002480060816d170001e080720ba4a400180804db3002a5480360801a0500132080440800773aa1298801c04b8a00078,
  0x80cdf700137c80780d5fa40024dc470400b4839ec40012678df00028080095900c780803e04a3e4004e0801ead046a48802208024170456e480b0093de40052324f6000c208003df03ff9480760804c5500bb50803806f1400204080b3ed0006c881f09745c800a4080032b537dd0810c0800f470010c880260440d4000a08091f9004a8880123138fc0002080044901a45080161786a40038062044002a05c080001e081e35500196480546ac88c00043aeccc000e041318002e77604c003801c54c004e08002930276708010161910003c05c89801b80cb488000c08006f10025d080760805093001224807801e7740356169118015016367800c0020eb8000a0399cc001ecbd4c800e608018b902a8148018158f14000408367c009003966c003008003b3005154800c,
  0x80d34300049880140977a31000010800608084f7000c1c802210dd6000440801c4b0052d8806c08018d70481c0803c08023d5008318801c042030004808009f7099c00805a08058d500198c800208010f10050388010027d38002a080112700120c801408004d50aa01480364d734000100808c8f0001e0800c0a14a8004408353e10002808160080259f00e040831208015c5000a74800e082899f000080804608bcd79000024801408016192b830480120803afd005e88804808047b1004348809cba11e001e40acb780012080013908002a503a765005a0a1f4000aa0804807000b2c80ac7bfd1401be08763390000388018dac1e80006d98e6c00720813ea10001d880300800b99003db8801208046330301e480100811a3d00153c802408001d30558fc802608057130082c080242d896800220800d1f00315c80a208027c104d85080ae4e9ec403a2080671f007e3080060809b2700326480301c374c00200801d7b0c31048108,
  0x80031d09720c80120807a570001f8805499a500001408000c16a58c8802a02f89400180bc3f41000004800a080258d0006c08054026c58003e607184004c08016a900288c803e029c78006604b7b4013c080028301ac34867ea63758003e0be836f0000048010598ddc00087f429c002a0d58180064076200007a47e4cc00128c6158001835a758001010e9d8001203d6d400540801549056f4c802606b0800012080f9e90001e48016807690000e0802e7900253c80045121540014086a640066080cc610006b8801809bd97500000880240800ac1091be080123e6af40010080016108001f302082d00440c00a4008803060c000208002f5032b40801808210710004908004181ae8003811796800540546b00388080166f002e208320080244309f62082d6084719100014c801838c7440006912a180010,
  0x214ae40034080055700f2f48032277b68001c0203a0005c60a118004223c374000c080080f0021d4809008320390003dc82925069b8004808005270052c8850a080af330021b48008b25424003008b0c4003c089103100006480180524e400060800119017c00806609141400120800313153f10800a4e0c3c0008427a8c00041fee940012878340000e08aef13000034801808002bd007d74803408000c705f334804e037ad0003e0dad7c000401c52400180800d79007a04802a0802e030036d88008085d8b1000058802a0802e37000dfc802808267e50000b4800c0848ac00026d5f2800180a3d3dd000008801e095534d00001c812402a7ec0080098791f00001c84263fe4b802280cab58021c063ad0001c082e60f00025880128f17ec002a0fc4e0004808008db0b337080920800a8500859c8064080050b002c34800c,
  0x4d20c00221661e80074038e90001c0cbbf80008155428008208004a90128f4803c03eb5c002c0804cfd00a3548028080038f0c8724807808029230296ac801a08000e90a3a20807005778000b03b14a0005408172790006f8801608003f10284ac804a08109330001a8803c080143b002240811e95adec004e080b70d0004f88006080033b004eb480200803b7100e54c803608004076672d08060080061707cb508064080003b0800043092a19005a080817d002724806e080decd000d4880f4080e17f004d10816208001f30ebfbc83ba57949800240803d73030c90816e08010690a650c8044080320902ad9c804857c3c4001e08000a30800241039501004c08004430145c8805c08001b700df90800c080e3e10001e8801e0800b65006a34801008005ab014dfc80020801387005f3880760800a7f003da480960be3200062080137b0293e4803402d474005008001e700c92c801e0800047039e68802808000610897d88002b32b640030,
  0x8285f70000b480980812ea5001e7480f02be254003a08007d311d780802a025cbc0066080025908005d500c2a10056080130700fa64800a46abe0002a0bd4bc004e0806631002fd08026425fe400400800191027654809e0800e5d018d58816c03225003ba9128f400ba083a6a900028880320808609002edc8022080019900b940803c0f96a8001e01dd54001858b99c00de0370200006080095f008a0c800e080614b0003088028024f48002c01a230000c03f8180070080002b08004fd08edb9002608169570000dc802a05af68009c0e180000de080b2fd00332c8046a6a658007a13eea400a20bfd8000ba0804e4f007814814a96368800543ffb300094080055dca2a9880060800107bb9e0c81560800b65009ab08134080051b06bc98831808002c503306880d60a4db4001e08935dd0000308038080002f190000801c06e388001e0800b290024248038,
  0x80199700360480182109a4004608004a311a3a8801e0806dc100048c801a9bc4280004b6b080002a613bcc025a290528008e1f00ec02d60800e7d0b31f080480d542001dc0800371080041901398900060803af300f54480360803f3d001c10802201a7540044080658d00143c8004361b84001870a9340002021d18001c01ef300128080146f2dbba0806c08376070001888060080079f1ac338802a2e8c2c00d22963f000220d05b4001e68a87000181ef8a0010a080042d007a8c81e001a0fc017208095bd001278802c09ca700028080f017000240802c0800a21004328804c13c6b002ae08007eb00641c802808005510040d4809608018d70194e88026a7a604000607d7a0004008048010037e081100802e9d000b0081f21bd54c001e080352d0040a080066d276c006a08009a9165c00804e258ad400260c4838000a,
  0x809043008a8880123e0ee400120800035080040908c23100121f51ac00720ab3f8000619a774008208027370012a8802405ad50000608003df00e31c8008080298301e61c80460801db3001548805c080016701d8d081d8080959b00444083c89744b001ba0802735001d6482185f074c002a08dfb800300802615003c58802408019450fa2b08028080001f08000834f0a41001e050f1c002c0ec5ac002862874c001e080349702a660801e08009c72adefc801a0800ec309b3f080240853e4f0000c880220800f5b02ab4c804e06c0a8000808000c1046208802808007550066a880320800d5543fb5c80c60239f800220a8091900000c858e0837cf9000138806e0808f59004cc48082080051508006410048d9026019b99800300887887000028807608000e5a2c0cc802c08061c90016b480422ac8b0001e10ba34005e080038b59e0c8800608016ed07ec6c80500800bdd65e394802e0201f0004229d984002c,
  0x80008912c3e88046082253b0003fc8018080201d00471c80128aa1e8004808bfe5100001880f0080310300cfd88008080017509cb1880a8080065b01b008800a0804c0d0006cc80fc080bbcf000324804e080048b004740801808002d700d0b080120805e45000f9c81160803001001540800c0801f85012248802e573d740572154fe8005808000fb44b12880e4023a90003e9ee3b40036080260f0012688018033ed8002e08050d50016ec80141e19ac0094080bd35000b4c80020805f3b003088803a491e8c011a0830e23000180801a08013452cc93c8004081490500033c815c081418300086480260801aad003ac0801608022390771cc803868a51400180804ce7000e2c809c080c1cd0006d480de08010f3001b808364044328011a0801b31006e64800e0800b514f5118805e0824ff10000fc8006080013d04c1a0806208020b90027bc801c080070900c06c800e0800a75002318809a8b728c00780a0ecc01f8080029308004c700aced003e,
  0x809bdd00073c800608008ef04323880540f158000f008009492c97e08030080032b015ec080a00c0000063c0586f80168400158003e0825d03000e74802808002e393600c804e04f350000e0804c610093ec8042084f7fb000070802a0e53e4000c02455c00060a86c910000088064080efc3000270801a08000bf03d2dc8024080c367004754803a08008bd001f80800c02d258008008000292350488010834cd800424a22840002080024b02cbc0c006ba3154000604772800601ac6d8003008026b30a6cb880b8424338003008014e71281a88020080032910ecc8804801d5b80054080085311dd408072acb0140198b8cf5405226e75d801440c01a0004608001f308002c5010165005408013d9240bf48006040aa0006805ebd0001601cbe40024175b240032be7648005408004490082d0803c37da68001817ba780048,
  0x80049d0085fc8028080c3e3002d3c8012055cb0001819f98000026d8e44003a080102501e9a8801e0708840044049e44000a080042ddd6df0804808003df027de08030080011901824080121610dc004a13005800520800aab00162c80120801619007d4080740bb778000404dcd0001e216a4400380806b870013848028080093526fdfc80181cb48c0098040b34015a43fbc0003c0823cf5000078800c08000c708005770160b101a0260030002a080092513a81c85c2620bc800240801d75042bd080800800463008450801008002958d7fb0800608030df004a4c8014039314000c0fb63c00a80803db503ecec801c031a04004808f8c0900003c80020800cb3114de8801e080240503c094808e080064700b7f0804208002691ce8dc800c18ecf400080800a7b002ddc8094359d24001a08c4297000088801e08016f9007bec801e08013f30028d0801c01e6780002,
  0x8c608b0000548266797bb801000800bcb6e36b88222080e6f3002a6c815208511f1000160824a08994c003208003354e7f888006bb10d4002804dd3c004a06ee7800061b362c00160809d15006240801e08053db0112d4803e0d38f8006422cd40003608005650081fc80320800eb1009c70800c08ae4d50000288018223d1800220a302c015e080028d0247188042080051100e06c8012080092b3f35008120080006b0445c080c6085d08500011c821c4235a400f408199cf0009e4808a080040f0906008012080181d024c9c80963348f00066080179f000c6c8018081f537000f6c8012028b30002a0810279000804803296ef4800780800cf108ee3881f205a91c018c0800829002c3c80220800f3104f158802440f4a0001808079f30035d0800608070ed003a4480420523e0003296a5340082082520d0000a88042055e9c00480803d750021e4804e08008f90019c88032,
  0x9b7380078080e63f0033f880640800bf5015f6080a808126530000f081200389d000140801bef03e2e8802475a2a0002e7fe6e400300de75c00720814fef0000c0800c0801a2f0672a8801a08036cd07ec5c800a154aa000200803d97026aa0802a0f4d0c005e229e9000c87806800132080a1870042dc815006dbdc004e08001fd410da080ea8fc65c0426080013d0119c0800a080105100d314808008066eb0003f480122519f8000a08027170251ac801e0e9fe8008c0801163232760808e1db1c4001208002f5b7ab60803c080051561de38801e0800199037c44806608011ef3c26a0806e0a8a9c004608026dd0ab918807e0db00c007e080001d0800029222001007208003fd008f04802456346c007ec61998003c03a3e0003c080b8c7007878803603063c002603833000302e0450001e08000ef080020b038d4d000c0801139001664800c0ba1040028,
  0x5c9af0005c081dd80010080362304783880441378f000222ab0f400480800a8b176874800602e1d000a85641200002080023b08004190071d500a822fcc4000ac6d2d800b403e6d000209ca8b000ca0fe9f4006208002cf08004ff011d2901ce9f0cc4005808011a14e7974811a031a5800aa08003c7006904800a087489d000150802a55b21c0014d226b400222892f0002c08facd9000038804608001c104c794813444d3c400c608003b300b52880360800d21003a4c80460800035080003d280d4100420e81dc0018080066500f48c806608021970036c08018080467f045ed0807a080028305a2e480b410363c050826e59c00c8080063d060f8c809c081b8bf000094803008008e1275d2c80ac08002f904e7d480080801d6300ac54801e080072700275880108c64d80006080024b00dbb480600c993c001e08521e90000f080f8080026952f04080160862bc700003c803e,
  0x30558002a0389dc0008080023b0eac44800a0804ce7022cb0807e0810583000c5480240800bcb0bfc3480082ecf6c00160cf03000ae08006f7004aac82160aafe80002bfb724052208037490016c0802e080edf700099c8032081f523000500801209d04c00240853dc0022081961b00009080240806c6501027880541faa6000060800853aae83c8060080fceb000b7c80689b65ac008a240010004c0a981800e69e8814000a08a1521000018805c057080001c0b56c8005c0801979002990805208627bf000084800608000efc4416080b0080007f080064d037181006a065f040014097bbc0046164298003e3688e4001c1ed58400840d65b40008c679c4013072f144009018533400ceaa171005144149d80038080010f01d1c8808a081c513000b1480400806d73001e9c8026080205f1238d8801e080008b080009d01b6d50016,
  0x8001e708003d7025419000c065d5000160817203001a348044362594000c08016f7003254803c080426100052c804001b4bc001e08006ad04d8b0801808008c37242c080e4131a78041008000b50179f8808a39025400340803f37006aa4808a051eb8001a080007106dfdc809041d7e4000481a944004e056130002a08101ff000aec8170168f64000408110bd0000e48090036d8c004a08008410126e080820801faf004404802418528c00b408005270da7e4804a080329904e2988010080328d072048802a080716900ba548002080079d002aa0802a325e0400b22d7bd8015e08ef4a900001c83e402710400ba66547001a2385c14002683f360000c02fdb8002e08006471fcd348002847fd800520c54fc0044080025908003fb01421d00fc081170d002f5c800c92d89c001c09249c00300802e5b01a07c802a10d1c000240338b80078,
  0xbd49800260f3c2c0016046aa0004808086ef0022508236080151725208c802208005950074a0800812e3f00094080122b00943881920800a610426e4814408727c005603f7f0001801ce20015c04928800840824b8700086081d222923c00846127bc000c08007c90343bc80540833ceb000054801402a574000c080028703585480181cd6b40022080091d071d00805c08003730139e8800c083941f0000b0802e22bcb4003208065fb0016f0800603b414001e80994800b208010c100c09c80741d74e4009a08fd76b0000188024080041b005ee0802c08014b1008df880420d2f740240022e64037e080092b003b08802408052eb02b64080220680f4003e08028bd053c008160a68cc00006082a7e1000114802a07026000180801cc9010050808c05f2e8007e0704a400e808054b3001c8c8006cb72400050080733d004a20800c,
  0x5f88600030080008b154b00809803a4500010080bd41009ab080aa01ed0c050a6a3fd8021a08004c70058bc804a04838000100800751002e208002080013d31261c800a10000438eec48806e080007102f684805208004a9005d788012cf10d400320bf540005a0f5d3400361ccf60001c0800419101b38800c080144d0070b080c675a644004412ffd400482d434c007608005d52b6ec08018081fc9900009080360800c410045e4803803a6640006037f2800040801bef019560801e08004b1a4a84c80621d5d60019c0341880026080085f69040c81c2087bd800f60cbd17b00000480d2080205110f8f88064080a247002dc0811c0865b8010e087c5b300004480241c15fc0004080618b01605c8056d397900004080262703e9588006721b0c007e0815fd7000c6080080802359005fb08100080228700651080481a61c0002a0800d7909567c808a,
  0x63e040036962b6800a2080049d01cd7c80260800f59006878800608039bb0015d4806008000950208b480180620ec00064eec60003ca60798008a557d2c001808002cf008d9480160800c5f0726d880081de8c80066080037706c16c8054193b4400240dc7d400a813cb3400422706980004080b2c30025508024641c280006080833500d3ec8012080994700a368806e0bd56290000048016adf97000300447300014193dc800b40369a001920c867404e6b09bd0000606c0dc00102fc04c005a080094d18a0b0800e0802a5500059c801c484b24002631dd5000727da704000a08000d3080061f01b5b900140800d790033d0804e08072ef016cfc80100802da103fdec801a08003a116b4a0801c0802f27090168804454d4e00058080116f003a50801e08130cf0003b480cc25d5a4007e080a939001920805a087739b0000e48006,
  0x102d18005808009c702512880662dfb7c00900824ae7000624801a08023ad0b1ff880040800d55038160801a5d154c008e080097102f4308050082171b000dd080247a0e4800060800407003cf480241fa39c000aa6dc40000e45da2400a627a7b8007a0dbc4c001002c34c0048082a99700012c812c080116307a3dc834208008ad061ba8802c082cdd100010080f408bce3d000018830008012291ea66880080441e8002408001f716b440804e3968ec002a04b0b0000408004d51033c8802c08005cf033e308028233760003c15d00800060801393031cec8038126dfc000a28b048007e0800eef37026c80aa081e99b00093880840803d430106c0809634e2cc0024080017b180e24806652be80001c08008590078a880149ed920003c08005151127d880286997f800680800b1500576881140232a001180610b004ce0800dc900758480d8,
  0xd1b740038a532b4007208046790007d8803aa9dab400740fa05400e8080289f0bbb0c8030080e8010001148020080003d06e80c80188c264c005a114f98001c01fbc0001e0523d4002a0818abb00021080500402d00240080046913f150846e0802c2f00421c803c0800f6b12bc8c8028099458b00000c80060ec220003032c280001808013870a1df0800608035bf0181bc801403c224005a2358c801140810409003c4080d60a0b6c000225f7b00016080e6c5001a348044080025708003ad00fd0d000401debc000e34f268008e0b9ba400782cf9ac009e0800be9003410802202184c010436ee3c003a03c2d000b4028668003608053ef00252c847a080033b02f8c8802c0be6d0005a10df3c020408014cb001d9c8012082d0ef000170800408007e1002538801e08001bb070bcc8006766aa000ae0979ec0026,
  0x8001390a3fbc802408001cf01671c809208007090141a0801e08001f703bf54829208000f102d48080300803e81002ee08018080000d24c3308024080505300fe88804a08002870272d4806008014b10eb58c80229d3a1000060803a2b01ffa4802a08bb619000090801408001c109e9388010041f88000e080125f0858448024022fcc002408055ed00b0fc801802629400420adc719000008801e6a3d1400060854efb0001408106679ee400f00802363004d0480a80801591176e5c80c2108800003a0800347031e9c803803cc34070e0739000018080013d01e610802e17256c004208000d30726f0803c08007db00f7f8802a08114dd001aac801e05c658000829bcd8002a4ae6dc000c0800f4d006e6c8040041bd4002428662c00900806871010dac802c6fe4dc004c0800b2d48524480e008000e90800119041ccd002e1444c8001e1c7f4c000c08476a500012c80445b0ccc0010,
  0x80832d0004a8808a0e288c0078c72ac4029a29b4b001da02ccfc0012080f38b002f08800408000b508000e903801100cc0800da37e23e880060800107026e5c80060800949919ce0801e52d3ac002c0ad6bc005a0800ce3832018805808cdab3000048802a062c04000608002e70f5898802a08006fd0c72fc80980801525006094804c08073e501278c813e0802e25047d9082460801f5103a6ec8030080023b027ad48020297a8400665396080100080003b125b68806008719800aa08069e3000c5c809a0c9e10000c08df1801c2080003d080006dca8bf500c60802717050aa8804a081241b000fbc8016080051100853880a4080020900958080060838c03000094803632b23800421856ec00760b52d80026517cdc001e08001675533908048080058119dd80802408063710003c880a20800fa1048814802a08c42001980800fd3001bd0838814f2e00018085f01d0002108056080157d08e804801c,
  0x809ef9000df481fed37968031e0829875000b14801c080009d0f0384803c0800d3f002274800c3c531c0024080113901f1dc803802a41c00460924600006b0a414002a65b5c0000c0800409004f088012080010f01770c80200c1f1610000048010080069d007314800820107c00360fcbd8001cdb1b90005c080479903eb88806a080575f01d244802c0806983005c9c801208105250006b8801c0801ea108ef508084080022d0f2aa88066082b36f0003548264080d70b006d5c80ba080f3fb0010e0829c0826b850000b880369906d4004e48742000760800115042e4c82400803e8700096c80a86f1fa4003e08012730020c88030080055d01eae880162f4a1400560801ee300505080780807e9100460080340a8108002a02b53c00240800d130bbfbc8014098807d000014801e08016070c09b8800408000e50800241018211005641233c001808000b527ebe4807e22616800340800eef001fb080d4,
  0x2aad1400188a625c022ea2b5a802b8ad33f8005a0803b5f048e5c805e0800ec300e688806008026c9008bc8800c08196ab000f0080200278c000f60a10e401c2080100f0f725080be0804205008bbc8024038d3c005003229c005a0806f8f0025b8800a08002bd8e398c800627e868001e0802e0700099c803c0801f3901064480a40800c9d00531480067db8100078593c60007008001f7010ec0800c24a758012008005030bff8880840803c6b014a6081aa0802ea306fd74815e084366f0001908396bc0a4c0048080080f00751c802a1187c0000a2bc2b4007808004fd12ba5480d403b5fc00280800b5d01c38c802c66a874002208012b906820880263045bc000c2d324400120fef600034080bfe30018788024080152926c310807e080006b1b7fd4800608017950030488036082f01b000354800e1f20e0005a7db484037c0c8eec0068,
  0x803fad0228b08004080329f003648800c08016e506b2b0800e02b844006a36fd80005a091711f00003c80447bca24017e080041900511880da08004074631fc811a08002c50d53e080640801da50127c88054201db00056080835100c47c802203e700001204c314001e18bb200030214bc0006c0801f9d04fea8800e080109d0059fc80160801039019c20801e0826b3f00057c802608005a7056998804c0800409084600807e06ad1c001e081460f00028880361e62f4005c080072711bcdc801e0800101616408800c0d6f90003c0800815243188807e674fcc039a562bd803000801d7100f558801a08008f90226fc80402154cc000e08003b90085b8805208005d176083c80080bd8ec01180529bc00380805d19000b6c80480bd13c00040800a7f004644808a080007108000ad2c755900c60806e330076d48032b498f8001608001cd645aec80080801ce114cf6c801c080077911a66c8098,
  0x80295d017f248018475cf400881ea2240054183b4c00500811f630004e480c46b3c7c001808005cb51531c80da0801777010c4880400741d8050a08072070047c4800808011f53663a480120800347009920805a0800a75002e048016b6a9c000260801837002134802a097f60003426eba80006080db6700012c804e416d90001a06e62400c628b670019024b43000b60802ccf00f89c80040802a6d001974800c080004704ebc480d20808021001e00800808005cb0487f080109fe670003610d28c002ad033b000f2155aac0042080fe03000178800a0804a8f0018fc805a0800d13026820801a0800529b6801c810004c2fc00182413ec008008649a300007c80be080f17b000300802625e20c012608018eb0080a8805e080020b025344809225e728003a0ea0840096080472900046882123c598c008a080060d7ec430801e736c340072,
  0x2ace80006081390d0000bc801802defc001607f7100086038854007c080091d43395c80fc038cac02b24670d0031e080134902ad44805414e44c00142e47c4007e080289700072880a208001335e978c8018080289f00868c806a080001708003a90b23e100266c79dc0006080095905fdf8803608089fb0070b480886be17c0074080925700035c80160811f6f004008810208096e500a53c805a081ecf70016808008234070004602bdc4002022cf54003012e8c400ba04769001360e819400b02d222401900801327001554816a15c1f0027c039ef800780805cf9029de880408c143800080805d5b01d30880227acf340024c8265c0018080240b01587c804e080e01d0033c08008795310003c080007f0ffcf8804812bfa80060024548002e080545500081c804a08298df000698804c080051701a82080600800b5d6214208062,
  0x801a21016be480020ce1f8004617ffac004808009e30060fc8044080dbb9004394800a080235901a9a0804842c210026a0800277c6cfb481a601bc50001608f5a4002c866a5c00c40800ce508a5dc8060080b58d0003fc805c01f60400060801f01002360807206a97c002e08004eb0065a0807a08be1b900008c806414a834002002092400c44459140036080023b0068d081ec4d8f680030b8cb780098081d813001718809008002ab087098801807a078002a0801ef7000a04803c085ec400100806d7f01593c802604688000720867f490000c480100933cc0020147b8400a8b0439400fa2db8f80158074588018608001c10800745008ac5009604c030001c01f3380026051334002e03a0500032058504019608032d100276080c6080c3cb000c8480320d2f7000040823af10001f8802008129fb0007488018,
  0x2c996c000a0b4bb8000218a994000c0804ac3000484801c0807d8d0018cc805608002871035f880b40fe9f00054080074b2a8d68801c080307d0892b08008081195f00260080105d636000060800c41971184805a0439e00018080037301b9308018483840005c08009e3a91ac8803c081e769000230809008030cb001690804008012bf001710809c08100a50053588072075c3c0366081ca803ce07e76400be0800dd50512d0814a04d8a400020801349000c38801c08000e564ffe080200584e00030b49580005201faac001e0800c3143d760801429e8f8005a0537ac00060804d6b0165f88004080149f0a2c308026049754001c0a68240008106a2c0042080062f060038806a080020b015d74801401cda4007c080378d0652bc801808024f7002124801408007270ad5cc80960917325000020809c34b8f8006008100f1000ed8819e080489700031c81a8,
  0x70e20c00b808f2cff000024807e08006b90036d8819208015b5002484801a0805cc900c7f080540801dc500096880107b3d6800480235c800140800dd308fe3080700261f0003c0800595213af880800800a1f133418802a08078530161a4803c172b340060080026b04526c806a080041b00c76881d00362780006080552b0006d4810807fa14000c08003470957a482700397fc00d60801b650bb278801e046a1c02b8080026501a3648012092148000c08021350479d080c6080009d017754800803e65c005a08005930800955002f8100287e4d70001e0804b65022434800c08002cf34d84480260800071040c90803c0800ef9473e48804808011150510e880600800581011218807e08022f7002e0c80600816f6900017c80540773b400060391e8006c08014711692808006ad068c0018080017b26653c802e0802c39000eb880ae40c224058e080ac7f0002d081401ed1b0017406f988004e,
  0xffdbc00183dcadc0050058b34031c48d50c02585b5a8c0086063b08004e04b6f4000a0825831000258801408006f7003f20802818d7100098080003d1a99208012080156509b794809608010bb012f70804e0806f1f0003f480402bff8c000c08001b1015804803008003b30129fc810a314ee8009a06609c00261ca138008208002e36ee164804e04fed8002c09dcd000300800293048850801c0800eb93d54f8800e080377505ec1c8034080013d00de8480361242780014082ee2b00008080240803c97036908806008276ad000488805a08086e9006be480a865cfcc007208029ab018ef08066231524014a13a71000ae080201b099364809608037df006ae884c846716800102b0878002a08008e93b0e5c800c08027b900150c800c080021d00c0cc8012049950000c08038e10315a8804ea841dc000c2a01440036080529d006c788002,
  0x8bf20d000018823c0800edb39db40811a53d70400303055840046080047f0100e0815e08215c90000dc800a0800b5101833080c6080033708004a900939d002051692c00361f220800d20a6754007e0801345000fc880de080300d00169c80100803a1f028be480240801c4b1338fc805ad7112000b008189410006408012084d7eb0002ec803608008db135b90803a08011e7040434801808017330f180c800608000250d0200c0540804ecd00064880300b8278001e0810bbb000a44804e08003b30122a0808c041438016c08005d1003990803605da2c025808032b30006b4829608002e70fba6880cc5225500018080157f012b208004b88978013e1d1c6c003e0800be92ada60804808083dd000df0804c2a38e80012080077302a0fc803c09e67c0054077874001e08046030021a880447f6b10004e08023c50023ec8040080ed9500033c802a0873bb500018080385ba590008208ed55100003c80a8,
  0x81a25d0016e08038427ff0007e0b3c5400302733c401ea0808fb900354080d802dc9000e492107800440801ea10a6540803c5aec6800120805a0100935c802808001c1026f7c802c157a3c002a121c280024081acef000460801c08002838682188074084da23000040808a0823fc50000ac8066080045507dea080c408003370080e8806eb726a4003408005d503894c80440801f7b00481c801e5a8cf000184528a00004080258101cd5880740daf3000428dbecc01420800e1d03b1a8800244476c001808040df0344fc8036080854b00074880dc0800089080031d01f9b1014c080801d00ac1880469acee4008602a320001608000470e0c7c805c90a564015002098c001608040b7000e1080620833c0b00005c807003cbf40170080d67b00072480901ecba4008208002f9006b88802a08039eb056b5c804202a3f0005008002b33e6e3080940800dfd0107888078,
  0x8005111a2ec08044083d0ab000128804c33f960006807bf10002a08022e5000d4c800a2b2e58000606fc0c000e2fdec0001e0fd5f400820b58000014afe7e8009c080013d040e208040084a37d000120801408ad480006130b8c0046080274d001860809601f89c01260800097046db881b605ff94036816e46c003c3075ec001c305db4001a1728380024080095f019e80804201acfc00be080001319a28081860e6c1c001208010b1004410801a080275f01f2dc8036080364d0029b080de0acb34003a0801a6b116b80802c08002e3006008803418da40005a081406f00087c80380b6cec00180800a210290e4807210ca3800180808a85000568804e0802f7d0009c480963dd290006420a37800e008011fb006728802e0802e250091148162d20228004208000170bd024800e08003fb0e928880d80800af30084f8801c,
  0x798b94003232cf6000280801fe100ff9080200800713030cd080be077c9400141c9e64004c080029508b34480080fc4940036a52b180024c3571000240804963000e08800455fe00004867e03000e617b36c0084027374000685e110002808003290680408084172a280008080110b02d1a8804608002394ce1ec80ea347c880038080188500117880d601be9400aa25f94801f6081e76300024c807208000c71f4148800e0801db306d03c814a612fe803280503e8000e0806bdb0009448004080072701c77c8006080259d007098805408083290025b0801e4e4284007a08001af08005fb0192810004080122b1de4e8800e080092f002a34800c080a3e50029cc8004051e1c009208000c7080014b03419901c2080019900f8d48142080152500c63080bc55827800900813f99001ef8803001f828007008006fd004668801a0806c7300a03c800a03c0f00018,
  0x80075530ef8880e60805b25006e74806418dac4012808000e501ef9482800802b5501506c806803f6640070180000d08000b514706d003608c196d0000a8801208009250034148026080047f00b01880c0045c580012084bddb00008c801208000c10625d08016080783d01002c801408001333a3b94803466441c001e08019cf0102188174518af002886a5fc00092028cfc002a56e528005803a998003e02c3e400b8080032908006d9004795012008cf07d000024804e080010719aaf08068c515800054118fe800661e224c003402febc00020d14a000729b782c000c02248400489d72b4006c080023b08007cf00800d019e08064c700710080d8208cd000301c8230005e0825dcf00059480068847480066a83b940008030a6400160800e71602ca0800e1ce974003c05e70c018a02a2b80060080011503f19884d4080059f08007bb002fd10066,
  0xc111f401ea083e70d0000d881b20a93040040080058f0126fc801a080457f00f070800c08000f1080013d022da90022081d15b00008480b0080018501250c801c039504004a08016cf00597880460800b2d12720c80120801675072588800c08007730a0800814c08031a9003998822639012c00e4b913b40030022ac40032069d70002808000b503a5c08014d0df68000a0835ac700012c80309e298c00665a39a8011c080094f0778a0816601dacc006e0824f0700006880702c554800321df9cc0006ce06a800b403fac002a00800493b59300810208000df0295cc8028080766f0004ec800e0807d090132b0801e080786d000304801c08019a901a1cc803c080019100c3848012080051716e180803c0849ef5000348801e08000952fcc048032080b119002918803408031c70132008024558288008c08002690f8fe0805a43cd54005e08005fb0977d080020559e4025208001a30752988190,
  0x803ed700d24c800a080019116a2e0803c1e175803fc4c27b00006080062b88eccc805a080310004a080074b4826cc800606391000100802cb300777080a408000ad0255e8809c037f1000300818c35000970801e0aa7dc0066054a78001008005a7871c988008080b647000ec880401b9498010e96dd9400b6080089b0251f08108080050301be80803407717800c84244d8008a08374030007fc8216157a7802dc081ff2b000890801c08003ad9e764880140811a130004908012080378d0440fc808208024f7001518805c080042500f3b0801c080006b072a38805a08698e700003c803208000950ee700800c5d5c980010909a68001e08cc34002a080246701df8881200802f2901e018801ec78144006804ab1c01ea080017f0436c880c608d258300003c800e05329000d808001a50646408064993b58002608033cb00952c828c080faed001dc48014080af4300b6bc8018,
  0x8022310090a880540806f850141c08054058a88002a0410c4004a08060f500059080222dfef40008084134005ace9cf8003a5aca2c005a08008590f84008014113048009c094d0df0000208076080152906bebc802a080a6510089a080565b4c6c0046c38a480002080018d080031d00bf85006481a29c000c1c9974005401d97c002a4512a8003e08f15170000348094080137b027aec806e081466b0000c886ac06903000560801ce10007c4800a0303f000260800e2f0e9614805808ab48b00003c8012080259f008490805408004a31053a8800608003291ae2b480360290d000020881355000044808a080758b01c798801e080892300deac809405849400620ecc50004c0803d8501ec48804e085fbd50000fc804408053b900f7e4803c0804fcf00141480cc30a52c0064081b4a300069c801a0800c7701a798832408006d9306e60817808009770e3a30803c6048480002,
  0x2ffe50001e038814002a0803bf50003c0800c0334f8006e67bf2c0064083ab8500005480baca7c10000e028aa400300802e9d000d34801608087dd0001c8800608000670800089027e4d009604dc700006b2467c001a0800f4f0014f080221e780c0140088bf5d00001c82b802950400c0b95984051c0bf02c003c2384bc002808001334610f480020801b91033868800a08022e5010ddc804e08064f90053e8804e0800d4f508134800e0800089020590802a06772c005e3b0dc000180801da5004110803c0a10e8001208011a501c67480360826009000e288012080006d080008304121500623f53e0001c024198002c4d4e3000520816cc70001ec80b01a2bec012a08004ff075c18802a08000c501a8ec802a080010700fab0803008001eb29c610808c080d0cd0004d880827a1354000e08006fb0082d88096080bd6b005d04805a080013d0a00d884c22adf840016,
  0x819b7d00017c800a0b812800780800f5b0fd098801208003fd0094a480203ceca40052d902000078080e22d005610802408003ad7fba688036080100f01743c806e0b4e800198088153b000050802808001f384e400800e0801127002194809608136db000368805e0800335071154810405563405460800dbd005368802808000a3505a58801e0800c07001c2c80424a96b8002408000599c18f0801e1415f4002a0802b97096180803c0800b6f02afd8801208168cb00012c8012035640003c080cc410011b88002095fe6500001480944bf6b4000e080235308ef0080240b40171000008803601df8c00880990b2500000c809808000df0f48bc80160830ed7000420805008004190055c08034c0259800420800443018024803e080e377000c3880f0080bd5f0052788048080a2b3007538859208002655737448054082dc4003c240d8c004e080119b4a48e8800808003cb2da3e8803c99d400005406b6d80004,
  0x8008f902f4ec80423a2b30001c02de58050c08005950d9100800a08000530cbfdc80180802a1300075c80d460e794001c08001df01c38c8056080003d08003290441d10046080014b3a5e7c807e2800005bfc418802604e0740034059a9c003208003c7006b30801e0800d8b333fc4801208035bf0093b0802e080dde90001bc800e4b9b68002e0d860c00500845e9f0003048082080452b00073880e41000017d8bcd0803201d42c0030080bfa100161c80b808936130000248026a39af0006403718800623b789c0046656328005435d2d000082281a000c621d70c005207257000560800b6f01aaac83ac59bbfc00500d7e34023401bbb4003c0809b630089cc804c0804ac3041394800c5df78c008c90077c00ac080028707866c801a08009f52cd578806a0802fb3004bfc800608026c3006b5880864aa944003006e4ac003c08bd51100004c80e4,
  0x8008f51a86e08050a6490000760805a40008080035900a1cc801e088b08002808005090ed918800808681a100005880340800e590f2d00806e08008e1001e8c80820801511066c6084620f46a401aa08003df12c67881ee67129c001210e0c800360802a6b0014fc805e080064d009d20803829b570004651c4ec008c0bd644001c02430c002a080018507a7c0804a1167a40054203d4c0012080015b0eb960800a0800853a552bc8026081c9d9000b8080040637c800020803661003acc8042080011501531080667e5e2400ee3405a8022a0800b471e384481ea08007bb15af20809c080240500bb08814008017f50c9ec88070080097103655880140788e0004608001af0800647010e25000c03a71c001a08001cf05886880821f61ac015608001e701339880140373d000480ce060004e080c6b90002ec801c08007cd0040ec80a801af6400024521f80012,
  0x2654c800844563b001ea0801acf04d8ec81041c7aec00cc08023a700677c80d208001a308001cf00fab901b008083ff004d08801c0800c830081c080540800c61094968800c2a69000092080011503288480e86f3bac00b40800577002bec8006080005908000b50390190048080096b03202880080fb548005426ef90001c0800089080008b1a77c90012080026b025944801853d6540092080e3830045a08054080007f093958813e97fbbc00d208d8d8001608002650c0414821c0805723009324800c0801de1064b24800e078040000c1a8da8005e3ffb34003c08001f7008cc480306b768403b60802c23088148819c080195124cdb0804a0840b830000c48036099bd7b000010801c1cae08001208008c30555e4802031b44c00227e51f00054626298015e0fd06c00b4080063d1dbcf480961fb458000c0800c95013600801612fa7400300800ae71d568c808408045c7020eec8066,
  0x801b05001494821e059eb8016c08004456917a0808c0808321001df8801808031670012c88030081082f002008804e081a357000434801608001f705fcd0806c24d068000e08002a501d40483780e62e4000c08042230005748016080044f046d28809e04f3b4007e08006650379d080240969c8002408007cf00b5408030080079d002ce080dc01f1e8000c080031d08003a9009331000c080cb3500100880420807c37004d4c802a0448e0003c296e68006608001bb080028d030dbd045c26b37400320800e71008ec0803c08008230108e8800a01a97c003e0800be10217788064023cd001880800ac100646080b208307df0001a4813a080121f059e88802408000610422c0803a0548f4009606f420007412992800040800565011d30803c0800c5b021888802433a2f00024843e88001408005f3015680800a3381b4000e0f4f9000181cad2000060bac440024080a9870001f4802a,
  0x69dbb8003a080027700864c802c08002dd011654809008056b10077cc802448503c005a092e73b00002080301c8d00004608657a3000024803c0de3cc0006080050b0034b080980b554004140805dd700323880640800a49003ff0801a01df74005e080f0bb0002a080ea09e247100000c804a0800ed500e188802862323800240807057000ae080202094a0001608020510bc16c800257a270002416f91800ae080032908005cf0060c5005823241c01f4084e4b500005c804e080061f0ef9988004081e1af000ed080080800139544180801c0800d8d06f978808a08002d7006ad4808408014a10017ac800e081c7cf000bb080600826405000f5080d608011a700b21480f8080ce2f0007fc824c03dc34005805531401320807051000318801adbfb8c00a001abbc00143f005c004e0959b5d00001080420800bcb099d9480580800b8d013d7c80300800259a13cf480086b10ec00160800e174aa6008066,
  0x80455300055880ea0801dc5000ad481a402543400aa082559d0001a880340800b93005eb080540e164800320bd26c0042704fe0002a082640700022c801c0803e330016bc804a03fc800120080bd590001c080280800925001cb0802a0800101011ed480440835ff500031c805a0800655002d20806a0800ce5034be4803e0802d3b002350804008090df002d9080240801afb000f78820c080041b9e04b080ee088c7401280800f4705965c8052080003b080011b38496100800870e530000208072080b4670009bc801c0835b4f0001a481f4080b327003c6480e80801945004e9c811408004a36a36bc80026ed520001c0800cbb057b28807e1152e400083a50f4004c0800101177c9c807401b6940018400694000a09376800720828ecb0004448084081a11f001f448032047a0800ea2c95cc00040800cb308ca9c80ec08006f7101ce481241dcf0400e4616c74001a0807dd50010f080a80d9040003c,
  0x78b040044288d3c0046a13e08005c08039af0005f08012080169300142c803c2b99640010080c1c30003248036023f88002a08004271aaaa4802608000670481a8802e0806d99000a2c8054080084163d01482841e1064039a0939e01000018801e2bad8400422f9a18001e09a0ec000202f048000679f1d40016080003b31e93080b405d9a8003e0801f0d00081480be0a641000d208001d300999c81b813cad4002a2e89880018222ea8005a6f817c00d208033fd000b20800a26a684002008000c506502c805e07e750006008001a3080029302f2b100660802cb70117fc80080801d39001f7c8012081a0a5000530804670503c0078080092300ce9480c82ba224016c0803413010a1c801a0802d9d001ad8800621acf4008a18a91800580828cc90007f883d408000a7019f008036446774002207ef30001e08080ff0017648006,
  0x8007cf003f6c805008047e1007fdc807208df19300002080f6094934003a080013d024a808044080a6cd00228880700800f4d003a0882b4080cb630002f0809a872cac00427994b800140343100040080089b00bd90800e0805873006a84803a08002ab6534c0821e03ceb4028c08485a100020480a809756c100000c8038080e53700109c80600800595003f04813208003fb00c3c8800c09b0b0000c08070cf003dd8802253e0ec00423cfd50000808b8a030000808058080083f01f59080500803d1f01121080581eee8001d0080510b0023208028789270001e0a7acc001e08000e363e0288056080211304501480280800ae7003c0c802a18ac6800c00800f9500163880b60852b4900034484e627bfb000cc1234880064080017f01a7f0803008008717c83f0804a02c75c004c08033b90006cc800208067e50003e0804c309fd800180802c9f000648801a01f9cc001011a2940024,
  0x8093010014cc80400800fbb1a6fac80203e62b400520bd2a00098080022d080035f01151100060800a612219ec800a0800097099cf080d4080504700860880100816ed9000468804255c914003808112250002bc80041603a40032080193101a0a88144020360003644b51400c61be978022612c744032a12e6e8004a0812ef50026bc81120804429001110802a080050b24ad4c80360803a5b04e7b080120809aeb00027c804e08000950b2c50804a23900c005801cb6c00480800b11003c9c801a080768500e8a880ca0da67c005008158c3000b6c8028566acc0032049be0003c2ad378002408015b50a4ae08006085bf3300002c806c17c6fc01a4c5d2cc0258081bc710005e480be084348019808081af00061880140800bc301793080821c7ab4000236dda800285a8298001208007db0fc2c480364d18e8002c0803ba701a4d0801614a12c0090,
  0x804a57001c38801a04585c00840651440016080227f020b5080982539c0001e08045d9000db4801c0453840048080299b0bf7b4808a2f18580002080026508003e501abfd000408d30c009808095cf01133c803608000b308d5008036080107304c2a480f05d3f3400ac08002c504de2c8180038a0c022a246cf800460b676c001801c5cc001a647db8002a0803533040c7c80e4082e21d0000a48078080594b00038c823e08017cb21885081280805d7902884080280a87b0002a0c62640032080ceed0004888016080210d050f4c800202f2780010080062f004d58801801ef1800900802f4b002388807408005bf070a908060087af0b00005080ea01e90402ca08014b714e748811a0800713003f34803608003f5897148802802c3b8003607b72c004808bd3fb00003c802a080075500c408801e08001f700897c80127b5598006c100006b0f8a30812c7f9998001a,
  0x8011f50050b4801c0847d4008608045050021f8802a1cda5c00066f4e88004e0355b4000406ec4c00a819d994003e01b4280048081231f000158801c0805ca700ca50800c0800a8b1e7098802c0803be10022a0800c0802a01010ce880b80800b3f53f6b8804e08008410020dc800208007133aa738842a09126c00a4080dda10004e4802e335040020608018ad005ad48192793b5000120863f8b00005c803408002f52157b48020080033d05c8ac803c0800a49008f3c8028081174f002a0c801e08b3e310000c0801208d57c009e03aae0002e080008b5502b480320815119000160801e0810aa50001dc8022080014b1fa6a080180a9410001e03bff4001e022a5800de08000c105438480060d8450002a08013bb0abfe4812221b5b8004c01a1000024080206300e29882063838b401961c39800180080065b194b80802a0800b0300360c81504f71e4011a,
  0xee61c00182371240034023d0c00020822e17000f8880ba032674004208001990b1a0080220210e400ae0800337012f608012083a8e90002948008081cf150001ac802a08983cb000028801608009551b560481400812faf0000bc809c09ca34013001b21c03cc100002b6e5a04825e0800853017ac0800e0301b4000603d888001808000b3021ff880043005a0000c080032b08f5988014080463300c3a080d208002930f08d4800a08043af00cfa88044ae84a0004806ed70000c0d6018002802f3b800600806d0f0007688002088cac005223940000920807b1d0073848088081a6d700009c80320802225009c08802401f72000300804f91006dc081d8bc5890016245c0fc00320803ffd000b988006188404002a080048b008ee880d0461bf802000aae180208083565f0000a8802a0809a9d00621c80ae8e30f8003c08008bd004b908002,
  0x5defbc002826d0cc004ebc5ce00014080388f0004b8802202fdfc00145d8b7c001e08003a91b1db08028080db550006c0805c080010707df688036057dfc004208022a3003bc8809408ad7cb000090811424ab18004208005090f8eec8032082dd1500016084724b135c0032080b657001c8882e60d8ccc00f805f45c003a081d3db0017e8800e13a00c006408001af008ff4801e229de8005408007570397e0802a082c20f0000b4803235f4f8000c28ce70004e08698400460803ebf0070f8802608094c30006ec802e080022d0123008008083212f00007080420808f1d00899c800408004b1006804800203f76000dc0807fb5009af8818208188410001cc80ca0803607002190801a0803c29015d54808842f90c02d01ca6ac00602d7b0c002604e2e000840662d80076080f5c900060c81bc08002ef67f53c803e0800d3d0023f8802e08009d901dde480a4,
  0x17f66401920800e9b00ee98813408540001860800f07002a74805e088c71d0000a880a8161c28004a0803703000fd4807e0802753027358801c0804a1d004f20802a13fca40030080894d0001bc8090080014b1bcd5c803c08001f7080032b00a345000c50a24c005008002f504fd14801c0800cf7003a8c811008106af00318481480800bb91c0f8c804211541000ce0bfb24002e0804f87012d68800801d8480010454128000836f1b800d894d9a8001e0800d2b1669dc8054080a7230002a480840802209007f7c8010080004708001bb1de14d401e08001b708003f501068100145322580028080fa6d000168805a5931fc005a0d7820002a88a03400d2080036d0b7a38807a0800aa9b78ca481c2086738500007081f8080003b1333c080220a3c1af00000c806cb01ef400da0c1d50017e52899c00aa080018d1a8e2081660800b7b001ca480b6083fa99000208803a09cea1500000c80babc3100001a,
  0x804ed1000750804a080a1530054a4800a098244700001880060d73c4002c080b86700020c801c08008c37631948030080930b00068480020800d550a7468801e08004cf00314c800a0804db301d448801408010c9004330802808000bf080023b08f341003608a0db9000054806e7de37800600811081000a28805a0bd4ac011a0d2dd0007e02df94018008001cf080023b00c0f5001e57fa88001603f0e400301372ec00fc4f42740012030f3000b00802e03004a308006089427100004c85680313d40054d42adc00060800175019f808032034c0c001808007b52cc794800a024678009632d38400480804f25009294801e043b60000e08a0e3500004c807c5ebf84004417230c003a08016d917a210805a0800d8d0c81fc80563a8fb000a04c3d700026080050b006f74816808134bf001f248016058968002c025eb0000c0580e800640800509a326908012,
  0x8002590626b880360a0d94002a8e8f7800320804a5701d09c801808030950074ec801039330c0026080022300d0d880060bfeb8d000004800605b4000072407e840126179b90002e09d81b300000c804a080457d0187608420080a70f0007a0801008006f1009d8080200e69c000600816897002780802e08000d3cce94c804a08009430081708010a50bd00038080063d0037008066080434f0059d4801c087a4050000b4817a02575801e008c08800202c6b18008e08355b500035480d2108d98006e08001f701528c802e711b1000206b08f0005e22e3e400360b62f8001e24fb64006608000650bb620835008004191850008024078c880022094704000e0800d0f010598801e080db1100127c807e0822b1f0000e08048080ca8d000550805408db98008203c33c00d8080a26b00056480de080017510264881500801f7502c388825a4618c4003a,
  0x65b92800480800d8b311f78801602ddec003008637c100003c80020800b290dc838801208000590b0644800a08002ef005be080020cc92c002e0800b9303c9c080846fc04800840807b4f000ed082f01a5ff0001e2d1d0c005407be14007c084fe6d00005481ecbdb5d4010808000ad2f0154807419ceac007c0717e401c8081549300048c80380809f230033a4800a466ab800145efd30001c8147e8000208028130019b4801e022948000a08022db000d5c809837007c00462770f800020d8b9c007e080026b27f30880b408027d10044c0801e6caf840016080004707c36880600801591107e98802a1815b400446b6dac00248bc8d40102082cc570003d083ca08005290062dc810208001af02aaf880e60800e6b002d14801e49c1900030094b2d100001080ba01c9c4005e5a8dc0021c080035fc1fed880cc080c8cf001650800c,
  0x91bee0003008001992501c0819c16084801020855d1d0000b480d402e47401cc08014bd0e1aec801e0803dcf05e9688188029ed800dc18174000aa0970e40006081228d000320801208009070915a4801e08009c7001d80801652be94001208000c7073bf0806608001bb90f27c81680528b4008008001191af2e480cc08c010d00003481560a90f00018080563f000920804608075d9000414803e08002c5ca424880b208006cd002eec802a080006b04dee0801208002b30056dc8060814ddc00080807c730020148016052a400008080095903fc10804c08002930134288128036098056e080c731000144803027bd6c001e08b61df00003080260802f5100166c80460802291019a2880c62ac7140048088576f00003c8018082c5a300063c80180801a2300219c80d2081849f0002e8805662a44c006a0802cb7007f08801408003fb003a7080a80bbba00022080078b002d8480020825d39000c388090,
  0x81cc790010f4803c0fed1c001e1a97f8008a08205ab000184807c0a781d700000c8002022a78000a080025911982c8014b519240024080018d018704800a0800aab6a4550800802d62000602844e00024080144d10191880780802da9007828802a093af40048080e1ef004aa4804c08000c51e58d4817092888c01f6080035b017ca0802609a2d4054a080003b080060707d101005c080025102b148803008004d506762880524f2eac0014134b64000a0829c0f0006a88018080020908002f500aea9000208000df091ba48078080749b002bac80480756f4001c4b7cec003c044034002c0802681039d7c807655a220002a01bc3c001213df880044046d2000660801e49000f0480160806751001578804e08027b300234c8008088004000a380928001e0a440c006e0816d53000cd0801c0973c2d00001880200581d8002a097532d00001c809c045fdc0036,
  0x800a7b00b2fc802a0800a7f01b14080340327d800500805d950073188030056e480066080006d06bdc4802208011d7018348801a0805897000cf48024037424001e080986b0004108036080144500cb9c805e0f9408003e2e318c009417c274006008011c30010d4802404f164004408006df00976c8358080013d01eeac80420ab18000c03ed30000c8a1e810003a2e8114023008001f30107fc805a96bf6800480802cff031ca880841042f000960800fe9034694804c02bf5c003c080235302f904803e0d2238001e08312c00e2082f380042080044f31f0a480783fccfc00120801a2d002a00801e0802905003bac801a08001eb08002d700ab11000a08002f9064374813822581c01ca05c48804d809ab480168080116f0a540880066152940006080d513002b2080620828d630000ac800629611000283455400018082fd2f0000908002,
  0x24abc00200800167016cfc80180b695c005e0f79b0002609c9140078080229f003124806c1344f400d23b208802fe0a7c1c01c2083415100082880b408086210001b08008037100004208004eb0fcbbc803c0803e0f00823480480c400400840ebcc400a60808bd5006d20801a08002411df234800608008f90019a080ca0801bbf006a74800c98c6f40038081484001c46176c00423551e800080800d13001ca88028d60908001a2e9214008e080293f00a1b88102228cfc001408008cb001b2c828608010c90082e080320802a5f06bd0480ba2e30d800120815bab0000c48022030ae0001208004a90331448014082425f0006a4800c107edc003c0421b400d20c66a0006c080109d00b6a880481cc01803dc0800029080017506cfc1006c0846d230000488024080052911df60803c0c0b280024095a6000d21537a40014,
  0x802a9702c834800c0800d1f001b4c80060800b5d30b9c0800c100003b706c48800c7b9730000607270400220800fb3171b4080680808639002110802a080051100607c82620804e8b00d45886cc08000250bcac080480768f0001a1297ac00180802173025f3c800608086c3000bc0800a07e7a400200800cb3022a2480180364dc000408084250007ec804a080b795000260802e0807255000204805408006ad236c7c800802989c001608000951993208002089e0870000c48006046eb0000c0814033001238801608026ad0067a4800608009eb164b80805c080427300e8d880120294640012080665b00218080ae08003591f9c0c811a08011830aaa70817836e7000450080363b025c20816e09674400a808043cf01fe8480f2637130001801fca000061452bc005e0800d4f229968803c08039ef00d560801408002f9101248801c08001f7087480803e3af5c4004e080085300bc38801208002c509de048034,
  0x3ade7000e8080017f4c266080fe0862a970000ac805846c074003c07d82c002408000d30b7bac80840800f25053304800c080059519ca04805a080026500e5e080c80800199080023b01a47100282227800038080059f00d630806068f3b002ca03754c009008128e30015c480640800e0900405c80480838f8900008480361c1fe8005c195be00058080dcd300015080de080279b004704800c0b35d40050047bb4004c0800ec31b12cc8024080033d008bbc809e08002571995a0806c08019c700a89881260803f0d0008448096aee29000d00800b150129f080b608007d30046fc821a02b2900012091143100003c8014086805d0001f481060818e4b001b48819a2f3fcc0034080007f19235480080cbf8c002a08000fb08001bb03a2b9002434eb30002808000bf080018505046100b40800805009fd8809608003b34b6dec8054359484008a026df000300802f8100b6d080484710600012080ae8f00021c814c,
  0x834ac9000240801804ebd0002418a87800f008b8780002080bc3b002684801608013c30024d8803c0800065035c40800cc957d8008a5d99b4001a080feb3002de080460801139000f0c8018080141b012ef4804e0facf800aa080332f0087dc803a0802803005f408072080803f004ddc811608064f7022d3080460802735016044800e84dbf800a8082835d0009b8809c09e3800124dab038007a080055101a3e4801c080006526370c805408001394b2d84802c41850400820800101b7931881d67566d40156082481d000410815633b0ec000c0664c40004618fe4002a5a0e10000c021258000808003b91a268880ae08028f7000d6c804015849c000c08009350d9bfc800c08005db0042e4802a0803463006588808a089849b00005480261cdd8800ee0800bb767ef84801e08004bd04959082360812be30004cc80be081756d00013880062a07ec0062563f4800b4,
  0x8081bb00135080241d8c08000e08000f102d0bc80040e1174001e071568001a35a9a4002a6919a00018080aea70012b0807c0802bfd0086588006057f0c00247c3bfc003208027c10224c08012260e7c003624c5b001d201ee3401565960a0023008021e911f800804e0861a6b0000f4800a07a250001e095278b000024808c3bf0cc012412f00c00e4029c94000e0800c0b007cd080600804c4b00c650801e1425f400a017874c004aaf3f0000528bfd04002c08060ad000364803611e08800120812bbd001004801209631b9000010803c0804c610338a88070080061f018df880660800a7f0054548042451b48003208610ed00002c8060080268f01244c80a8080015b49086480285da08c0084080094d014b44800e0800ac100b24080821820dc009208005ab009638828e08854e300007c81fe6e6c8000840802755006298801c,
  0x8021c10007c082ce080062f01d5bc80b0080002b0be04c803c085e63d000044808e0428100032081fe59000dac800439b2a400240a81ec00122ba3280018083b9ad0003a8806208049370155a4806604163803dc825d2000503244c00012041d8c000408007bb00e4b4803e1769680244027930001e087ecbf0000fc801e080107901d77882840dd290005e080018d080048102c10d0020cbd7dc00040d349400b608001fd1b58a080120800e273c30c4800408475c00122935b0005c080be6f009908802a1007e4009a10000135285d0800208006cd10714c800408097d900105c804e0811fa50002e8801e0c71c4018e080003d080067f03d13100e43e9c6802340802a730058608028080832100e67080120800b1500fa14802615e020005208000f131f9d480f008021a1044a8480d488664c030cabfb840184080020917235c8012082b469000270802a08003b903404480c6,
  0x69553401da08293d10000b880240805e2d007600801808c0300010080058f1f0cb080363110c400380347cc01c846eb5c0054080003551095c8250080f2a7002274803c0800b5d0986ac802abfbef0004408008bd172348802808242b900106880360815ad500087c80320800ab590aa18801c0d95f000080800cf169a640807c08000c70289988128080cf9d00011881d44f1770000a08062d7000e64806008fd669000054802c0813d1d000b1480e20807d59001f20807e01cb9c000c0801aa70008f4801e08002930150f0805c0ab118000438f790001e0803d97005e14800c080019103681c801208024cd002b68803202944c00a60801583001188816408000a3080038f02de6102d4c846d800120801c3300132c8002080919d000d10803006b390001c05881800308fa168001801d688003008004550bca48800852c37800040bf790001e0802a8901effc8032080444b012d708048,
  0x8015830035d4806611c4280456762274004e9e6ba00028082afd10000f081da080032b02577c81a09e4b0c001203111800462d4ee4005a0f19380018094db11000018805c081267100011080240802b6d023bb8801e6c361c005e0801ddb04d2508018a04fa0002a08000df0800133050605000c05cafc00320836cd30001f080a80800c2f235a0080160800fa3034a7c802401b2ac0032cf83a8008208003b3007ac4802408024dd000fe481ee35a8000178080207701f6b0823408024b5020298803e0222a401ba0914ca3000018809c446280003e08005290097cc802208016ed0009c0808c08016b5055b28800a67f884002caf2efc000a0800b7b04dad88006b8c34400080800e9b00173c8058080576d0010a48036146670005008141a30010d0801e767d74004e080094f045298802e457ddc00320fa37800be6edd5c003e08075070080c082e2,
  0x9282a9000018844c0802f51018e3081aa08001a3011a64801025bc2400320800fd100fe08801e0800b47b706d4805408157870000c4800a080015b00c180800e08006d901ac2c8012080142f002bc0801208006f10050a480180802467020dc4800a8ec1b8000808108c7000488807622463400201d38b400344e1224009c61f734003c08099fb00071480a2080289f09c540802008005e702d100800c08004bd08765880400804831000468802a0808675000294805008590930001cc803c080022d18860c807603b850002c08004930796b881180800071027be880f008042e30006d882b20800f670e2efc812e0801093005a58805808536350002e8815c0801505029b8081b207eb9c00282fea4c000e080396b026bf0803c03861800780803eef000e4880040808cb1003cc08048080025f23e8f08054080b5af000648801408001b709dea0802e01e7ec0074080187d04e584804647e5f0002601c39c000c0808ad100c4f4803c,
  0x80062b015d74802c08009ef02bd84800411816400140803eb9000ed4802e184c080038080028d1773e880400800511013b48805608000890aba7c804614ea10003c100025900d18880181f5f48001aa5f1540012080b051000cb080040803455076b4880620803491001a2c80183866b400120810765000250801e18d3fc00064c59580066d263ec0040086316d00018c8062049478000604e31c004208027e300086880060800859023d3481ea080018d0117d881e81913f8053408018df0d8590801ed38bb4002201d4f0002cda94e8000a08059bd000cb48056cc5228000416cb30000e0945a4002802562c00120fe6a00008360fd0001002a150001206c5c4008c080247d03acac806c08002951140048054097a49300001c807c232494002a08003e5003a988030147d38017402e0e00120037c2001bc,
  0x17cd00004e08001f3012d2c80540802f2900c30c8030082f91700011480120800269607368800e0804025005144806404bc0c006008008ef00882c802a08009c7019ec0806002838000786e58900078081f2bf001260805a7cb3e4000616aa60000e0213ec00060800fad0086a88040081b145000f48806e0801ad7016564802eb42400005408016c3030468802c5dcd00008808015f7125af0801a0801c7300559c801e095f80000608006412be4548018d53c4c000408019ed012abc802a7a83980048367e480012080beb100021c803c0802e57007e548096081235b0000f0804a08001af08005bf0159bd00280807f630004a4802403861c008430713400e69e4fb000108f8dd000de08051c100f8ac824c2f7c9c005c080011baed954801e3dae78002a0476a4002a02db80002e023064002c07e4ac02440691ec01da08005fb24aa70820a,
  0x8006a1118998801e038b5c001e080421f003bd0800654eea40090080540d00081c80320802287054680801001a2e000b403190800ea3361bc003c08023630010d4802a0f62e8000e2dd15c00042770bc005a080008b01e180805c08056330346e8803404bde00242080354001e580de0001803d9700022b55744002c0823b3f000764806a0800fd1278a0082c6735db40024030f64001838728400040804339003a4480140b2dfc010208002c52b6ad88048021c9800641b58b000a8081e1ab0001e0801208037a90042fc805a4a2c68006e080019901f0e480360a850000640809283008928806c100002b0e1d20803e05b90400160200b80024080085d02b6b0802c0802e85008918802e28000038fe18480a4043834017a08003a93dc7808186c846a4036cc4cc7c007e0992d27000020804e01c9640082,
  0x1dbd0000608002ab3c6cd4805402b57c001c65a0e40078080398b000d4480aa08035c301f1e0805804ddf000320801369009934804608006170099c080fe080154100812c80d014d474001e080003b080017f1f3729002608042c500150480f4080248501a6c48012036270003c08007791be5c8803c0cee2005c40362580024080058114349080120821db70009e480084f9534008208024af004a888044080b9dd0034f0805a01c1d400420eef78006001b2380072080090501d80480040800101080011b01b27d00320acfd8005408024f508d260801208008ad094124801608000df24f930800c08017b901f6c8805a1a66c400c80f5264004c0802cef02d7bc804404a42c00660804c67004fd88064869ac0005c1125b801b6080002508000b594fdcd00720801a891615d8821c01d90001440889580090080323500bd5881a2080016f052bfc808c0801b23001acc802201e2b80018,
  0x817fd10023b8822a6df1440004080013d6b23a4803008a2640036080035506ec40801e0827ac30005ac804208001d301ef00805008050770375a08054080027700a6d8800608003139f73c4802a852d880006080eea30002cc80409a6d1c0032273748003c7d3fb0002a20700401a20800f0b2068f880f80800db709b7088058047bc805960800239080026904bea5000a03d038002c0800a75416560803c0ed7a8001c0800727054ab0809608000fb080015103af5d000c0807a1b0002048030270114009808006170030f48048028ebc00180e553400042745b400aa0831fbd00008080280800053080030505a9f1007ea56954002a0807bf1018420800e08050d5000a5480180801345002434804c08003a90bae7c8092080099b0024b88046080229d001374840a026d8800be08089ef00fe9480424fb618006e08079cd016774801e08069d30015e0803008111290004c080420d7a44008878cc9c000e,
  0x257d18012c0800a4900336080480801f9705a0f0805008001e7173db0800c0806f4d010b88805a59eedc000c089345b00002c801e081c3610002f0811810962000540806467014bf880c814e3b800f00804ee90398d880360806c2b009ddc81e60930b53000010805201ce6c00c60800acf00a3e0802a5944bc00ea080019101864880da0259c4004841f8cc00a00803dab00444c80380805345006d9c80160891d35000048808a08011e7000ce4805a08001071ac7f08054081e03b000378806e080003b0b29dc806408096650028ec800e082146f0003288034080004f595b00801e9beac40116080315d000fe8800645ab1c007e0802cdb024590803408010e7008bc880420801efd01139480ba08004e10f2e5080421f52ac00660800185019c2080d2080bc1d0002f48110054e3c01d2080016702992881d60364ac00842c60bc006c0801655000d0c807640c200000c0800bb900601880660800301062e8c811a,
  0x4cd580005604b10c017808087770033fc800608002a108005b3008e0900024b3f64001608095f9000c7880440809ba70009e0803a10872c004808021f1016cd4802608006fb0032f08022044c94001e38d87000300803f410209d080320801a3511b3b48516071c2002a6080247f119b0c803008001b75759a4801608000ef077ec88008448a68001c080f835001740802a08002510137f48012082caad0002b8800e02d4b400240803871004c9c80340801499003cb48030080247d024fe4803c09cb04000608064210003d880241f941000300805617001e9080ce0cbf95900000480d0a7f604007853070c001a08003b320d9d0800a0800d2b007e6c8006084535f000390807208001510dc5fc808c6ad29400ba080828500278083b24b6054003609666430000308024087f0f1000078800208189d7000944800c2ad6e4001c1577940066031ff80030080016f1061b880a208078a10006e48036,
  0x80206301a990805e075dd4001e08000a718103880061e987c00382768fc0036336eb0005432cdb8001e081ad4900106c80f419755c02d0096d1401040b95e01000004804e069140012c0c14f800fc09b5915000010801254fac4000a08024bb0008e880b40801ac9014af080a806de0000c008027e300078080360a92dc300000c80242ea9dc0044056cb400488775bc0028080073701002c802608003f1005b8880700807d390013388026492c7c0054080529d003d6c801602ed58005008090310061e8804c0800e7d001fe0800208001b702df1c8088080b71d000144805a1fc218000201e49c021a833be00104027ea8001e092bfc007008030a900288c80149ab60401020804ea10095908258080a301000160802a25e0f400280804e1d00a8fc800e08011e7006f20802e6cc1a400364000003ac08188060080219505db88800c,
  0xc6205400120800241080025101ec210334080014b2947c880d2603b04019a0800ce3015b6080581ccb90000c0802b31004818800c08018df00c240805065c4e00018393670003408080ff00151880a808008830298f8800c1cc320016804a5b0001e08010bb0010a4800e43d5b8003625711c0006026900004607e2c40008080052900974c8088080258106c98480502565bc005e03ebf8021c0853f050000c080e47a4e280008080005302eaf88052080096bdc9a4c804a0817a53000170803c080cc0d0029d8808208002933f77c48132081b8030000f0800216b1ac001e08002e785f870803c08082bd0168f88012080337f001f7c800485e6e40056080010f08002390107c1001e0801c99000f1480ae0800f59002ba8813008013ff002f88840802140801080ad9e8001808052e5000468804a26d4c4003c0801bd905a5ec800c0b9c1400240268f400820d64e8002c,
  0xef9a0001208004a933ba9c80021dce58003a798fe4004208009f70cdf80809808b970003a0936b4700000c81c817d4ec006ca3e05403ea080d98b0002a0801e08007b501875c822e080e9b90001f8801408043f1000520802408017bf14f7e8806010052800122c9234006c08001a50094ac802a0891b8001201f48c00a208000e901c360801c080025100dae88018125718005008030c700851880420803ebf0044fc805218a71000323457ac0006080178d007d80800608016131518c4804e1b272800f60cf4c400060f782000061a451400ac01d2740014080103f008054801003f8dc0002080020b080043f00f9b1000c0800d3d0045c880524606d4000e50c8a8003c48226000280802069008f1080140805bc9003e78809a08006ad03360c808a08001cf1ea6e0800e080321d00089c80b8a9dc7c00b60804adb003b38812008097d90002d88132,
  0x3cc00000e01a8ac000c5ebf44006a0809c5f001338800e489a240022080d58b003648800202289400160800c5b015b88803202af040012447820001e0800e350512fc807c0803db50046ec802c080011908001cd03821d00600464d400900801b0500d9c4805a0da9c0022638ad8c009208008230b099080040ca038003605619c004e08001999e7b40804a08023ad00c67480180ac85c00160805705012ed080540800c61013e18801aa176ec06060ef04800460ff98400120803607002b9880080aa4b800060b8e14d0000048004080159b04479c802a08003e501554080540ea288002c080526d00c340802e080039701b9b48042021de0001e080016f0d5354807a08000650ddad080280801f1b0874e080122e773c0080080049304131480540820e1b000a6c8064c73ca4009e080025701243080480800779bc998080121a8f24001c08019cf002fac8042,
  0x8007c3079e1880ae08907c004208131c50001c8809008002e77f7988800c168f0000442bd6d800ca0472d40144270534000e5c3540000c08004554e7bb8805408000d308004bd024c8100246e82c8001c3a410000d2080032b08003a9015025007208008e10ff918806232b0cc007c357e1c0006167010009868a080007e04d074019e048ea8002408074e101b50080a00800089591840830ca5c408001408000e9020180800c080013303d5b8803a08001fd008ea4806808002bd031f1c801e09a528002808002cf6b647880ce05ae5c008e08001910574e0800c080002f080023304c699044a08001515ab8ec800e3d95580018080079f1815b88004082bc0d00042080120726b4001843a04c00360803c3501dee080a41a1f68001e0810b8b0001b48028080180701d8d48020080047f00676480600815b770003ac804e0801bef00ecf080d6bf2e2403d408069b5000bb4802e,
  0x800e8f006ea0800c4d8f08003e08003b30059e4804602a3c0006209862400d2360e1800242ba5900390080276b0410f0800408005b302bab8800e20ae9c00280800b7b00231c803c8b4d3c003608015f700b0e8811663aed4008406c404000a10004b100b070803808226bd00022080484a2270008a0800a97007d5c81120800dc90058f880f00ada18009e16376c00280d913400d208001af00a0c880120384cc0042080836f0056a080140805ba3000568806a080025148bb74803c0290f400a8080f08f00020481580800089026c2480640801271019fbc80140812fb300056c80de080630500074080180354b000fc6f1f58005a0225ec001208018ad0046c0801608013871c02b480300802627009a44803837e5d4051a080001308000651e5371004a723cf40028080004708000b5043f75007e08000bf0278d0806c0803c85000e58800255b874004608001df0509888018,
  0x800043080007f03dc99001e91689c05780800259029eb4800c08066c500146c801e027fe8007e9db77c005266eec80080087de370000588066026584005e06582000bc024898001633a3bc004e1af52000507b23000030022a6000040801b6505ecf880129332c4004e2026c80084085819f0000308002065d14003a02f748002a0801e95014fac801e0825fe5001038801e080172700870c80b4028e3c000805dc1c006cb45f3c002a02f84800282453e8001a080655700216480340865fe300003c82e8080025700752480d8083cdc7000384803e08073df004a00809c08009c7006778800408002e71f14c0826008000950a0000810e080189d004f4c8012080041b1d14c08022080099b00258c803c0801e0703aeb48228080013923583c805a187800002461771800442d6430000c0812143000488801209361c007808019c70025f48052,
  0x801db701a790806229be2c020a080110b0fff6883120807f4300028c806408000fb0ae75c802a08034970009d880024302bc002a0796c000100800b9b0079e08018080e2ff000150805a8173bc001a08006c51e2a088054080090500386080367a9dac00480801dd70106e48052bc6ac0001208004eb00bf048018168ef40050080002b08004930b77cd010208005e700b008804608014450ebb9c800c05799c009008000950599f48150080d7bd000c9c86720f240000240801b230be578808008001370ae23880041f6f5000062c32440032080260b0014c080464ea98c0050139a740010080055164ce84800808002dd28a464804208033eb00a9a080340817c2f000168800e03d1fc002808000f1068094804208003f500b1a8800e080b963001e7480184d1374008208005652210b8802008000a7025aa88054175b50008801e3c0001408015d70702888096080013d77dbfc802a0238b80148,
  0x2424f4008e04a7900030080019108001cd0b1e1100d20a30740014080093500c074802a0801b310023f0802208019a3003dd48056030160005a080518900080c8298032bd4016e0800709084c6080080a1284900001080700803215003570802002db5000122a847400040b808c002c16a7dc001608001371395c080140457b8001204f384001e01a46800be040cd400de269d00013427b188020e1eb2bc018008000a7044e5c813a08479ed0003f880120800241008c8c80121a59c0000a080193100a074801402dc4c004208227dd000200803609d49c00ba6faa20003071c6c0002a0809f8f00ddd4802e104730002c182e580010080036d014208801804b1980018080003d0456d8808497b0300044563428001e046ae40024093b439000034804008002ef00ddc4800c080031300d1c4805c01e5540352,
  0x80074501b4bc812294b42800c40ea3c0013812a2f00102080029529373c80200801051005f8c80304559140004063834006c0490d4003608141d30002a080261463a40006655378002e20142c003808024d90023b480828bfe48000207919c0016064818000e08006a10220b480360fdf000048080013301cc7080540803c4f052c78842408275b1000180804801c2f00054080042d0ce77880261e83e400fc0815a210005cc815c08032cf00cb9c817e277dd0003c080adf500085880180800cb5009eb8800c08003b30048308002131c0c002a08038cf000aa8801e080122b002734803a080421900262880660808fb300c444807482c3dc002212dd700012032d9c005c092efc00640801763013b0c80860801f9908f72080d6093054f00000c80980802b4f00234484540ab67d500000c8006087d995000090802401d32800081f5a780006,
  0x157750003c41ecb800be7a82e4003608aad6d000090808a0800f0d00135c80060800685186f9080ce05b2c40024080076d0819ac8004080099b00e8a4811c01c8ec0006083911300004081000800017080006b2538c1002003c880004e080021d01174c801c080064902e05c80140496e400c4080468b004014800e66e1e001cc0c5b3800b004694800060f4ccc0064a45c2c00720a2630000e9bc84c00600803e81013624805e080082901183880064778c401040800a3106c5b4822c03fc3c008c26852c00720a56a1700001081980a5d00006001ea400010080049d0b7960803c08009850c8598805a0801079415fbc80080800a1f002df48016106908007e08000971b9f5480c608000ad060b70806662ecec0210027edc01440891e11000024802608065390142d0801e080545f02a9f4803008053ab00643480de0800853014488805205c60400b4,
  0xadff7c003c04fb5400360abc18000219c1840012080035b080048100b841001608003d1386d3c8078080010d080020b0edf6d000c080cd6700879c80020801dc5000ad8800408002dd1ce180800c335bf8003601f404001e080007f0510c0802c08155f30004a8802e057474005a0806c5f016158804a080494501574c80640815719000da4801e084b2b30000c0807a2a9c5c000a08001f70290b880480800ac10201d8815c180000d3381f0c288a89ea000020800dfd01c3f4800a0807f3300bb08806e0800be115133c80900813c7f00011c804204c1a800a008334cf000528813e8bf4f400562fd8600028080183525d4f0835a0750240032052ef800480800a8500fae8804208ab9c00900adf44001808003a1004bec802a080973700c440801809cd3000061892140030182e9c0024082c111000124801e83152000284d8cb000080810601002ec0802e0801541009474807a,
  0x800925793104800c0867e8900003c801e08001fd608f10800e0924d40012d820f0001c02d61800ae080657d000804801e09378000d80802bbd001b3080b60c15a400be37c93800aa08047b1031cac822e0940e803cc68ce60001c08005bf004128802a0801a03000b4c809c08006ad0037ec80241a4da400e0078cdc000402e6ec00265ea380000a0801d1b0021fc805c21667c0006080375d0070b8800c0624d000ee15858c002a08011f5000d20807202e014004a0e69c800340814905000780808a0aa124000e081436f0004d080100254d00018c59a00001a08fc99d00002c82d06258bc045011ad9c000a0800139080074b01252900240802b690798f0801e080187f04ca9480060801ec7001968802c080156511bcd080180800d0f2d6ce0801c15736800120801ead160b6c800208b600000408016db001548807e080062f003e1c8018,
  0x80174111e3e882140809fb3008e508012080774101779c805c1c1a2c001008010c9002db48044080127d001e2c801e08019cf0ad2708028080022300840080a46749480058080015d0273a881ee08008057ea42c800408098e300195c803210cdc0007e08009c7001804814e0800b9b01af5881a0b0106800ae0a5f7c001008028df0017f48030024a440020080b1dd0003c48006080b639000140804608002d700945c803208005657f517080ca088868b000024807885e03c01340801835183b5c80844cba4c00de080006d0348e08082080030500735c8024041ab4000e0b712c9000008805406c1d00016780b04003c0800c89254cac801818747c00440924440124080febd00261c80c8080032b00ade48196080065300fc308026080634f000aac805e12a1b801c408000d3214be0822208227410000dc80720b5538006a03177c00626f796000841d3918002208062a5008ab48018,
  0xf9198001a080bd8f0020ec801808183a1000db48072080db310013a08084678d58003a0e8704004e08000a7cf730880620ad17c000a3a30b0000e080146f0c98a480100800b65007f2c8002081ac1d000230805e080004f080013d036f550054080041b06c66c805008a134004c08052ff02189481da2291a000180c28500014080128f063f28800c02f290002472a178001e081a0a1000794817a9d2e1800be0472ec00d40802303002a948040080018d080083f0095ad00620823a43000ef080880800dc700720080201f5a4000160a2126100000c803e08024fb0071a88058080051102e0f8806e94097c033a023f58000c080004308001a507530100eab8a37c0054490884017403393c00202f90b4000a08039ef0005e8801a0836ceb0001248024080259f00248c80b46ac84400cc0800a633edbd480a20802e57091e88800c080038b08003d10080b1002808040a901a760806c08052c70080e88188,
  0x80002f08002a1244a89002c01cf600034080663b0002e880080817689002b7880160800233b16a14803808080ad00071c80640800fd301557c800e08bbe800600801b65015428801238323c00dc4139f404500800da300123c80080219440096187a9000180800b9b009500800602abd4000c0800d5500340c8078080135702fb2480c02f38cc00300802f4d0044a4801e08001fd08002f5028631000a0351b40066080035948e670811c3b7b98000a08131cb003774802a080002908000611012b1004a080051500ac2480100825253000654802a08000c54d96e88110085c2a9000088809c08002ef03aed0800408011fb00dc68800e9c0dac0018084210900032c801c08004250204cc803608001cda92468803008005f30034c8802611759c00280805b8700102c80020801d750299a8800a03b61c006208000e3c1d36080300805dd700f4c080b805a3f002f609e7b1700001480fa0804d6b005730819e080008b3b67548260080191b00d7ec80a6,
  0x8001f3080081500949901bc095e80033e0803bb70005ec8022081e265000240800c080aee5003e588062080555b000de480b40809a57004f64802a18fc68005408000a7050a80802e080277f0070bc808a080097103c750802c0808369004bf88046082647f000f848044043b5c002a03019000640800551027f7880447085000034080157d001e1880487236780030829ed8004e23625c0068894f6400880801247026dcc80bc8007c4002808001c10646ec8032b99f00004c080197900fb28812c388590000e0809deb00554c83ba0fa180003008005fb7f7ba080280805453000c308032080193301f43c805a080eec90004d8805801d83800360811bc7000b1c8048477bac0012081d9e9000b888062d839ac008208000b301e5a081d433148800240800f31041df0800e080035b017044800c08003fb00772480780800bc31b1cb480220da02800d80806079000528806c080003508000533ebbc101a4,
  0x389b8001208180a300270c80440eba8c003a086191f0000a880560800b8d002804806a08017331559288032080089f01facc809a08046a9000e40804e080064113d03480322b88c0003c8fc188003408099d70003608042689fac006e1844800084bcf498000608004e1809c3c8028080092f017c94800608008f9007c50808a8c28cc000208018ad0139188094082c5690001b083260d2d9c01c80cbb29100000480042527d4003647688000e6cd066c006a035a6000924c54f400764a20b0003003c690002c6c825800580805b670145088030085df53000078800e74f1a4006c5c2604002a0802c35039140804c0219a8004814c0e8004e081d591000ec4803c08002bd56a2348062080c4d3008440803462fd18005a16e84c003208042f100fdc0802208038b7004b9c80d8307bcc00726e5ae801ca080363b0005a480ee,
  0x80444b006444800823632400462b2c300030080010f08002590af2f10020080801d00a2d0804e080dabd0016dc801e081085f000bc880180af5a05000008802407dda0003c21e7f800400800eb7095b68813208007cf44114480380c56cc0004687ccc0014126634001608001bb080024b069169000879587800ba08002f900505c814808126d7000bdc8344c3c2cc00d82dac0c003008265d500055481ec0800c2538aa34800a0883c51000060807808166a500033080180804a810009c0809661332c00020580700016080fc290007a4802a08090850048f0802c0468f8000c0800b6f005aa08048080404500e230801c080006b08002ab02a0a9001208001bb00d4ac809c0826d610001d480380305fc00340801a6903a8b48008080093500ad84801e08047fb0052a8805a08008290277048052080121f007b0080d408038dd00b4f885d603717400960812d87003c80800a080009504692c802426fde4005a08037df05de10803c,
  0x8009eb001c54800c01cf64000408050470010ec80381145d4000a01aa780008048e3800ac08001bb019b00825e50d87c000e0382d802f4080006d2ff440809a01e894000e081ef0d000d9080481018a0006c029668002408001f7016f408022080f41300528c800c0390e400aa08014cb0d2cd080300a243ad0000108034110f5800300800e35029aa8801a0c142c000a01f560003621261c005a083480b0003008006080085319fca4800e13cb9800420800577119dbc806a0808837009d80800203b17400ac0c1f8c001a0e9570001625fcbc003008000ef08001f70902f5006e080b8b7007378801c54465000720858f8700006c80140906ac001e0804b43002ac88048028358004208002ef13a3bc807855fec40256057138009c147720006c193ed800800800f47024fb8807208027c10c31c48018114ddc0004,
  0x436e0000e0a8524000a0800e8f01fa70802a01ceb40024084d8d300003c80784bf5dc001208005270064808024080062338224880ba08002cf4e20dc800e0b2528001c0814c750003f0811a53fab401980800b992126ac808445c1a400ce080139d22913880400c496800564d68cc005819dc0400f208045ad00a16880a0080052f007008802c39377000300801e490073308078121fc001ec2fd59800a603d64400a2080051500ae188060044a78002c080550d000340803a0805e690004ec80020803ae5003f8881007d713800f208051b900d87c82026c0ae0004a08005290082fc8082081d55d000c78800608046d5000dec80780805e3100429c8026201100004e080047f07d08c8018080064100277c8046080004f080032b063b5900441800011883520820804eff002a004c5f000180ca0e0001408287450000f88016080010fb3103c80140800089028474800c,
  0x80006d108504808a08004430c2010803608008dd002c648074167e8400900801cc9001e2c80181be6ec00420824df3000098800635d7ac0018080154300e6e4808a08009ad008878803a080007f08001df1f064500180803c6b00516c8030057744004408020690c3e24801e0857500058bc346000241182d8005a08046df0113c480da0aec1001de9d9af4015e17ff48000c080052f05fc2080060800b6f015dfc801608011e7084af8800e769754003c0800e7d00281c800601f928048c6ba7d000ba05349400401453a40014325684000a08003370b19c080860801de10028c4802e01d5680030080332b001038804249359c00380800b230026bc801c0513cc007e08000c108000c701cb91000c0ff0780012080c911002eec8036080130700c10880080801f9d0841e880123f6ba400b81109ac00e40803bd101b4a48050d40c2401b6511bd00028,
  0x81686d001f18808e0809b1700045c803c082fa1f0000e4800c08035bf000ad4803035493c00200804307027eb480900809bbd0001dc8048080db230001f480040805e2b002a24807408025d900616c8046080048100573080180800c5b0c5400805a080148d00d26c809c08000e3080040701f11d0002135af0001e0822f070007ac80a6114d680066080d96d00029480c805b694059448c08c00d801fa6c006c0b8144000645ca10000a06f8ac000e2cc140001c48d0c8001e0808e91000a8c800808009d90859cc80100636fc00120801d3500b6e8801e080015102dbac80601f4c34009008118270000e480300800e1d4c4d8480140800a99041b0480280feb8c01ac7003ac00407a190c001a0285b800e808085ff014208801279463400720f7860002a081c70b0000cc801802dc84001a41e7c8001cc13bf00066080017b0a641c84d6163b58000a,
  0x80061100711c803608001d300af2080245878f8001e08365f30004d480240be794002a080037300d8c0809e0807dbf000adc81ec13bd5403d6100006d392d0080068933ac003c0242ac001e08002dd2c754080300802fdb0026a0805606739c0022282e7000020803659000c9480120b137c30000088052037e9c017a027090006e080065357df7c809c422cd400b2035f58003e0847c7d0001ac80dc08123710000fc80aa0800755007870808808001bb08004cd012a21003c1000011080005951c5e9000c08023a708c0708060377790005c080b791004c188028082b9b50006188044080013d1874c0805e080c56f00048c801a19c91000544bddc8004ea4755400de080020900a1b085dc2d7948002a08000e308002b3023ffd00300336140010259f14003c08006d301fbcc805c053714001c08001bb016cbc807218b508008408001f706bbb0803008000ad35373080e45d11280050,
  0x749b5c000c080002f08001a504e7150054080122b0030e480ea129de002181dbcf00082027684015204c868000623aca4000c08002a50206d4800a080018528b450803208000a73edbcc8036d4b900003a7a6d8400667089c00006080ddab0017348048376e540062080697100cee080de0812a870002d4801608391b7000558802408279ef0002d0804e08060bf0009cc8084080646700981c80aa0802b4b0481e8801c09ed00004a0801c270027f4802ad34b48012605ca7c00a20800167010a68803011363800100800d810fa308801402702000a636ed54007808011c50246e48050080010f080017f0134fd040e08234430000f881242617e0001808001f311f9708006080004305ad5c8062088308d000020800a14070c006e08023350033d08040023f1000b6079cdc007620d67800e6cbb9b400f608262430007a080180801319003550803008016e5000b908022,
  0x1a480003c2211c8005411f2a001c6080124700165c817a0804c0d0032a080320802bf300215c800c4773940052081ed67000240800e312cc4004202ef600040080002f08002b308d42100500f4400009a019fd40008080cdf7002224808e01ef60004e085c8fd0001a4810e0808eab001f6882f601f54c0070092784000e35b000002208028ed001044806803e62c002a1fd1f8001c08015cd00ace0811408001c90227e8807a0803277002a9480ea0809b5100509080462043cc00262c6378007ed2ae7c006005bb7c00b20800649007de8829c13bdc0006c0802a83000a58800409db6000240800a49017028802a0800133011f1c808c08001750cc4ac8004080033708003a9006115007808002c510b99c806e1cb56800401b1f08002a905a24002c0acb040076080cec90057c0844c2430c8011408003a900d300801e603dc40028,
  0xc428a000c8082ae210004d0803c69d56801c20833e71000184802208135cd00027080844bcb880006080068300837c80e008007eb001d8c80cc3e992c002a080f293000b90803408016751b3378804409ae20005ac5335c0022a13fb800420336e4002603fd78009001fee800168690dc00060800101026ac0808c0800be100237881b0a732b801ea08057b500033c805c085fc5700005c8058623c1c002608004e10463c0800483f118003c0800c070035408006080468d00038480aa0343a0001c92b9c800360800a8503e7fc8012028848003208058df00a12c801608011050927188030b6b9f800cc08001c90aa310800e08b966500002c802a0801e0107f8a0804643605c007a0803217000620803a08000c708001df0138e500a4337bd401d427a09400522733a803800801b412121b88004080236b10bf90801808005b30101a080a208000b3080015d117b65000e,
  0x800841d133508066048ff4006408000610281ac802608002a5008570804808007cd2e420080160800a31005b7480fec942c800b4049c10003c024c38000a0800119080017500cf8500ba0c5c70013a0800f7f3f704c83f40b976c00c80800c612f77048018080a9b100029c800a8124c0001a080556f00733c80cc022dd400d608019ed02f95880360c062400260800b9b008cf0800a080b4f7004efc804e080085109d020801496b3780034080574d001950801208427ab000264800e080e747000670804e01e62c004603a72800620801af30040dc802a080f7430002308028205800006e08016c3000eec804641f7a800860afc4c00d008031210119ac806c0331bc006e021fe8004e08026c90c7864808e10248000301ee820027c085b4802660800fef05b80480160801ff3007ad0804a0800d21014a348006080d7a100041080180801e71017ce08024080098f012368801c,
  0x3163e4000c08007c900890c803008002dd02cb9c80a608000df01056080d227465c00e6603370009001e53000f0d6f2b0025603a32c00da51fd70004c0800e9501822880320805347000584809a0800371315de080ec40494802560820a40002144f28006408030d7004950803637173c000c08001070c8424802c0805bfd00028c803a0855d0f0000c0801a08c6f2900004c802a03392800044c6bf000c80800119080016f0cbda100120f384400582342f400d40808eeb00b1ac8070080070901697484ac0256840120682c04005e08082cf000330801a17a16c00b808005d57f233c802401dc940018039c84003008006fd5eb30c802c172fe4003c08269d10003bc8022082d5e700006080d40810e770013d8801c1e6d8000b008025b1024fa0802403b6780004080032b046fb080060b50a400482effd4004861f254001a,
  0x800251014bbc80140807d33000664806a0800017080037746992100443457b80220134b08003008019c7092748820608149f300014c80348ec59c00e4111234000e08007c3004220803a080019905d62480b608001a30afc00801e910c24002eaf20480050020a68005e5e38fc005c08001f3080035b008e3500720849e0100013080d82612c0010205072c004c080150501d6ac80485ba52c0068080509300070480940aa7fc0048077a54000607ad000014147d780036080185502fe3c80425c3d9800460803b7b0090248072ace61803121ee2a400c006c51c009e573a78005808002a10482b8836205cb9400302839040034c2bb240012080062f00f6a8810ebc2c5c00120801723058db8802c0800277139d60800608000e5080013d0723950084080538f00c67c8016081eef90013e0804401a458002412847000280800f250d8840800e,
  0x5bf944055467687c000608047b10488208024080051700d3b8805eca46ac017c08021af06a7ec8144176974000a01a6b8004802668800e010ff48004e082697d000094803a08008e900ceb8801e0807e01001824801e27a4700014021638003a076044000c08024f503977480088530c40034080001f0800059868ced000c08003a901074c8038080163306fbec80220800071080008b0d9729000c0ac560001202fe4400780712ec00660800209019f808236082f1550003ac823208002e34d9c10800208000e908000ef020735000408009d9003b94805c02a724008208030b90576488012230f4c0006024c18001ec1acac0030080065508006f1004cd50122c10268003c655d200060180860009abec44c01c80817c750004a4802c08185e1000fa4802e0801f51030b58800608001f701dab480260b3d50002459fbe8001e08af853000034812407d67c0054,
  0x1658a00086044ec4014e20b24805040d2db001ce03e0ac001a08000471d5ba0805a0803a6d0004c4802a0800b51001a38801e080db91001cb4800608006c50415d080220803d79002ebc803008008cbd9470c800e078d300010080056502fa30800e01bdac0046bba9e800240800b5710fe00806e080871f008b4c80cc08005090774bc801808009896f4e7c803c080177b0c74ec80280faac4002002fc9c002208a8a1f00003080320edf8c006c20113c00ba8a832002ee080011902d46480c0080002b09176c81800a7f8c02f2080059923dba080d204242c002c9d814c000a0800191047d30803c080611b00bd78802402a750000e0807591000d7c802a027820003008003350ab8808010081ec3100036080060368f400080829c7b0005e480b208000c7080032b08f8e1002001d2a00006082ccd50000d4801605d4080026080368b041fcc80909803fc0034,
  0xdf8d40022076128001808002f569ea4880060805fe700051c80184578fc00600800199353a0c806604920000440800c910e38b880ac0801f010349e0803209626c00280800445012d2c808a1585f8015027f6180104080bfe100025080b26bd4d4005017170c002e0800e0953907080360828b0100006c8012620ac0004e823d4c00560807af9005308802208011a512303c809208053950050b081b4522768039008001cf08004a90083e90006080195b001704803201fc28001008004cf9650e88026088199b00014c801208e52b5000028803c080092f68b2d0803c080006b08000e5416ba900e4080dc7b00635080d6080101f0c6c5481740261e4002c4fc0b4005a43bfb000405af2700084080046300a968804e44fff400440804c930043e4808e080252704f87880200860e570000b8805a081794d0001e4801201fcd0001208001fd15f5cc801e02305000120919e010000348016,
  0x349d7400460800ae70e2068804e080804b002b148114080003508961c804204c0e0001808008cb0f67b0804e0800a8100318c805a3478e0005c080035b08007cf0049b900180859617000058807e3af99c000a08236570007c8801a0801f7b01403c80b2080017f080043f0149710098869a2000aed700ec04b40801d3907188c801a080d4b1001cd88024080357b00b4a08030080028700fd00806085d74000ae0289ac0054080e92d000584802a0803f79000688805e0800ffd07e534809c2e27d400360800ac1001e488096080164f0207e4803808043ed005f6c80060c1a200022080040f080044300627d001208005fb0094f8805a0e4abc001202c6a0006c0800107023cb8807e08086f5005694800801f73c010c080314307164c808001f85c0132080077900cac0809008031ed017320845008000df0a7480802482fbc8001001cab8000608001a51b5cc4802a08017cb031d88800c0802ce100162080084c19f0002a,
  0x8c3a8007002b4b801200802c77026d488006084ca8900009c80380934c0300002c8028331fec0054080090714d1bc8020080010f0c84c480302e37d40018d03dbc000c0803091004f7c80dc080076d1cb65480ba3608d002b47cff480174081e96700010080b2044e2c00ce080001350c000800a0804d5101989c80d2195678000e080134f003274800a05a4f8004e08084f7014d8480320800199064ac8805a080435701a39c8004622eb4005449752c001a0874a49000080801020f760008005c1a0001802b5b0004608116e70001d4803e296f1800460800905d7124c803808003e5077434801e0fe15000400800191009ed085b40af2b800060a1dc4000a08453f700007880082d9fb800369305a400120800907018128803a08008833b9db4800e0804e2b0007e8801e080cc2b00160c80a8080065b080081500233d0012147a2800160800ed502a2c48014,
  0x8000e914f3ac80203ab1c400460807d53000ee88050048cc8004c0346500038a6e4a0005e10d0ac02960801b830a598881c608019a910488c817c082a7c1000ac4803a0800083021240818c0805b4b026b68802c51b050001680eb24006c08f624100002480020685e8000408054a90351c0800e02555c010c080b41700021c802a0809fc700f498800208098f9000ddc80760848e7d0000d88014030fa000424f895c006445677400360800abd01fb48801e26229c00780800c07001d048026080349d000cd080b218e2a4000208017ff175b38802808000d308000e52a88990002081def1000494809c08003f1012194812c0800f25002e848552080071300ed80808a02c69c01420806bff00034880c80803ca70006b8803408029050114f08006c9f53400060800b6504bcd880360858e400247de14c00140801efd0ee2ac80b2080685700b7d8803209a99d500001c80121326d0000c,
  0x800ac1004328807c041e200014080092f340b588096a2e4a4002e555390000e0801b2300164c805a025a2002fe0800515002fc4826004fb04004e0801e8900228881fe080649f00fdac80480801d5d003d9480422fa9f8005a082800d0000ec8048080775d01a464805e0800f250161b8805408013190d43708018080041b010320801e0800bb9033ec48024080370100de84802a080279b0035e8803e02a73c000c05273c00ee08007cf3e39b880060a8764100000c80360801f7b03cde08026080c4a500268480400801e070009fc80a80826927000ef4800808002599527fc81560516c800e830b688020608038b704515483f0c496f4007809b1a9500001480040a6dfd300000c8012080166f0016508002081c1d1001a8c804e081448500013080340815eef000408800837eb3800887086d80006292cd4001e0f7b00001a0801de100a6f4804608000112ad8c0801e3add9c004e38b9c8002a,
  0x803419015cd88174080015b78bf1082c4396768041008005cb01d638806a052974000208006a3007850802818114000020802b550032a480820817455000a0880140800a632c3c50800617d6c400660800277015248805a0805b3d02303c801e0803fcd0007a880520803b03001584802022b04c007202ce00003644786c0028081075100357c801a0c3c50002e080057704f4f480249b9de400180800fef0033b480a8080146b012b1c800805c74c003c27f254006c0822f870003648006082b14b00008080b227ac5c013e08000d3080085d0131a1072e080440b003f64800c080033b018934803a0ae10800325603a4002a080d03d000a0080340200e800080800ceb542338802808004a900412880300807efb0004c8802408003df0ed9f080560840940018063cec0004080c3010021cc800e081306d003bf0804c097ce81000018801a0467a40064082e49900042c8030081717700057c8002,
  0x82860000c080032b9159d880800801fe700071880ac08016f701ae50819e08007cd08cbd481fecd8a68004e3a25c4002a08c14802584be5c801080802a8b009798809c0882cf1000030800e081c669001bdc80660802a1d0084f88084055ee0002808132b5001d70803e17a334001e0804133000ba8806c080121d142c40801e1d7fdc000c2de174001c10001e7008634805608ad2e5000068803606d504001e09a4e0002808005bf011250800219808c01200c721c03124bd61800e803f3180014daf3900052a8ba54001e1c0830004820d540008a08008e109ce94802008000b508001010a20dd003a0800e273b2758801a0c4657f000004805208000497b82208050080127900d480801844d71000e40c8228006c50041000044f7c88001405fa80003a0975b400a8080097101a2d4801807158c00380800ad9089fbc8052,
  0x4aeddc000e1efc880034a4a660005ac9cabc00380541b4000a0664680012081006f00162c806e08023f3007118801e11b784001608046e50007808078048b70002c97c328004008cf880060080033d08004c1004ae90080139ac80096053e4c039627bd2003360802a4f0008a4803095bfdc00580cb0f4002a087e3df0000f0804e0ef6c4002a50ffa0006c026ec8001e01c6a400480800c31003d2c804e3bc160002c8e78d8001008009c70a6c08802c0a2274f000010804c0812a4f0025388020084d28002a086ebc3000134800608003fb080040f0153c9002e0932b9b00000c800e0ee22000161a98d4007808005cf051dec800803ff8c004002b7f400926010f000280806dc3000c0080020801645001c34800405ac0c00300a54e4900000c801e080042d00a3f8801a0805cd100061c806a080011b0347708018,
  0x8069e3001248804e0804dd70087e4820a090a3801986cc5b801a00801c2d009aa88018424868002e080d6c7000ad48030041a6c001202e158002608023ef000694800c02c614000a080004308000fb0ac441002a04b87c007a080bd350012888072080433900356c8036084d7e30000e8800608000ef080010f01e7ad0004080389900072c803e08d1e800f408001cf0efa908156080066501eb7c81340800d13060014826e080d77b002940808a0807bef004734804a081f2c10000b8801015aed8007a076084000a8c0370027808005d505eb808084872c180030080321d00e468806608017e900103c80281743cc000662bbf00030282510000608000a31ba104803208006f10c3760804e084d4f700007c81f22a3aa004aa427454005e082c8f7000150800c08001a3454ea8801408009f7006c708028080109303c00080c60298d400729004b0001208032b702342480660815d2b002220807e,
  0x8004c10e79f080660801a210059948122080214905e900802e0800e17338c34820a0806983020c10815208271cf000bfc81cc8bd16c001a080e003000ca080120872e8d0001ac8066477eb00100080002539f5d0800c0800419237e58800208068e10006ac801c708c54000202e7c800360855fc10000c48052080434f0153d880fe0f154400a608001f3016080811c7b7e280094099ae0004e0803833001a048044044c84005e08006830663c081280804e350147b082340803afd05cba8804e080006b08000e9092d75000c080db73000a4c804673f4e800126c0e94000c084f327000084808a25d4d800020980ec003c68816c00100231b4005c080044334e374801eb61458005e0b0424003c0800337018ffc80420800529028b90804808161d70008a0800c080020bbc434880e008001670153e88034085c5810001e08242080023300d8bc807e080ecf3000220807e08486dd0002e4804808b4a40076,
  0x80044f006fc0824013ca400162080812f00c39c8008081d2ff0017cc80c40802f57001bcc80200804d590006a480280800989705d14c0840b0a0c012c080429701752c828a080b6e300242080063cdea400060807d390012588042082a08900006480162aa30800060814603000114802a10000b3020d78800e08007792d925c801eae0da0007e030c64000c04219c0030086b8b5000064800a0802fe705584880b4080006b08003590267f1006808047cb018da08018080c6dd0005b0842a0a910400ce0801a05004880805406d3b8006a9dd15400200717d4002eca5528003e9b7a6c008208000b5c515e88054080ab010006c0800640653c006608000bf0245588044038ea00064080197925c218814007311800340b1ed0000c080565d0085c8801208357ef00042c804208143270009f08032b07f1c00420acd0800365b45ac008e0801bd7152700802c0805d5b000518804c,
  0x80016f04b04880900807741004368814c080055d3d9be0809008000b320aa4080060801feb0b11fc80e808007790cb1e480442808d401da080022d00ad7881680aaa580004027750001808218e70003608050061e80001ca5e628003c08001af04eb1080660801127003234801e02b7b8000808006f15b52488004080acd900015080065fffdc00120800071239b80c1100800517011da0801e0809f53005b0480161400e800740803ee7000bf080e808009a913344080660800dcd002d9c802a2dbe200080082d27d000760812a083fd93000474830e0803263002230820e0322a400b08a680c00580800b2d096a74808c0dc91c00c421a92c0002260020003c0803c1704215880182d2548001eb9b2a40046dcb330003c095d1b700001880420800b8d003ffc802c0bef54001e0ef4e0006a08000a3080037707112500085867d4000a0800ce301c878805c080ea1100271080b8,
  0x4bc464001e0809c11008cd8800c08002ef02b2508084083e33500015880160209c40006080010d220a1080260c50ec001e0801b3b20e0d880460326dc000e080138b0058608096080051744804c8042080012508003d10112f10280089c4130000308072080135d005b44804208008832f01a8803e080114502146c80660800821002a4080c6049b4c003c08031c301b9a48432080078d00257880940806f53009870801a080037124dd5c80180caf3c000a080016100e2c8809e1f8a9c0046080006d1efe10803008012790164d0800608022b7129894801ac41990001c080d531004ba88042231bf400360803a5104b3d8828a5eb31c0106080175d0078788032075e2c001808010c1024d048058080073765d684802a08001c9023850801ac9f8ec004008007614141bc800e02e760005408066f5005fa880a0080a83b0016c880300803dcf001338805c080125301246082c40801d5d000988800ab4e40c002ad4c250000c,
  0x1ce900126724cbc00fc0802f8100731480bc081ea4000c080202700c83c801c06c75c001e33757800200336f800e8080cf890006d8840e0801d7b00d58480ae0af260008c2d6368003a4c1ed4001a01fba000d8080562f019f908004080247d007ea88002080014b08001f70288d5000a080015108002a500d11100080686c0000a5c80ec007a08008e902eec8804e080069d00398c800c08042290318bc802a0804e9b002570802a080024b08002d7007ff5003608027b3030ad0806408adc71000018802408009eb32a0608008080103d00193080e4295478003c0851e63000230807665dd2c00862fa628016e08205af000404813808004cd01b6d480d6038a6000d8080153704227080f86886000220022440011a77f03400060800653564780806c149b98003e083bcdd0002e4804010241400361425c0001e080980900246c803c0800bfb0ec8bc800608014b103c180800e,
  0x80ee0f00402080b6a6a7ac006608067ab007a4880302739680004080043f0800611006b410014080055d448898800a08005650040bc80120801c3d0008a0800c046038000e0800a31001d6c800c0fad0c0064af8da4005408009c700357c802602ad18005808000296d44a8805408002ab0e7a80801e08012971c4e44802c0b2b8c005a218de8007235a4dc001232cad0006c4f3ad80048146018000c080007108000c7069bf1001008016db00abf0801a0b1fc4001e08002a508936080124215a4007021147c003208012d11fe26880b80800c41206ce880a42d4300056e08000c70476dc808c02e3b40030080003d08002f505747d00305aa4fc002a08001a5030cc88022080a10b00399c801e0755e80050080089f00c5d8809a08934c000208001192c25e0801e08009711a7fd4801c08122890020ac8006080c8db000ae0800608001a302b1c4802a04914000028cd9140046,
  0x236b40042180000d127a788030447da80016080007f080052903744d00140801c5507a47c805e08013c3005808803208002dd04fc3c8022046a40002408000e3047058802c90ee60009a0800971021ccc800c080134301b3fc800e35e31800346d69b0009008001d34a87708014299ee80010080063dd059a88080ce86d800660289c4001e1550e0003a0803d7b000c24803808003290614bc8060081058f0003ac84e008020ff0009bc829e080027700aec0802c080187103d4a880340dc380003c080004303c018801e08024cb04ad248018080a2d1006744801a0816033002cc88088ce911800440890f000720c71f65000004802e08018370150f08084080371b003b88805401c9e00008080022d0104b0801c080d20d006978803208004811cc21c800a0802f75000d20800e03610c004208000df08001e7020a81002a080102500e74c80580a530c02de0800b57047e40801206544c003a0836a5d00043884a4,
  0x4641c002a18000053476a0c03c080043f04585880e008009230076588088083b06b000168809e04846c030c0250ac05280cf53c00464b0fa800140801ab1009400800413d268004e08028070042cc802c044594001c0cd0a400141a092c00281335fc00120800095080014b2ec891001407b688000408043f100060080f827e7b0000c120878001c5d38400032081067300271c8016b177d000780492c00044037418004c08167cf0007208018081c14b00015080300826b850000f080780800b3f0826e0801e917ae40090326934001808b3069000024802a0353400002a5d894003456dcb400260800509074a38802a779e9c000a62e020003c080110b0511c88030085cd7f0001c8801208002330bd09c80300800329009bac8038075fc400f40800f2500503485e208006ad25b07880600800167018768802c032390005a,
  0x599ebc01020e42e800200800593006428803c01f360006c0800f4300335880f6859cac00ba1d61b800d610f4f40014322dd400120783b000101350f0006607d2bc003608026650bd52880920804159030c14816c08015d7016a648086080055d0030d0807e08016070768d48018080310300ca3c800a2a58b000184859a0006c0800827001f68800c2b569000740353d8066c08001eb00a070801e0a23a4015608075a70002188006086c2c0040080024100686480180804a0f014fac801465134c000401e1d4005a0800a8b00f5e880388935880004080015d0120f080300803d730004b080480802e33000540800c0813bd10000d8800808071870032a880340800329013d108012084d6fb0000cc803c02e50c00240800cbb5e035c803608032e9002fa0802408024a100127880840badb00008080044f055d80800a080083300435c80142cc2c40028,
  0xd6c8000a2032e8c001a5c11d8007849a81800a2338194006a04050002e8080e25b0001b08048080005902ee60800e0804eb3000944801608000430360d880140808867005a508018080046301c000803608023450931cc805208022e1019230808007499000f40328680008080019908b71880360840ca500041c80c40431ac02d8026504009c91fbd400d005f2ec0050080073704ac848034aada74001a3e2c4000a0080010d031b0081b20804c57000394804c024edc002c080020911be74801c01be94001a28afc00090093c55f0000208192080576d00b6748022797e38002a08006230552e480a808006cd0333b4805008193e700112c80520801d7112c0f080de58380c01b60807c1b018678802608120d7000614800a08001cd03d578807a08b5ec014a08123cb000140801202e4240082068c5800720802ea502edf480d89118440174,
  0xa336c02520b34c800100324a8002c01ee8000240a36b8000608b9cb1000064805e583e90007e080b939002f1c80080d950400220a31a000120801e0702e28480a82904cc00b4080be0900225c807ec8c898001e08005d505595c8036032ee000a40c2828002e3abffc002465538c007818b9940026896488002a080524302d574800408225490008f480500806a6700c0f4801608001f300a050801e4b4f740036d4aa980024080120d001fe0800c083d5a100022880960800bdd06b5d480240805aa900e8148066444288003c0a965000f26f628c01180800c89006a1480bc02db540210c459040262048ae0000c08008f50020588002080320905582c8010036a44000ccd67ac003c0cc36c000e077e7800a82a24b80030080489b000ed881840800a31481c8080b008001e703536080d0,
  0x803e33001a8c8058080001f0872ac80020802fab01966080be96b0dc007e0800fad00a938815608001d3009f6c8002080083f0298b8801e0802c2f00709c802413309400040830271000084801a6a0888004009da289000018801e08006fd25e09c8006080003d09c2708078080004918ee80803c2a67c8002c0800d55004cf08072080d42f001214816273dc3800700895ae90000188456080063d1bae84801a8c340800402affd8004a0800f170015dc808e823188002c080094f02974080887314f000900281d000560828d5100015480ac08032f9014904800809b9ec001202e8b8005a23f6fc00820802a0100f4208054034f3800920c282cf0000048036080bd8b00422880c60238fc002808000b55414c4801402cd1c00e4093789100001c816c08007eb00285c801408043c700137c800c0800551002f148022080187d000e40805c1a30d8002832e218007a0808245000a0c8354,
  0x5a4f0001801c7e00030c8a640005e35e98c00d208150df000120802c080103d01df68800a08033c100c1ec800c08bbb4004a3da6780096c2062c000408074e101bb0480ce4a4cb8056a0819b910024f48048267f040060080098f016894802204c530001408003c7080042500e63900060822f250004ac80100803463001bcc80a8084ed3d0001148084080010f01932c804a0800551023e70803c09dc48004608004099700ec80241c3fd4006808368ed000824807002934c000c08000970d0bb4801e0804969000c00812c0801efd012e288062080247900067c80a008004fd0864fc800e205a98000a08004817b635480540c884400361c5ae00012080d0bd0001a4801e0c8a0000500803e570056e08082080b111000a8c8230080089b18437c82f808005510129e48008be03c4000c09cd4c003a0800d2d0139b08054080038b08007510059e900120807133000ce4801e5e6398004a,
  0x219d70000a039e4c004208016332bea0880081e689800420808207013ae480760816bfb0025c880064ac75405b40800ad90c9ea482220800a49003da0801c081929d0006a8804208081430023f4809825114c001665a1980014080144d002d20803408007ed0081188086083ea4300040c80280784d40002701ae800041c2f300030080033d087930802604ab3c003c121e5c003008001b103284c80662efb80000c0a7a98000a061104000608001cf0a48c8803c04965000480803e87002940800808111170013d0806608001c1019834801807c70c0028080828500273c80ae08016192b909880ae080436900329485780c971c001608b804f0000308092080046300800c803408074dd001aac808a0802d9d004bf0801e080481301dcf4800e0801697000b388012080052f9153c480340890ac100009c8008452d5c004c23b86c01880269440078549854008a,
  0x802975011700802408015b50b55a8802608002391aa2548046080015d00a560801411e328001c0804505000780823c05e89801f0080060d0059b881100bb0a802080800071027a38801ecf2754002a080742d002a78803e0805293003634801e08007d30f7c30801c08511db0000a88048076c98008a0807aa50005948098080109d00245c802e08004b10431e880081602e8000678adec008208083210009788036577404000214dea8001608042b5018e048074080491f00dbdc80421f55200076080f667000ef4804208009f500441080329821a402be01c610009402713800a22e33440260080013901d78c808408029a101dbdc80400802fd1076164804a529dc800f0082883500030880a608001e70368c4809e18ca60001c080e33b0010688018080669b00b9e880181238e80038423748000a08001f7182064801ea298e80024080014b359580802c03abf8003c,
  0x4e52000700802bbd0195c0804e080d013003da48008022a6c00960800d3f3b1cb8809a1a5b54004e08000f1021f48806c0800529095f4080683b73d0004e04df6c053e043f9801e260c6d4009c0805aa100733c800aa5a2a800b401b120003e07d854000a0831805000750801a09340c000ca89184003c1ff70c00040801d1b000cfc803c0833e5100033c8012081cb430011b8807a03085c0082955530002c0808f830011c8802e137994006e0800e6b0095e0805e080d39700429c80503f616c01a4a664fc052e25fea0013e10d6d4001679198800241e42900026080217d004034803c0ae82c00460802b7b006f60805408004a90033488002025a9c00421a7a70000a06e58c001408e06c0016080a8370024788024080701f01f440807e0a1e4400b408034910026048024083f5d100003c808a,
  0x8017950034748012080737f002058806c5c7de00140083995f0005e081060a7724002cc507ac00121987d80030081b953001c48804804d5e8007e0800e7100716c805e29f490006c2bba3800180b6a78004a02915c00049a2d44002408001a300a824802410233c006e08038c5058120800417890801082846b8001e0800e6b0a0254807e0802eeb06c87080140802cb3006ad8806a0388a400d202f55000600800e870202b0834a1da10c0354dadc2c0078080160905d6dc80220d5b400006083504b000264810a0c0da000161ff01400060803d1b0236e880a208c6ba700003c80363604f8000e080483d0016648042080393d01a7588022032814001408135f50016cc804808062d701115c800c27d994003019364c00ac0822b2b00024c800c08058d500321c807e080614b000e88800c02142000626bfd64001e,
  0x80035b0140288036080eb8500078c80540838cd70000fc803e08037ab0220d88066073634004c33d4c4001801c59c003c080067929c424802607d1e0003009988002b808005b3298a5081500217f0002a0853b0f000214801c0af08c002a0800821004590804202dd1400480803e63000a8c801e080010f0800167077c4100540812bad003678801875a668002008224e9000118807c01b390003071e1d0000c034578007201e27c000c0800c2f79b3b4801ed96980000c0800607002ef8806c01db50000c1b7ab800260815d930000dc80fc75c6ec003c0807859000ddc802e08003e500ba60803609c60c01500406bc0006098c02f000018801e0810f61003f3c801802cfac00c00ebcbc00680803cd10165a48010052d64001225c1b8001406c76000fc080065b03f278814408085b700026081800801a230a9de0819e61e2540064,
  0x63e0bc002e08014b700858080660805f330008ac80e408000d3080046903cb950090256f7401d608231230001a081a2080c1cd0003fc804a0807f87000ea88378080094d00c838800622895c002a3fecd8005a5be80c003a0802a250125d08006080db23007c2c801e080006504084880360800ce31242b4801e080968f004c20800e0803235081cec800a0e43f0009c08009353d0ea8801e080042504146c802c026dc4001c08000fb05265c803208132f7000a288058080033d0ccf4880540e571000621dc91400ae0bfb1000240e003800fa08ffac011a032b2000260802bfd032ce4803402507400da56c4f8019c08056390006c0800c104718006c083e507000150800c0e9dd80006515e8c00020802bf30ba4a8804ca4bc50003805bb20007c152388004208194e3000114819a65d7d0033c0800b6f1cbbf8800c2db7a0003c30b4880010,
  0x33054000802c654000a0508b00020080684b005870804808a6c97000040800634212400420800e8f07d350805e0802d650020c4803c08e39ed000054800e0413e0000ac2733c002608021a107c600812609c13400180aca540054,
]

theorem S0 : RSFrame.seg 52999824000000 52999824997534 0x414514410111505515144555145545514555554555555545145145151145555145545145555455145114555515545555555555555555154555555555555555555155555155155555555555545555555545555555155555145555555515555555555555155555555554555155555155555555555555555515555555555555555555555555555555455555555555555555555545155555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555155555155555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555545555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999823991808 0x0 D0 8002 = true := by decide +kernel

theorem F : RSFrame.finOK 52999824000000 52999825000000 52999824997534 0x414514410111505515144555145545514555554555555545145145151145555145545145555455145114555515545555555555555555154555555555555555555155555155155555555555545555555545555555155555145555555515555555555555155555555554555155555155555555555555555515555555555555555555555555555555455555555555555555555545155555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555155555155555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555545555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999824 * 1000000 ≤ n → n < 52999825 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999824000000 52999823991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999824 <= b) (hhi : b < 52999825) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999824 52999825 RSData.cov b hb hlo hhi
