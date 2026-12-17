-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065377
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:28.654335+00:00
-- url     : https://prove2.me/submissions/7fe9a8d4-14a7-48fc-9a5f-0116deb8ba30

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065377. Every even n in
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
  0x80425301b318801a081061f0021ec80a60800115080016f012259001808006850024d8800c08002a500e2e0805a08036ad00209480e408000f10a2e4c80200802d43009614800a09d17000022cfd5c001c08064a3000c6c80d2080003d08004c704a5b1002a0b145c005caf1b0c003c08f23400a005b95c00ea080560f020298808c080138103394086d808000670766108018080021d027fa0803a4a21ac00080800b1100e54c803c0acd8c000a0800449028d7080262943f400180800d3d0bba2c805208001df0faef08030080af33000210805a870174001e080121d2377e08006081806b00032480360982f800067257e400ea08008dd00da588038083b62100024880041b2c700020080075700d510802808001370abd808032080986b00191c802208001a5026a18803e0933c55000014801c0806b7502052c801808001f3021e6480980807d09000344804c0805f2701719c812c255ef400260800a31007078808808005cf0e58489600,
  0x84bf950003fc80080acbdc000608fea000880813b8f0002d0804e0800cbb23efa4801408f2a6500003480be5e54b000147912a800ae08005b313ceec806608005db07d6c0806a01b51c001e04f470002c08018b90188388010055c08009e0a4f8400160808a0b000690809e2cff54004008085eb000bdc803e080155f316228817a1894dc01240801dd70010d480f60806c050121b082000810133000dd083fc0800cf70233a8808204827c0042080614b010a10801e08013f300471c8098a87bf4000a08001af0c8cd08008b551a00006080fb1b00014c801c08ea3400f6080078d043a10804a37f864002e0806641000540805690d574009a086af4b000060801801af70003e25d4f40064080427d00e0948024080008308000ef479425003e037ef800849daba003000200e0024604cc4c00b808013c302627481643b43ec00360804453000bf08004,
  0x800265c121bc80680cb7d57000004808208006b9b57dd8803618c00c004401a0a400ac01bbf400740800ad951d7ec805203fcf000aa0801d3500394481ea080067909a5d8806202fbb4007e0803121005e2880301a55e8004e075c7400ca080fe930005b883680a19680064cbc7000018cafef0001e081be69000c24803c100df40068080044903330481fc317b440012080138b006b10806e04582c001607a41800da01e79c0024080f9a90007ac814a0800f7f001a9880a80c4c5800460807d330181a48024080f96100044480060821a630013f8801824b118007a080023b08003470094ad002a1c4b30000c08000c102fe58800a28dfdc00ec20eb9400c013fb5c00ba0800455013738809a08299650001bc80300bfe8c02fa389130039801fdc00058080035b009330803208496c700017c804008023ad0022d480ce224ed0000a,
  0xc4908027c0808a190002d0804408000fb01b658801e0800fa3001844800c080073797bfbc80040d9c5c001255db98000808084f7000d4881249a0c500032082ad5d0000f4805a10ba88008404bf70002438952800780237080028080062b0511f8822e029484002004969c016065d834006c08003590074f4800e567f5802562b62e40006087e1ed0000c0806808014e300167080063d234400a2067520005428851800061259bc00160807f5b00c84080c808000bf05a890800a0c8994003e11672000460871411000024806e08041590003b88258069c2801a2080c473000fcc80486243cc00ec0810edd00015480dc0800277080076100a3d500080801f9906f67c802e0802335006fa8801408000671c19f0806a106a94005410ac04011631040800105232d8039e2bc8c400060800581003200801606465c000c,
  0x80004308003e5034e9101b02b713000380821fbf0002e08016086db6500003c80200800f4f001bd4803007b5fc000a08000df197940802a080238f00132c80240800c7300438c80500808b91001ed4800a3f04b000c20809df100d88c80e208012b900376880de02bc1400c008006bb0ff54c807e080ff2f001a70810a24734c006c03bb4c00648c7edc005c6a6a14001208008bf0679a0806408006410304988006019aac01041db144023e081e2a1000108805c080363b005cf0803a081a64b000ccc8014602e7c000608206f900047880ca0776dc00848d1494035c080309103ca348046467f28002608098c300035c802223c3e8002c0448a0004c0800565043428804408000a703c740801e08107fb00520c80e20564c0007a08c16a50000148004024a5c001e08000290fd7e8802608d232b00004c8066c95cf0004e0a6eec002e08061b501e3a880a44a8c700034,
  0x826de900042c803608009890832c8802a0f084c002c080074f0113448022080058f02512880200690380046033a8c00ba080026b0cece8817c080166910040081262657fc03242f887c01fe18787001ce080373f06ebf480486f634c00120e74a0001c0800d691df478805408023bf006b4080240307380018080023b08002c50098e9001a0b73d40028025884002457bd3c004e0808ff9002a60808003e9e0001c080017f013668806e082a1990001e4813c35bd7c003608004cf002dd8800271cf8c00160802b7b07f308806208000c76f3d6c802808218030000b4805c081300f001b2c800c080128f00518c802808629b100002480ba06261001bc0841b990000d880966f9894005a080658f00c618801808006d900574880d4080002b0807a0820a089b04028808005930bb51c805a080035557ab98804e0814d71000cf480245127c4001c0a555e300000c80b608006fd091c008088,
  0x43264400100861a89000084810e0afe180024080154333b1c08078106cb00048080392f0246c0821806d030046c0801e1303211880320a0b6c700001480580800da3015ec4801e0804a410070c8800e0837b7f000094804808011c50053b480b408791b300011c8064080289f0d8dd4821218db5800640801733013aa080181d08b0000618ad4c002408021f5005d8480020929f8000a0338dc005616fbb800040436b0000208021af0555d480240800b03018934803c7650d4003a0804339000648802a080055d061cec808408000251335848024080392300bf1c801a080065b00c2c0800608003df003e6c804e080228505765885380802dc500f498816808434750002288038082b37b0000c881b6080b95100041c8160080cf6d008c6480200804b310032bc801e0ffec000064778bc00420803f650053f08040080a723003090802a53f91c006808583f700011c8012309368003408000bf0273008036,
  0x80028703c8e882a0ab3618005c080023bb6077080280847f2f000060808a03e8ec001201e8e8002602129c003c0810693003314801802659c001027c684005a08006df0044a0803896cb900022080dabd0013d4802c08062db0131fc801e0801d1b00ec0880600bd9b800820801af3000ef4812208011830cdd508100080002f545f70809605301c01e80800c83039e5c83c0502ffc003403219c0038081d43d00008c80ae08001673ef320807c43db38000694fe9c005a09b2c8001808003970186a8802a08079f30039e4800808040a90024d48034903954000229f2d800fa0801ac9035f7c801a080004908000b55e0581000c051068008e0802d7100212480260aa500032e03390c0012080011508001b706b2810020080076100cd40801c04984800380806b05000358802434dc50028608002bd0218f4802035a0ec001c0804d51000a14803e81aa900006,
  0xbaf798000e08056710138ec802808018a72520e4815008005ad190bcc813a0810975004c4880640801bef001cb0836208001fd08003a100814d000c080085302d82c802495362c004009f4d8300000c802429c964000604bcd8009205debc003a080010d01b7e080f61a8eb400ea08030a90182a082ac08007e1004a288014cb5420002e10559400a207c3800008221f300016080c59f00065480e002437c00120801efd01862080462dc2dc0002021950003614d3d4002208002f5004f20800808064ab0005f0800a080007f080017b06b97d005a08022e1014e3880440d5bc000ac080d9f10016f880020801813001774804e023488003abd0d2c00a202af3006a40800f29428f388016080080f00504c8014087ebc001e1e9f58000ac6b88c00321a8840002a080556f0058dc8042080003b08000b335e7d9402808007cd010ab8800c080064d03eb8080620804b3b00085c800a,
  0x36b34001e080ecf500060085b8180b1000b008d49000dc7a2db800ae082466b00087c80021448180024080c3ef0037f08036a6af9c003a34b0f00006081bee700033c8002080008b08005770399e1000a04d5440002289328002a08054b30101ec8018080f8a10007fc8046022bd800060801f67000d2c807e7b4e9000de0518dc0008080b1b3000d3480c608023590ffb4880900801d7b000cb8809c0802b3300c7008004089118006608039bb004dc480aa3bf19800ba05371404505b8a7c021c091cea5000044803608001250333a0800408012b505b818802a041d9c00060800565003408800c174d2000425386ec001807026c0026650ea000340363d8009c080067f0cc900802408045c70125b880a88d7428000c080822500bcd0806c08006110cc6d8806e30652c000a19dce80038080036d0d36888022173424004e,
  0x23b6c032804c46400621705a8002860d0680014358af00028a26180006008379130006c08030080009708003f5038fa100240804fa5008b68802c12ab400100027fc00054a0984801640a2108f000010800a029d6c00b60800de506c110800402e938003208039ef002494800a08019b50023708036932094002008724400406c4bb400680e5904018c08124790007348406080005309b1f0801e118a4c004e0818c97001548806601e15c004208a7beb0000788014029c20005e0800f5b003f6c805a082e83b0001b0801ac4750c00360800a397c2fd0804c0801c4501e078803c08003a104e0c0803c0800265c1b58880446dda40002208355c0002080dd39003da880060801f1b00af3c801e08003350108b0801e08003c703262c8048529fac008a6922100064080017508002ab05af790248080033b0045c8801c041f40002001a9800022,
  0x80032b00f864803808822c700016c800a02179800480807b5f001158801208984400960805053007cc88006053a54006e0a93c000a6080005908001750328d500720800b15033b1082b2080015b04416c813a0800b2d0018088070080078d00a93883ce0801a51009a84805408000d3168b6c80ae40de88001e08003cb0bd3648048081831100013c802e08005c905a0f0802a12cabc000808268ff00008c808a0800653004e0880529de39c007a1892800060030bc0001e08002390077cc800a01b8d000662000940066a29318004e615864001847f544000e08000e506f970802a02f33c001802160400583685740002086e8800640932467000030808a0804d2900711c8044038c5c008208121930000f080a20808acb0001bc8146166b800270080006708000f110622102ce080036d0849548068053a7c000a66f720004a1a1df4000a121368000e,
  0x5aaf78003c08003550eb1e0804015a560001a080004907637c800408017f305859c80560800acf00147880ca080139d21b28c8038080148d000ca480400a670402a807a1bc001008001670c3aa4800208134470005008082100001f0afbcc803201a97800120800aa90062a4807e080004f080029302f3d9000a080008b080009701d0f5003c08035a100117c809608255f5000fc082c0080030500f740831c08071cb001a888036085a905000054800c08007090042cc800e0800f9512d258803c8895d0004607413c000808a448500004c80120800c0b3312b080700803e6300459080800607700034080067f619fc8801e09b43c008c0801e4d02bf9c808a0805bfd013d80819c080018500ce58802602590400489129ec000c08004c7045bbc80a60802fa5004038802a09d0d40056080029500afa8804204c94c009604d078002426aa7000ae048794003c032e0c0010080004308000df525fe500324de0b80016,
  0x80e8e1000130809608092ad00c6f480100802225000ce4802a08058ab0025b0803c080071f0058f8807808000fb0800335012d39001492b0a00016080a34900039c803608001250800419021649003808009eb0026d8800602efcc004608001f705dc00800e080135d017efc8028056db4001a08014b725ec208022b6acfc009e08078bf001a608058080052726e3508080035b7001540800aed00c948830e08026ef001b1c801e08178e7000370800a08026b30d5a5c80200801ad51332ac8052080b5ff0008588308080083355d5e8804608008716fedfc803003be4400420800cb30049f88120080ac1500028880b008004e10cda38807e38701c003a1ae6f8005001b8180006019da4005a1197380040080bc83000648802408000d310a280802c08015cd004be880dc2797b003de07742400baa72a40007a08005090038cc802a08039eb0021c8800608091bb00025480360801e2f03f880806a49d2ec010a080044f0046488060,
  0x8012310e91f082cc08000350c5ca8803c094df2b00002080420800f590addbc8004080083f1f644c804208057010018f0800e080154905956c80100802d4301ecfc80120924a4d00003080448f225800ea080025f3ecaf480280b21ac001a0282d0005e720b4c001408f56400580800823116b14807e0800071033780818658f43401261333f803f2080b66f0004dc8058087654001257d4d0003208001b7011d7c80340411cc005a0800377034530806830baa0001008004a905be008062174554000a0800371027f788056570af400040994e7300000c802a0828e1100096080320801387006c34801817dd1c00360724a0015012028000180801337008b9080660229ac002801cb9c025a19ad8001f602e34403aa084ac00010199260007808000df50b110803e08006df017494802a081a6bf001160800c08002593d6e28800a080567501e09c8032,
  0x83c6df0000f8839608004ff02213c81e00d7b040036080002909400080640802d9d0013688060080030183d948802a0e7ffc00125ece00000e08199af001834801c08083410024fc8042081000f003618805c299ff000040828d8001e080071f004854804e0e7a5000143d6268000a08035810007a4801e08088d3001c38806c0803c43003fc0801eba048c00360802e250095e88012080011907200c80aa08049e102a5e0801008001150cd800807808004bd019b308006071184006208019a90316c0809c08ec87f000058802e02e2b4000608109570001e0801808009a9009f908062c71c5400060800f290c3ca08028712bf000020804dc90200e480460801cc90c06c0814421979800621e94b4000a08013f30013e0815c08002dd0530e880360800af30019bc81c2080013d03ca98826c03aea0000623b0cc014a08004b1003340800c4d2118000a06a5e4001237d43000c0,
  0x1bd980014021e20002e08016ed1cb02480aa525a30001e08020ed003ee4800a080010db6d1e0803e0b86c2d0000048042080031d0c96e0805a34cdb4002a0801565017ea88126081a25b00023c8010080008308000b3a0f35d008a08005e700727880148d7f1000ba0af24c0006489c7000280801c990929a080da05f95401540802a6d00462c8048050a3c006c08000c138a2dc823c5f873c009a722fd0017a1792d4031208012c1166ed880740551b0001c5af7c8001e0800617004eb4808a080c1ff000ac8802a0802cff00d2e4804420ea54002808011590111fc802c1e99bc00126c5cc0004e8c9e0c00700803c85000d74800c0864b4001a08005c901d58880222324ac00089c2b5400240826ca10006c4805e0802d61051de080aa53605c0042297938004804d0a800040806ffd0024f080f808749b30001c081e608002ef08006a300b7f5028e,
  0x6c53ac0024030594006008083ed0005dc807a14d1a001b604a524001c081c693000dec805a4f9ba8001808013ff02a8b880060801d8707f3ec80360305a000560a6ebc00400eab1c00060800287338ce8800224edd400040802fcf00942c8030b3ca9c001e07cbc0008a0771b400f00803a2704ecb4806e2860900030080362300fd10817808000e3018c60837e244f4400a2a37be0006c080fc790003788020303838000c0801a89042a70800608001fd39260c807e02b7f8003007d1e8002808011a700352880267e0f040082080032b039a088018080158f003e8880080805579029288804e081a4c5000104807210000d3055928800a08099e50001bc83440473ec0030081861f000b148004080074b48a23c801a6014b0020808018f519752082ae4468c401a208000530a8000802a08003770947f4805053bbac006a08706a30001688018,
  0x4517000163f384c001420e1bc00185a1f940022056cb8005a19f5e4000601bb88002c08029ed005c9080720800577b3cac4800608095cf000fe080220800acf590ae4801a092878007c0802c570057f08362080014b080015b06594506220802669002fe88038645e98001c081abe50005408012080044500a71c803e02b5a0001008001c1080022d04e6010024b70ca8000e19467400040800a8103bf048012287a3000260809da50002ec80240a27cc00060800d8102aad0801e08deeff0000148012081b4f1000a7080d60805171037314802a0818d57002010805a080f2270005c4811c04136c0016080107300d9f880301cfcf8001a08021b504a06c80ae03b4680006080041b03c5fc806a01ed9800980806e3b00102880280800c310890288012bc3ff400de2e5498028a0bc9a403b4099441300001480360814f39001fc08030100003508000530e97e100ba0efcfc0028,
  0x57854001e260290004e7330fc01440a1c8c026208009d921055880ec06b3f003e808090370021c080140808249000d48803a0f8f0400ce0ac4080076080644900e2ec8006085a97d000030808608001c9012194801c08012df005c94805c08000a308006fb016715001c083799f0001a480620804f3f00d078800611f9240040080329f008c1c80200e8774001806991400760c39f0007ac3f004005808005d55e973480120838a7100016880120800a7b9e6364800225c24000400a6d400012057a14001a488a98006a0805297017fc483020805449000dd085fe0ad8ec000609af98002608021a1115c6480820bfe38003e080c3e900031c80224063c8008c04eee00018080014b03c2f0805208634910001bc800628000034b2580806c08001370334f8801808a050b00001880780836e8000c0819d170008108038080008309880080460803e87022d1c8062,
  0x800ef90192b480b626858801a20800d3d28c79480ec01aac40208080023b080030501940504be406880006c08001fd110378802a02010400ba2ddbe0002a080645d000604802a088138001c080006124810080507fcf6000640800649227478803c21eee00008029530000a2d8bbc005a080038b025d588002083de6100008c8012101560006a891774004e0800d210f3090803c080055d1a46d8801e080059505700c806208001d30872f880ac01a82005886ca0b00068080b3cb000200802e667a9400ea08000ef172cb080429eec44006808007099dcbc480be0801565022500804208022850fb5148002080678100101880520bfab400240801ac901a934808608031c7007880802a117a3c006a100002f373098804408003471453108042084353700037c804e0800b23007310803013cbd000120589fc0004080065324911480020a67600024082ed750000c88066,
  0x800a8b4db2308002a1ece40018080065503df348024080607300e7a48034081aa2f0004a480b691cc400022052d1c002acc7158002c0800449013e10800a080046904c52480380800d03168884805e0800d8b1719308026153d540024bcfa0400545f6f44004c080759100042c8020b3cb6c0004020bec000e08027af001ee8806408a08b5000090806008009ebd68930805008024cb05a79080540cbba800180805eaf000718801017d468002c08021e9003fa081560824ac900007482ee080007f1d9d8881a8080033b00baa88318080045504549880ea0c447c006808bc2cf000094803c3b050c004008014cb0a3adc8014497bfc00162addb800080805261000538808208101870002648044080009708000e988705d002a16a6d8001c0a5b40002a50235c000cda796c001216f0b00038080469d0022c0802a18c374004e034630000439a668005a,
  0xc47ab8002e1bebbc00300f52ec0006064650004e4bb79c00382c533c0004081407500039c8060080062b03e934802a0633a8008c08018a703d31080d26d2e8c01b054397400340800679080083f00348d002457167400b608d4cdb000070808403390800467bd9d400860806a7b0060b0807e14626400220e52f0005408006f71b64c8801208005ad1cf14c80140282bc000a085844d000078807808001193bfad88266248474030c08025b100eec480068dab08002288e48c001202e5c00066033924004e0801bef0036788050038f7800580800f951943588102083596300009c805401bb1c00b00801d3f16b334800c19fc6c0012019e400034084584700007880200b6822b000008800c08000c506820080300800a97006fa080060831a1d00007c800c031f9c00167f0e30010208ad6ff0000b483ea08008cb0336d882f4,
  0x8016930855c0830e080273700067480120ea380000c45e5a80028689e38001208008510041dc800201b8b0001c080021d36fd08800c030960006208010e727f86c803a0819cd3000198814608009d90f16b480ba0842380048250d4800460800fa30072e4801a14a4580048080298f0115a8803a08002f90092c4800602428800421479540020082eda700087480e86d683c008a090ea002cc080074b0028b8813008000970b13a88020260c3800be080177b046e6c8074075e54000a5c1390006804a9e0000a01c52400c60c1740013412a22800ac04b18001cea8297c001401e0ac001e0800665595180801c08007131100e881ce08000653f1f2c8044182f440006080006b08000e90e3909001608006d9045a748032d0397800b4086ffdf0000a0800c0804fd9001628804e082442100015481920800bf500366882aa6a7ff4006e,
  0x416d000380801fd300782080900800b031883808082035904001e110640004e021534008c8aeabc0030080175d025c1c8028080038b6d439480720819c13001968801426c5d000280800a5707c68080bca5ca580096080011908005170124e5003008052ff000544800a51dea8003c080025919adf0801808000df080060d014041000c0820a650012d88024348960002a080933b0076148728050bb40030080018d04beb4809408006a30895448078080009d08002cf047cad0020088ce4002802c46c00440bed5c001c090e835000024802a01a9a00048023850002a080098f0f6714800608000674c30b08008065aa0005208507b90000b4801408138230014148084080142f00245c80303049f4001c080386501a6348074063a3c007808000df03c5748004590f640014335fec001e080044500d6f0801608757990000b48090139b0c01760b622802c8080436901dad880b4,
  0x6f684005a08007d3007848801a080010d0619c480660810a75000de880181704e8002e041ab4001e63d5300032084de510003d4803a0801ebb030fd88048080121d2a370880500802ec3000e3885e80a7fc800c608a32c008a02efd800360806b2300cdfc817a081092b000398808e08050290010bc80440b7b2400160800751001fc8804e080006d07af1cc012092e2eb00001880180803a7900e118801208439b700003c801e08035a1008fe8800e08016eb28672c80a03d155c00741fd4d40004495ef400261aa02000e8055950009c080043f23bc98802a65f8d400440d4954003a1e13f8001ea3c0ec000c080009503c294801e11299800020810e7f0001c4869c08839f900001c8114164554000a03a980003c080019900f8e880087c7ae8002205340c00500806f3d000554801608030d10119888014cfd040002218d26c0036,
  0x8002650171e480022b1e70028c466fc801d408024f70ef97080080f82c000184c6450000a080fb7500051c800808d89c0036589900001c2a2d18001e080083fcbec5c80d2083655d0000a8800c10000470c2f70800608042e30093e480320804a5d00ef6080d203cadc000466acbc00c2080020900c1d0807210279c006c3a20140066029d08000a0802d9d015e348014082fac0010591e64002092e0b4000a082e9c1000438805a0800455004ca481e20b6c80001008002cf678d20802ac6e79c001401f5a402e6a21d28006216d53c0084080629f02230481ec02756c0006109a780016080003d08000a7ce0ae50060080151f00156c801e03744000cc020ef800d408010af001d0080fa055f2c000e08052970027d080d608005650201cc8026083eca500011880226f5034000808026651059ac808e184248004e,
  0x80042502d08c80540804e190008748012c3bb000012086ab95000104800a08002cf00ab188080080ab8001e034e4c002a0802c9f0395f8802208023ef01adcc804401a71c00820ea1380030516468005001c8680028640a2800620804e8b012b5c80100800e27005f348026441238008a023f3c00c008001e70c525483a26296500378028d20003008011390019c080160800b8d026c64802a02cac0001408006c50dbce8802e08bcd40084080101f0052bc806c47246400020801c19035ae880ae10246400402a33cc001e0800f0b124740801808003e5019a10804808000b5045c0080300804d330356a08024023bf80056a63b2c002803fe64002c044734005208001010c7920803074fd00003c0831f3700049880ba08009ef012f54800e1cce08001615309c0014080035b1b038c803a08026350005d080380801c73103b408496,
  0x80062b374afc802a0807385000498801843ff680032080a54300127480481882c40034080006d1e08c480b408016e1048bdc809c039024025a080013d00d1d881980802ed302add8820204107c0014a9e96400a0041ae4001e0800277026b8080420d611c001e846cc00006080043f02679c801e1ad1980036082b271000144802a08185890007f880ea0802e5700140480ea04c170000608008cb006084800e259768007e0c63dc003c081674002e06592800020801aad000a7c80a21dedb000240801381000c08805a03bca4004e08001cd00e2d8805408055a9012e50801e0b7e3ef000004810608083650001c8800608001150af79486de080ebfd000180800c1a4ca8002c045d100006105c5c000a080023b3c5190805008042070018b080783aa3e000340800b152c4378808c0800b2d00dd60800a0800bcb002e8c801203e238006c02aff00002,
  0xcb66ef00000480e808000ef12f3cc802c08008e102705c8024080061f0062fc816c0804c79012a44802cb7392c00be5b97400368564730000c56559800460800305004d3480060841b910000c0800c037758007a01e61c008408002ab0128ec817803aee401c462e57400f6080047f00590880060800e1712a4ec80288f0f94004e0803f910007b0803c099f78000c080009508007bb021cc100b4080080f005328801e041f9400261d6290002e10000350672cc80c0080006110101c80260ad0680090026e78004225b514001808348170004e4802a03e68000720805f5700a39c805408773f900005c846609ec8750000188164ae87a0001c0800b23009558801e0807f8d00fccc804e080021d34701080781f9aa000a409b78800c45217f0000c586818009e0813ab70006f4804008014e72f23ec8038235b2c01260820cc3000400803607afec0004,
  0x815b4100012c828404fe14004e08016eb005f60800c08069df000c38803008123cb003c88804c0803347001a7080320b71dc00c00828213000dac80ca60b95801fe08103db002dfc801a080243d001a9880ae0819169000304803c210b8400300801d21022204803a664b000150080065302dc6080421dba6401bc099951100000c8132030c0002c4080156500127880324564dc0042082e579000a30801e080074f01f60c80060924d4d000028803c08021490e91b0805a08002691b808c804e080120d04558080547e5eb8000a02217c000632f0880050081a1c50000b88054084ef8f0000d080e8727620029031bc8000be036bdc00b40783fc006644f3d000ba59783403200800ae50019e4800c9f491c000a1800007080003b2174110030a518f000321313ec007208000ef08001c10f27b9004808cb743000068807801d158000408067450087c080023042ec0030,
  0xa8f53b000008805a080098f193bbc804258543000180456e000220801d5d03fabc80b08258a4004208f228006c08001d3dbe420802808002ab008f108018138720006c0205f8000c704b500014032798000a0801e3d00afec805a0800089029a0080021e0c74002208a3abf000048803808082c700027880280de49800fe0809113003614825208024b5039cc884840824e33000810801a083ed47000184800608051b9005f5080641468380012080613900057c803c508dc40018330804001e77f7c00044877b9800120804f07008bfc80700800185172014809808006bb1d24a480060a827cf000008811a54955c008e06b8080042080183505039481223343a0003cb90998001008003f1005688802c08004fd08006fb00547100540849fa5000188803a081c98700065481b0080619d0014ac80f010e5f400620800f5b015c7080dc0800c5f020c888120057d68002a,
  0x800107080048b017329004a038674003401db1400124f3d5800680805afd006808803c081057f0006d080120803ab70083cc805a4309b8004008099d7000b288060080010f099c7880140800481007030802a462bbc0010040a0400841000011a0790480080ebf34005e0fe4d800208cb50801205349c80570081c4dd001ac8809451a980017c2332d8002a148574004204aab000f00801d7d003f708004196998006c153db000060800829002c7c80241033d4000e08023e3001880802e0296dc002409ce64003c0b2e6c00b608b568000a080bd4f0031bc8008b7956c0018080101f010ffc800a08005774568d080540811c1d0005b8800605cbbc001e08012314249e081a0112ba0054a08062650185f4800608dcc000085c1d10002425ee98005e080022300833480500b60b401f00800fad000f548032,
  0x81912d00086c81b40802345002a2480080476240048082d3910002a4801c05d72c00620800cb9428ba081620801d89000c4c81b60800a31005d1080a604e18c00d40804e2b00de44815c1dddcc00520b72a000900803ad50006c080120816d7100069c8078081384300015c802a0803fcd000678801e080243d0006b4800608000a3040dd080200801a3f0d795080d0462990008008014b70042b080d6090a14012c11e68c0188083d9f9000404805432964400280801a8702c994800670fe480024a5609000e676477400120802fd1003b20805273f7940032080f8350001b880123f106c000437d49c004408002cf08002d70069dd00289bcc4c04460a9ac8016c59595000960800dd5004494802a0800557583590803c0800119018c18801e08009771c7d84803008013d90028d4800608008a501dfd0800e025624002a08023090006e08028080014b9f051080b4080089f9e55488018,
  0x808f65009dbc800e263f50004608007c9005bd48012766a4000120800aa900f12c801e0c3960002c056e48000a08352c1000444800603478800120800107032f34802408010fd003b7c801826385c005a0807169000c48800e17b81400160800049080018515237100068b28c400e44c199400185d4ee400120801a51116c2880f811b808000c0801f750191e08022031ee400080805815022e04800a080006b08000b30538c9001408f770003c047398028ca8fd800072124ee400ec1c6444043c4262dc001e0802bf900063080600802ec10007b0804a31628c000c22af7400520800709004200805a04af040012080d495003228804401d4e0001608081bb00029480200802d61003dac8012080510701f81080180801ae3000da08036080014b080065300c17d00182e371400120b91e000040a3c38006e08004930111f48040218244026c,
  0x800c07001d7c801e080065b3bc538c042d479540050637e04000618a6e8001008037ab007c3880448a0ee00016080009708001fd035f35004813b63c00141ff3b4006a080e1f7001ed881e20803df3009c2c822806244c004608000c52b7e6880240801ec7001440809008763e7000120807808006a317841080500800eb7127c70802e099548500000c84a6aba088002208012b301e84c801201a4000048b1dad0000208013ff03ac948010080041b045ccc80081eaf6c000a080013d080058101801900900807ea700cc188026080019104b76c801e080ab0b000280801202eba4002420c62c004c0801eef0297fc803c08002a500e04c8008043cac0034417774002a9cda28001e082b60f00008480060802821004ef080720801c2d00e3ac8008ccd86400220819e1d0020b8805037b05800d00800fb5010728806e44ef640576021bb001e0029270015608d4c3500005c801c,
  0x8000a3082fb48052080110b011b6882000806bef00ddc884fc0800a1f0c46808002081495f000214802a080033d08004a3006bd90004080031d03726080561fe58401a208d946b000030817c114538001c0438000050083ab5f0000a08016080011978840c80080805e3100f8fc80181eece4002e08000d3080013d0ac8790072277b0c00b4d5042c001e7245f00008147400004c5664d80024024960001a3c790400f009ade400280801b2f1509b48032082fff50002f8806608041bf03c54480340803ae502469c806c6c5b8c0020609544002401f69400280802beb07641c803e09bbb3700000880c6080a649002594803c02635404c8080b1f1000be484320801f9d002f0080280800b7b06d230802a8da644003008010510025a48020054d1c000a6449e8001e080023b01a004804e0804fd900f5d0801a0802e1f020fd4800408017230036cc802a08003c74e7140805008000d308002a1050e610016,
  0x810763001fbc801e2636b8006008042dd00bf588020080299b000b18800a083d36100003c801e0c4ab8005402664000120804a8f00e5a48044a0a6cc009608115ff0001b8804603440403ce924a40001c0800655022d8880de080500301724480080808af5000be4803c0c693400520800151031620801a0b63b4003a0568080090080010d01ccf880480877b7f00004880a802d58800082cc798001808039dd02a8a8803a0802b270025a4801ebbd2c8005a080dbb90073bc80260800557028f78800c6a7d10001e0800985d50014801208004c100ded080780800f0d004a60818a08036d100a344845008003b301134c80ea0810d3f0002b88008678dd8001c0815f2900033080140805c33008fa8802414f92000246d4db80070049698005c08006c500278080405d3000000c04bd98000815cf8800280800acf021d98808614d014001201da88001e,
  0x427bfc0146080059500803081e6080060d801394800a4670d0001849c9e000420800fa31cb3e4801e08259df000d2080900801d63001380801e0800053280b24c04a22f0d0001808003d7004480801c053688000c0806b89008eb0800808002f51bc9208054080c0050029d880f617f674021c080152901f23482dc08f67eb00004480483a26dc004608006bb007980804e33c7ec00663c2628002c080486d025dc080160c1b24000e14f008007608002d700531c80060800c91001c80809803395000400ae1b001080800095080013d01ecc1001ac82b6400103892bc003c0802665000f3c80440812c47001154804001f5e400480800679021a74800e080043f54f340802277c22c008c080b2b700754c813c08000b30533dc835c1dc4f400ae0cf8480010081351d0022c8801448cbb0021c08003fd38f1b880ea082114900025c819608000e59a50a8805c08000a708000c10167610016,
  0x8000df0124148096080001730c1388360082209f00037880024ee1f400360cb2e800ae08059b300dfcc800a080067911d4c880bc0800137083bd080520e03f4006e386b30001c1000061c08e3882c6072fec01ea0800ae50063d8800e0baeab5000004802e0800d550906008044248ba800480805cf9000e38803c080091d0045b0804e4161ac001008d86400420800355012930803e083a55b00013c803c0527bc002e09f96001b808001eb2a2e9080c00800e6b006d10803a0f8fc4000e100001f08000430e2ca1008e35c0c4000808015cd0014bc8064033114004e080024b0b1030805c0819bdd0016188012c5cd1c000a080112710f86080180576f0004e79ca4c002a08791ff0000c0804208002dd713f7c803e0a2040005a0b8ffc00820802fdb059aa880f8027358010208007550800883002b4d036a08009496609c0809608004550281ac80ec342454001803013c0088,
  0x801763000fc0801e600654005609161800520803d7b004e54801a08002d7b205808084069b68004e206a2c000408000fb08004690118bd003291f5d000287669e00002170cfc00060800329046870806408040df0007f8814010754800e844f6e800b60a408c00280800be95fd90c803019401c00560800ffd3fbbd0812408001a3080026b010c99015e081aa070015f480360800035080008321a3c1000608000df04ee6c80520925dcd00003080b60800d034e2f5c805402929c01b00808e8d00850c82100471dc0064080079d06630c80145fc39c00340813fed0000b4801208151b5001b0080060b420400ba0800035080003d0b0b81006c0554b8001a08002a10075ac8018081dc5f000a24800a080fd6f000990801e4bc414002cd35d5401328db03800f402c73002c6080741501588c8058080092f006fcc801408000a30445fc8046080692f0005a0800c08022a304b048809808008a55c89488022,
  0x207dc008e28ba5000806930b0005a0804c010073e481c001d484000e071060009c8ede8800400800115053e388008071ed8012a080067f01cd7c827e0800cb3003a18806a0804c61000c9c80ba08001370486c08306088c440038080026b080061100ba7d001e0800aed001bf8801e080080fa07d8c800a0244c8000208247670003c4801202c8d0001c0801c4b07885880366de09c00020397a8001c0800d03004ef080240800a1f002808800e081c3030007548028053a24009e0800cb50229c0814e0397bc00422626e000620800f3100196c8042888ba801c0080151f16bf18802405fe5002c60806a07000304819e0800f073fa168806a08000a308001a52107bd00322f9ab0000c0801f85009628800c0e822000b208020fb002d3c818817216c0052080c3ef0078a88024078f00003208031b101ffcc80b41c8fa400160f6fd801b076348800b4,
  0x8056d5006f4c80100872a39000054802cacf81c006408003e5044d2480180800a851f083c810a74c69802f4d962e003f06aff0000e420843800160a0157b00000c80080bfb1c000a098e68001e15255c00860680e0004608004c7a8ec6480080a97d400340800ef900a5e480a45292dc0082073fb00002725344003014e3840066080033b38afe0801c08002c50d8af8809623c9ac0020024554001c08a826500005480182c6b1400a2085664d00009080360afb3c002a251d9003601436d0001e080655f00a07482340802f75001e6c828eabe43000600a6bf0005a080010700f48c8068080010183bb1c8006080012509fd40802a0800b5d001964804ed2b510000a080137b003dd4801a086382f0000e88018783ba8005e04b6e4003e08023ef0045a0801ecf4a8c0042080037702e360801e080127100f71c800c,
  0xabce1000d45a7c88002209657bb0000248218080af5d00439481de0802b33027a688032d0f904001806349c0120080084100260c80f0063e5c00120802615055ee0823e03293400484741440042ba63f0002c08af4a500005880400fc258002c0d4fe0003c080a9310003888024080017b1efee0806a080cc9b0038648024082845900038480f0080ba7900af8c801e49a868002002a51800420806e450002d4800c183a1c0028b459c4011a080017521664880e608003d12672b480d8081e0c50000bc800401ab1400a808004eb3592ec81bc082664500006c8170061574029a03f17800962dbce400040809e2700057c80e413383c004a080094d0620d880283fc01800aa9a4fcc00c47a4414007a08090df00018880060b8ee8900000480ac08305450000b480020810c4b002bf080640801b37001ed880f008013c30016c8804e0571d40080,
  0x61fd8000607a00c004208024af001108800a3adcac00720802f41020b80803008002590800529012ea10008091690000a0b5cd4003601eb10001e0806221009dd4801a0fa5a0004808afac5000070801c3696d8001e245c34006601f9b001b815e7a001861ee4dc00a8140a14000a0804c55004bf080180800779434ac0801e092c94001a3bebb0000a05b2fc002a08018c700a338805a04c404004808040db0012e4801a0802921004d3081bc080a91b0010d883760802291004bb4802a02daf8002406a6b000060800fbb0037ec805606bbe8005808054fd007ed88002db2c84003a08005db03a7d080660820b690000b4800808038ff008e3c80600815b330000ec802e080157f003e5880540806bdb002b5080ea6eabdc00aa1be54800280928569000018805408000fb00f99080f6080065306f9cc80c01dffc4008008073ab00d7d4800a,
  0x871b8500003c80260801d9f0056488048073bb8006408005d504bb40806c08021950281e880200801e7100cc388054080025f029980800408078e500055880187e0eb800420800a635469b4806603220800081f2de80072057614004e08006bb0382e8814e17502c00f8149d04017a25ca38000408592000780800175031d1080360e604c00f00659f4003601f4880174080007f0800199054b1101b2045b9c004208000b3105f08801c52d8b0005a02532c00060807be900255080c208013691a2fc4803a1182a8002002c0f8002ea5a86c0014080094d0020a480160897d800440808a0b003b00808408e1ccd000028801c0ddc40002c08156f5001ac8804e2eecbc00a802e7cc00460636300020080096b007990801c7aac7800660802969040e84803e080b33f00377080b408007c936c08881023037ac02dc080e4f500151c8402,
  0x8058f1005ed881a8080c06d0019f8812208026cb007ff48022080125f0bf9d0801404a338000a081ccd5000204804a080178d0037c080880a44900024209d78007e0edc9c007a27ac48009c08000bf152e408078415cf0010808010f30010c0819c08072b3007068811c651a10006008009e300233080540a6d7270000088022080675b02091c80c0080025903a62c80140800e7d001bf4804c706ee40066d06c3801a40800dc9194eb0840e0802513000654808687aef800301b44680010087eaff000048803608005e731463480240463bc00020800287031150803003c1d000425a6ca4000a5ff9b8010e083a95b0001d4816e08001a5011580804e0800481062bbc80320e2480000c03068800a803fbf8001814d398002a2cd934007e081037f001928802a0808acd00086c805a0800cb90055108190080046912e9d0807a01a5ac001206b098003a,
  0x4800002910250c06403acf803260800d2b797324821c44c69c00065405d8000408000ad08004b10532e100120800b3f7f40c4800c05658c003c08002f903e6048006598620001e03fad40050080d15700035c803a06c15000060c846c00c62725c8000808118fd000118803c080007f0264d08096175d2c00d603655800a408b926f000070827c0802581007438813008e11370000188018404da80012029c34006e0800a9900c5f8802208004fd035d3c801a34f2b00096080045d01ce1c8052033780000608008a500534c801a08007e1007040800a0800199163e6c801a1bf50800be080268f032d0c825a081c003000cc8820e0800ae5024654800c194e5c00d2080048111f2b080267ac0b4002a0802ccb0054b08004080014b03e6b8800e0b8684005e080238f06e5b0800608007cd43866c80740288dc008808189d7000a14805c109ccc02381fa07c006e,
  0x9e192c002408028bb0013f4802e08002870076c88054042870000c0f7698000208158c5000b0c808208097490006f080380308c000460811e5700027c802408037ab005b748164080006b18ac048160083d2370003548042077ca0027008003370051008326080244300268c818a0a7e2000320800fa3002744801c08004e131bce48014080f8d700058c80180f78ec008a080004f0800067bd0819005243d0f40008a01c74002a1930100028083acc90000c08008080a24d000350800604787c002208001b10800373012d21009c04b5b8000e05be0400840bf0271000004812c1fa7c402b831da9400166b35b00012080300d02dce4801e44d270002001fff0001c080013308001a300f169005c0a340000d2022a5402ee08011ab009c8080a208031a900092c801c08023bf02a7bc8060041e8c001e08119ed000138805a0806c9b00117c800c1ef8ac003008052b100192c806e,
  0x8007b500ec4c80060800071080015d055141002c0801051000ec8805e080af7500318c803608000f1028d40803c7df0880074c9a46000c008037070086608046080463901971c816a0806a9100ab8081f0019920036208021f504643c807c08018eb0608ac8018cf3594001aa70d80002e04b1ec001e08002a50800859006ac9002406afe0003c0805387036c1880ae084497d0002c4806808009719178e4802a320e88003c08001a34024f0801e080788b00170c8064090f24015c025524006ebd6b08009a0c2e8c009e08000ef08002f902f5590004159f60002408004ff005c588026103d3c00720800355004f48808a37a35c05ac0278ec00ba01dca8001008006f70040988038188af800040801b550048f08050081fba100067080241874c800162337fc0014080539500b294801608001750140b88030080391d02a2e88048083611f0003d8807816be280012585bac0014,
  0x858db7000180802408008f90384788002170d8c002e080028d08004250151390036c6699c00b42592540044085a0c001e08069a30008c081ce08005270176d4802e08000c70364f882be080139f07cbb480a8054c0c00de080ab5b0030c0803e0804505004ae4802e08020e701462880fc08014753365d08054080001311ae28809608009efbb938c80920399b8002a020474001e083daa700051880c602a74c00e8080421f00063c8044080015d08005c9015d9d0058200ba400ec080746b000b44801808007eb00873480100802c57000e94803660624000aa080183500acdc801e019bb000c40803ebf04825881dc0800b7b4817f080040811641001638806802cd28007e086e5210000348238080026b05be9c80420804c990054a8802a4f905c000c027e94001a0806f83004508807207d33c03120800b11c0cd0080460800a3900ec94802003910c008e0361f80008b2d518003c1710b00022,
  0x800647003748812c08075d901b34083e404076802e6083a4c500005480140800dc920b6cc80520801ec50f56a080540801cf3001b48801404c5d000468405ac0002593a800028080010da320f0805a080036d0553d4807808002ef029b448008081080500029c80b40604840004a3ecfc001a0804e950119d8801608000610a54ec811a082cce70001f8803c080040901530080a20a334af00000c801e0800047080006d06468100180800b993caef08014aa051800880e15e8001a08001bb167b3c801208011d7010840800c08002bd2f3168800c080011902a7d08078087002d00002080be200b1400624128a0004008011e706c1208006080262700387c80200806845001174809608421e500014883ae026a8c02ee028750018cb10328000a0ceacc003e112708001e0803cdd000d24801c080015b00b9dc81920806809002b5080560382cc007008002cf131fdc8008297f04002e0802921009f78803c,
  0x81880b000128803a0800fef2d2724808a080201100ba00801e098e72f000024802010000297a63cc803c08011a52e6364801c5c181c007201dd900012076584006e0811ecd000910804608003d700d23c800c02a21c000808057a902f92c8066163b70001c080028108005c900dbd9007a0812659000c4c81aa98a2f0001808008bd01c6c0807e0ca84401da080026928597082e62d048c00c6080013700e8c8800c55c860013e0802897033d8c8042bd77a000de108dbc000e080046309b4c8807632c64c003e080422f055a6080400800151056e20801a081f10f000314801c08491d10002348080080139300805c801802fe24000a08013c301971080b42051b800327acaa4003a092790009611b38c00020804e2b0209c08054084fddd0000f88006080026521e41c80b20800059040e78805c081000100031080300d09900060618e3000109d5cf000380800239013c408054,
  0x220944000c69ac440020d6729c00461b02a0003265405c00ac021ccc0044080153d2407b4800608059ff014930803406fa68000c01bf9000560800fd91401648018080109d06176c803a080011b020d00801208001510d011c804208004eb007d5880ae0804fbb023844814008002a101997c82983985a4009c0841f810004bc816a080f82700014080a2080050b42ab048204038584002408007db54227c808208008a52c2fc88060080085100985880140834255000140808e08058c70003b4801478bdbc001e080470f0086c0802e041a0c0032089a0e500008080b8080164f017df08002da3f5c001e08003df02eaf0801809b7a00004563d18003008015f700859880181f570804560803cdf02cd5484980802b3f00056480e42108c400146174ec001839bf2400280801a21007674801a0801a930033e8801e0804c93002ac480480800649448b44810e08006b9002620800c,
  0x8fe2e8002801d9b8002618ff8c004e080017f0867e08118080006b080032b024db100302796f00014d21c88001e082cc2f0005bc802403b65c001c12288c00023adee8009011d17800063c3434007e08082df014500803008004fd08004ff002d2100de39baac00124579c0000aa48f5c0042080207d006c78801a34d71c00301d6eac009a0801c4b00b0a081140801ea1021378822808051350004388126080d1bd0007d4833c18645c002a123ab0006e080091d0a9c4c80420805c510043d0808202790c002a137808006e90af3c002e01dd60007e01a39400b008008ef3a5e4480345ac4ec00020756c8009005ea18001802bbb800066a861c00641c395c00e0322fb40244080c6130003b483bc080c6b9000844801e0589180024080085f046fd0807c4f9848005608017e900fecc8004,
  0x80018d50259480820804adb0003c080120801e0703fa2c803804b8ec00900ba8da3000004805a2327f800066e7164000a085008001a08001b70800469027bb5000a04e1b000300fd710010e0b244c003208127c9000d10803c0343d800100800175011b3880120801a0300570c802a08000e505a30081f8080f7ff00033083f8024ce000a808002770154d081ce0802fcf0051ec801c52b594000c080020b080044f00b0c500b402a8c4007e08003f101248080f20b2d240010080127d017e74804a0f38c800a81aef28001808000f11104c88028c5fec800125eea8c0008c57f7400120819f5b001640801602aabc001202c0d000180eb740003008000ad600ae08170089a6b5000100803cccd5c800461c796401fe08000830800371073e010548088a8cb000050801667539c001eb40798003c023c70002008005e70049f0803a08011ab2062ec8002,
  0x807c1900022c801c080201d0bf16c809e026fa800180b3267b00000880880801675005bf8807e080100f0d833c80ce086010700019080fa05391c002006e74c006a0800f4f1f2e28800c08015c1001770804e080059f11aaec800608001b7a52f88803c080af8b00015080141558b80046080cec900104483bc0c81a40288080005902b04c80ba08349210003e0801004434000080beab0000608006a1bd6b9c8012a15a800064094503100001880d25a969c001208001e7017bb0800c08004e1004248805a3ef2bc004ea2ebf8006208031190298e4800608382c90001d88018081e5170000e880700800d6922b7f8801e16c164001408009d900175c801608103a30002e880240800e71003a508048100000d1c32c080e4466368000e04c8f4006a0804f810003d8801a0398bc000a0801d4101d940803c080b26d003258844c0800b0319a17082043098c801b008008dd0091e880dc0e6f100026,
  0x831525000190802202bcec000e083e4910003d0804208018d9000b0c80dc0804643005904801e080091d02626880140806b05000490812c0a80c80030111fb8002825f518001e080dae9000534805c080015b08003df014c5d001208006df445810801c0802e07008d18801208193df001ac48048083d66d00029480300b63c401d0080022d00ae04800a29025003369516b400380801b2f03fc6482440800595069384811a0806d2b018138801286b884002c0369ec004e080052f0f4040806c0800d0106132880963a393c000a08015431797d8802a080008b37e9b4809c0800d0f02a87c805a849198002a0800755013e0c801406f5a4004e0552500016080058f12daf4802c069d940054080a8e5000c7480c008045f5015d248064080388f043b0c805ca0973c002a2259d0026a08002930ebc3c81cc050994018c02d78c007e081485d000390802c0805b490058b8807e393a4c0030,
  0x8001152791f880cc0800cbb036b40801a080095f01a9e4801e080222b00805080840801e0b08c4888048080013d08007c300ba29002a0aa2ac00300a208c001c0257c400260db58000400800251007200804e08001afa65e648048080017508002cf047de5017408002a54775f4808c0800fd1008ddc802208114f5000270805a0816c39001ee4809808076c300026c801c08021c1016764856a3f88e000a40446080022080085f0bed0480080800b6500206c8036080529301c468807237c78c0060033bd400d80808a1900079480701289940020033c4c001008018f500201c800c0678b4000608889090000608018a3e090002036869000062977b4000c03fd6c0012082e88000c080bd9b0030d08084080025900d208813c0800b89022a1080441a9228008e01b6fc0692088260d000038801e08147c70000f4804684e100004e0800a9f00d7dc808008025b101e5fc80223778e00008,
  0x522a800327ae9540030066f1c0016059f280020087186f0000688010080f72d00160880080c9668004c0800c83005b508024080011500ef888044080107b090ac08090080051100af608016080067f0888cc80960825b05000138807e1717a400863457c0003013e220000c1007c800be14d2ac0078080055d12819c815c08065a100a4f481740c7a1c021c62454c027e08bd16f000038807e100424001e6340d0014a17123c004602dab0004a14caf40012080067f061eb880341629f0005a24aecc006067a2d4002a08067370002588008405d88002a0645dc003037f5c4000c0804bf101a41480660242e00058080041b03d3b0803040a9d002fc088f48051a08220090010bc800c08099c7003f84800c08018d10ff5ac80321b13d00034080015119a1d88092080276b0046648054080a6cd004afc8022,
  0xa588640034080017b0198fc8036037a88009c0800251008f7080180800cf129d300801a0803b89020a9480223ca3680008040e580012080037303c424806465e1f4007a0f2ba8001208115f10001cc880e0d1568000c0804b1f02694080da0801a4d00151480160800a810bbce080620a772c002a080565d00c7e88094145560000c0800a99024d08809c54e0700044714cc800100800ce3003d08800e05398c00105af4a40012086c9bb000108803c31cf500002154e6400126fa8f800a226a8bc001008008db12771c800e0803f5f0070d880241d5a600016045b4c000208068170002f0801008054110002d0802c04f3e800820bb1dc0062a72f70000a080055101bfcc80e60801a87123f10817e09f804063c2000005b8b774c10e029b80000e087e5b1000034805e08000bf0800527012bb9000e0c13a6d000004806c0801319036cf48016,
  0x8048ef0019c880620927c400048a7aac000604b900000c18fdf800260dfb2c0028c99024000e080099b00a1b0804808031d50198e080180d14d000a2080357d027efc804048983400a8080017b01de7480060800d2d27189080aeb845bc005004093c00481220740054080019100b7a480ba5f2588015c286ff000e40810963000668801609e184003c174b9400322df5200094a231680018c52b1800aa080013d021974809408605cb0000cc8458080a9bb00146c82200800fd100879c802a0800065139548802c07f390001c08061090002888014422450001c0573780078081819d0007f8800c08122b3001830801211853c00200805a8501307c8058080015101467c806e970360007c0800e4b0089e880241b2a60004e452844003c07041c00506d3aa400060801343001de080301742c00042,
  0x23bb5c004c081883b00087c803c072864002608029e3000da08150b8b7c00016080d3fd000834801208002d70079b08098195640007008002e701566080da086187900006480f40366e40036169a28005610270c0094ad697c00d408c37f700005c8418c840b401e26a4998004205387c00222182e0000605b3740002082093f000130802e08263690000cc8002860dd0006408011390047b8802a10000651e8904808c295a8c006a027408002008005cb47b828801e0337fc000a0801a3f054fd880360800c2f03633c800608002590067208036080029301251c80681a356c002208003b9016b60801e0863ac011a4e1770000808005b3012c208034082b1710002b8802c0802cff034d60804807ae90083e0372e4004a078340004608064c101409480563c953800180871ba9000068808a080e98300131c804c0805a7f0004bc802a,
  0x223ac004e08033c103e7d08052064e6c0072ba12a800740c2c00003c08002ab0800359007a4900d00495a8003c08001b700ee508012085471f00030c813428053403300777bc00f601fce8000a04185c00fc0801c3d016164805a0800137042a38809204c5ac00220cc5d000423b83d400ec71b25c01080802ac5042f74809a0e5d1000a2562b6c001e01b8d0001a4f838c009a080690b020bc8801a1bf97c005405a03400c60800d0123378080ee306ccc001e0832ea9000078808c0839cb300019080400b85300300080a0b500399081c8404f4002181f3250000666cca40034080030100c0cc80380801f8500137c8060080296f001534802e08002a501c4d08054097a280054080163d0039c0806e01d50c006608260d700048880781fdfd801180800359020d7880020801591002504804e027f88004e,
  0x1fd2400dc08002e31f0fa480020a142c1000008807611dec4002ab6efc800480c8838002602bd3c001c080a35500029480121d2260000c176bc8002a0800b5d02a8ac803e04fa0801b40800ae500537080e408001f308005d50081a9027608789c7000024815e3347e0002e0a4c9401682777c4010a0800b6f00f46080160c8ed4003e207b68002e080008905f7e480e00804e8b000c1480300802795002d5c800c09d84c006a08030cb000a5080e00802eb1006a30800627fed4001c0802f270109ec801814b50c00140211840030080992900049c800c019dcc000cd00abc000608306cb0009888070080044f1e65e880fc4841400162c57e4c01d6081402f000ad0823e20cc1c010208055fd003570813a35e8bc003c08032e90389748012164240000608031b100103c800a0238e0006eaf618400781937fc0024,
  0x412b9c001a31a9f80022080042d1de884803208013450044b0802e0810f5b00020480063060d800540800ac10444c0807801995000ce02cf24012c2542ac0228827a0400a2080d29d001808806a08031d500227480301889ac00240cd824001408000bf0831d4801808017f320e0348010081e0310001d4804e271248000207c48c0010b3e14c00120b29b0002a0804f6d00030c802a08005d134edc880380803bad00059882ee022dec03f64d8c9001f20c96bc002201d86800300801ca31c81c8802408002dd008f40800e080050b0132bc80dc08014d500132c801202f9b800080bfb18002a08012412417748066080040714b3e8801602b52400920804b6502b3b8802808036ad000e88801808a84a9000018806e1ae214000a08001510482e88012080c301000954803e028948002808000c186ddf880300800815004ed880840f93000056,
  0x808a8500ac4480c8080cc2b00076c80960800aed006d60819808003a905c630802a08006d3046c6c803408005150a3cec801e0e7b280012080013d080025709c39d0036199b18002408005cb00816081b208002c500766c81ea25774800542fbbc000860800ffd0032448052080009d08006d9028bf100e408427ff0001c880087c90480022080079f007eb480ae2c059800380806f1f00311880d62d726c00f008b4c400b069034c000408435a90001d4802408c43eb00006c801208009e30238f8806e080cbd100014c803c080010d02927c8028080082105199c805608013910f951880cc0802e6f01322080ca0277d40008080059f052f34812a08009773141d8823c080006b46bcb080be081fac90003e480440800eed01d3e4801eca1c5000280800bf503ab60808c080086948465881840231c000205f780000160800be12bcecc811008039fb026284827008003050147ac802808202210001bc811411b4040006080830b0008708012,
  0x80835300ef34801aa51688007208001b13ed29c8022160c5000120800a99001914802a5f0358005a0800137080069d011f4d00020801f0100e680819e08a916f0000448004080112d0080c4807e0802bcd0008408020080240b04e200818008003352b090083f6080007102fd5c828c08007c90816b4800237e908001c08006230c68408018041c7000308d22b0000c0800883016998803018aa5800600813c0d0004688086304f34001c33acd4000208366350005b0801c2000005080006b7764d941024ce984001a052ac000180801a891440d080040801069009138802a08340ed0003e4818e01d39800100834e47000108805c081dcf300014080300800827001ba0806008002f9005260806c08094010058b881c003f7c80032482d4401440beb4c03fc087c3a90000c4804c080065b005dfc800e0810b5f00233080060805db90006a4801606da5800060800b513cbebc803c9fa5840002027970000a,
  0x1550fc00600800d21002e6c806608113dd000460803c0803daf0495e884e60800a930015d482e802d934000c3bafc40040080079dd53f3c801a08013370067c0800a080024b011bd4803608331b50000c0801eb3097c001a080020900d9d0800408259bb000a98810e0878c4000608002a171e260803e119f14004208049e5011aa08082081e59500015c808670b77000480809da90003808046407ba4000608002bd02ed88804e080151100621c803c892b24001a08035dd0205a0800408006f70dff3880182e0c680120081a177000528802a0814543000b6481a40381b4009e080022d009290809630d70c01a8042e040302080003d08000b54cab91007c062028001a1486840018080765500803c805a0800f7f4247c080d20627ac002e080204702c7c080120309b40042037338003212de340016080f0bb004308802a216564002a08747010001208036218f3400b4,
  0x2824802060a1ade1000014800c144eb4000608051b9000338802e0804a3900ac2c8054022c44019a0800293ca277080282ca360000ecebbbc003048aa6c00521761c0002465ee480006080009708000a708f395003818851c0078080026b0e13d4804e0438d00016080721100021c8044086bfcf000124801610aa90000c081fcd500169881160802363006cd481d8081066100042c85880cb1b40020843adc006c5389ac002e01ba38005602301400280800f6705085c8086080283d001c30805e05a18c0024050694004208006530027d8802015b2b80034081ea000424def2c00f8080023908ddf48024080a5d3005d2c801220b400000a08008710402e480260813633003b60807008000593c1d4080389d3f90002e0801525004d4c801807c4640024080064d0162b4809607fef00012080ef1b0000fc80625a7eb800de,
  0x802a8b00066080980a885000109cbdf0019a0800ffb0e72d480b20824b9b0006d880560800a670ed4248064080031d02ea4c8062080013900f7408012072d6c002a146288003c0825e370005b08064080011b3d8798800c0827f71000150801411c518014801c8d8002408a14f70000308042074afc002c38d0bc05a41cd304005c19027c00420804e67008ed080220802b6f00540c806002dd5c0020072b440016080023301a820810801f830006605463c006ec00058016608545870000cc8092080800f000568801216202c0010080501b01f1dc80180800f0708de4c807e08008bd1309f88020a81c180048646198000608068c5000d9c804814d7dc003a0802225012f78800208086e900062c80340c91ec001a084386b00014880ac08037f300195080a2080b435000144844a08019930dc578804a0738a4014821381c009e1393b80070,
  0x80010f0800239018931005c5e32e800e20800335080064700b96500d4079de4002e080040fb3787080b61b2e0c00d608271750000d8804a0833557000284809c080267b000b5c80fa01cff8002c08057ef021920809c1fcdc8007601e0e402f00801f0d001e34806c0801aff02639c8012080263f0b2520801c090e0d900001880425f5b0c00360800cb90098e8806008064f901cd28813a73c6b4005e08001cd01d3e881401de508008a080074f04282480160800b2d09b838800c08004a901af10800813b8e000960800dfd002e4c80465541a800240800a8b01eae080480b8a10001e08006d9ad460c82d80815c13000194809a082e0930000908038d403c0000c4a9f48007002a2b80012080092301755c80500803631000e2483f008024fb00163c82140265d4002c675dc40076080012500eb6880064646ac007808012b900219c8068046ef40010070a3400181d0eec001e,
  0xcfec2001723a76f401ca090488004c043d10006e311434007c080b3a5001e84804219ae0800320d69c400100808bd900774c807824651c005005254400e4080043f0035b480044ee16c01d6080bb090029d8806608018710119b48186ad821000b808000f102e9e0810407554800f0731f780064772290002a0800b9b0025bc800c080058100978c8084dac004001e680ac0004e0829825000a2c80de0807bb30064f8802c08305ef00007080460800ae51dd90c80020801c2d000a0080340800373004c98804e080010d04194c8192080244109886880440b6cb0004823e040001e02d944002a080044528a8f0800608b6cdb00001480d6080006d048798803823de0800a0080028d026ef8812608009a90ab5648236030e30002a080ea2f0013548016346bf000180a5a2001380800aa9127d708168080092f014be08032080041902b5ac8016,
  0xc651000080c194000300800f6b008020801e081c3ed00071c810629fc5800920dcc3c000c08008f50347748070080109102451c801a08194990001d88024126680005e01fe9c00a2601080001208125cb0002f4800c080079f011ea4801e2cd28800440d1680001621c564015e093d2802460fd04c02040800fd1003b4482b208a753900002080ba07dc8c002208067e5002868800c08024af009ab0803c080002580d3d8803008023d5001c688018a27968000808011a509d0a8805805d8e80018089acf10000d8803c082db2d0002a080060806c310035f48054d2ff84006c2d4ac40048089f9dd00009c8030080002b08ec74804a0803b9f006eb080600f2170002a0840d450004ac806481f0540020080039701055c80100804d650007bc801208009f50633f080480805d310005a0800c0812f8f000d088048081c9010002288054cce730000608010c9045d5c8092,
  0x2b1e44006c9f8e2c01522c52580088577428004a0800b470167bc8006057b38000a0830b8f00051c80260aa114b000008804e080919d0056cc809402bd340018029c04001214a2d000020cc06400b41b451403de530fc80006c7b184005e08002b3007560807e08007cf11912480cc02ee24021e3cf3d00090080474d017f90801608000bf08003a102187d001808010fd0501b480140807f6d000994801c294c0c00624b5870008201b7ec003008006c502478c803e0841605000410816808003ad07364080fa0803c6b0069b480080805989001bc48006993430003a307d4c00140805a67027d348016b2fab800547cbfc0007234464c00f8081d8bd000104808208010791dc7488012173814003608c427100004882640801f4b001b90808c0800b2901550880220803f910519e48336084dc80062080022d12b6e4803c089bea5000044811e,
  0x7058400240801993015534802a08000b5080068302fe6900023aed7c00f6080009d01e87880544c4ed000a0220cb000b437f8a8001e081eaf300060c805008046090003dc80f6025de005d4083523d000168800208003fb0a942c804e1396d800121880cc000c07b854000423bbfc00f808069a300c1f4808e080363100e5c8800e08b419700005c80349ad094002a08011ab0cc03080120803853001fa48030db687c00140802e2d011ccc8028021684000c080006d02ddd4801e08002f50668a0806c081c6ed000138803ec55774002a0294f8001c08002a5d07dc0802017a5800034044ce800504ebcc800580804b590009188038081e94d000388807c2e2720001e0800e5d05cab480b00800d130146fc829a08002d701e970847a1298140046369b1000a89cdbc000660806cb3000474800c0cafec003219f28800760a9ca4000c,
  0x29e3f0002826d5a0000e156a2400040800fe900fc2480920809c5f001c18804cd1d840000806173000640806727000738816a12452c06d6080042d027e588014080c4c9002240803008008dd0621e080120839c8900008c801214d66800840825d7b001090808201a25c003008015cd0e2f4480ea08005cf01012880a80800a7f23836880120800e590ae6fc802a08000430800269185791004e025e0c0002080c3e3003c50801e0802ba900689c8018080076d00d48480046d056c001e0802911005f4080320801dd703139c808208003c7730ea880320502f400642bad84001a01ac78012c0815ae100166080f64e41840618bbba0c00ae0800d2d0044f8800a080074f0028d480780873ae9000054802608000b31ed5c880125ba234003002279c00520805fbd01ac7080327d788c00582c352c008c13043c000467812c000c0819cb100018c80240f59c4000c,
  0x8007eb206ab8800c22cc700004080534b036888801e08007130ac2fc8060714ef4011c0d8e44048608004d5052b5880100993a2d00001880180ebcc8005a09595d500000c805a1830f000c80f97a000f608e1ec011475811c00a808517850000ac81aa0800805002c78800408044c90030608002035be400100800ae5016044804407823c000a080b587006120804209caec00140735bc007c060a740014080605300079c800c3513440016280a70002a727bb40006026610008a42d9bc00f0055764000620f4f0001e08017d51ee3dc81ac0800a570a111483ca0800239031d88806c080883d00609081ee081b0890002cc82a4080163900e0c4801208aab87000018801aafa9cc00100285b400023ff850004e0801db70010f4802208175f3000ab0801253f394008c04cd14000608027b90532b88036082694100016c8066,
  0x8011f501988080160804bdf00963c8036072c780012080006503aeb4800608047a50052c8800602c01c00ba1c9e18000c080001708000b51ca3a100383678700004055d28002a081b92b00009c809605da38000608015f7034bfc806c0801c2b0037bc811a89d2d000bc0800061112208800a0809c01000774801a08087a10004f0805404ece800720fee4c006608a6f8025218f9c402a008000fb06df24806c369e840040080092f0063fc800808007612935c4805e867c90004208002e35d9774800c080035b006dd480240f78fc000c089ae8f00003c802a0810f1900036080660efb74003008034010011f4838a11fd6000ce052f5400280808dc5001b84805608011a700804880660800611dc12dc80b204e1380002874324005872f024004408001fd08002a100ac85007e0836cf50003a08042084516f000064807883b454002808196490000b4807208006fb059f588158,
  0x803635041850804e1a08ec00140800a3d002a9480040800ab505a87c80e4663684007a080023901d9f8806401d7c004a6080028300958c824a08000530f726081ce08061ff00075c801a10000611bce90811a080e9ef00413c802a1c1f7800160b38a40006bd7d1000020800295052a8c802a110d58005e08004a30175bc802008002570a3a0c801e16e2c000464af6dc000821ef54007008031b10056f480d4080d74d00091c8028081e96700063c803e0802f83000a9081d4afd758002a354194001c0667bc005c0c2e92f00000480d014f5ec000c21ce34004408013df005a74822e3b751802dc02b87001b6080be27000f14801c080616f0020f4800c09eafc000c0cbd9c004e0800e8f008ca080800816f1f0009e0802808008e135f130801e0825039000b64801a1a2420001008000ef08002e7039e4100300806901002e208048081e6a100195081760801b3700eb6c8072,
  0xa1abf400200802f7d0167748052080af2b001de8822e0808be100b874819408034d300f4e4804230b7e0004808000bfb81fb0804c2aa9c800140e5c7000240800f5302ed0880300bda78003c0801a2f151570802a080285d09799c812a08001371538e88008080103f00101880220347340018080543b02765480207b87d400a00800ddb007cec804a033df00006080049d024464801c0801e8f093b1c803c03cda40014082e00f00097c813094ec3c06866c2120002e08000ad545cc4800601a2f8008a085776300018c807808003290088ec8032088b2fb0000d0802a03c434005a66623800462ae79c002c0c44629000004804608002650068e880500aab25b00000880340800fd34a4570815c0800f7f0015d880200801087033568801806eb48001008006d302893880201b2a28003a08010bb014ab4805004027c001c402aec00060800853005bb0801a03fee40016,
  0x4ca940007444378800701e895801b00484c8004e08048a1005ba4801e0800013080069d171241000e031ad400100800959004ac480aa080043f0d9df080a808253670003e08048080021d080074b008a7100220801fa50025ec802c094790b00001c800c01aaa400040801d3f00c9b480080801c5500cc2c803c080180700a4d4802a453bc8001c081d12f000a808002080567500181c803608005290a0970801017ce50006008f25000e6080a47500625c82a607d18800227dbbcc007a0da96000d208105f5001864823a08210df0000b882c40801aab00964081745681a8001c080337901a0a0800808000e308004b1035cf10012025b94002230001800480803dbb0607c88042080010f0156e4803c31ba14001e080902300b5e0800c0810279003c488032549f44003c083397100005c801c08500bd0000b4801808000e302052c80601de7dc001e550398003c0811f2d0000f081da11e44c02e8,
  0x80045d01f3d8801803ce980024bb24c0005a08c57e900001480665f9d40002a0bc414003c0804ccd0070248024080315d05010480120804c4b0065a88034080137b00c120812608082c7005de4810e0804f6701e1f8827008014e719300883060e5b5400261cb880001808f2e33000010800a08077a7000a5c801a0800067080006d080db9405a08003d700f334803030b564006602d48800120806db1001a0c80be086f2030000a88156080085100bb4480ae6b3b80008c08007ed2e86f8802e01e654004408c2840090562aec000c6dd2fc004e08046a9001a50806a93089400140514fc001819d0ec000a080727100027080800803aeb0063b08018080018d010840807c0e14f800740d50a0005808009490acdd0803208b7cfb00001c80c0080f23300076480300800e4b14d40481e008501f100002c840c07d4fc0060ac299c000608009fd01204880780800923003048800c,
  0x80008b0c503080660807075001834804c080059903ec94800e0800287033bb080300804aef00041080d608045410179dc80bc0803ec3005944810c080cdfd0001a4802c038ffc002401d984007623aaf8002a387f84002a0800db70068a080fc08002510a1598801e19857c00960809a25008dc080b410e1f8025475035000de1862d400ee080017b016e18815e3ca294000c0bf014000c08765050001348004080118304e60c8024030144006e043180002e0835cad0001a4801409121c006c080020b080082900796500102598fc003208cc031000020801c0866faf00010880301096680264100009d0858c082d005bf2001e60daf4c00660682680068127328003a03614400200803a13001c2480300800e6b0132c48066039ae8002e4f70f4000c080dfb7000a748056083848002460df30003008025070a8d10801e1d58ec004e,
  0x6825e400fe4ba318029e0a159fb00000c801a316538005a080109d1f558c807e0a29580060c322d8001e0800511081a9c804e47d1c00066379ccc002208058a3017730804408013910010288010a98708005a09f78c001a101e6002620444cc00440312dc0060091c34003c2b6ba4002208004bd387078803808028db0158c8806608000a3017d2c80b80800bc3001b5480c603fae000c008001850142e0801a09bd0bb000014800c080c93d005f5c80a209c970001c080480b01bb58806c080002f5a3c00807208001e715c63c805608001151558108184080ffef004a28804a118fac00a208002ef0f295080580842a00056197414007c083347500018c81ca080227500255884a808001b7017e9880122f03dc003008005110beaf4800e080019105d8388048080050348f0688030080e65700167880469ef844000808006110082dc80040803f4101cd94801a,
  0x9029b900004c819808000f10150a4805207777800082256c80046080085f00c51c8036080035f176400801e08023ad03e58c80da08036110071b0810210c034001271142800481de4080238023838026c92d3500016080091d002ae480ae085c9cf000138808a0800a5738d95480660800329037e18801408048010006808010080020b39f12080200805453012760803a19c29c001e080a1ed00429080cc08003732c5db882b20801ca319635c80302a0b04005c0255640022210078000203a82c0036080075500263880240abc20003a8f8e6c003e81a5b000c608004490518bc802210d9a0001a30d3f4004c080385f000cb4802606d318001c0802443002fd0800e0378a4002404bd84001e042ef0010608001df25c89c808a0803ec9016710824604092c01020818bef001e00802c167ff8001208003c77619bc800c69c25c007c,
  0x2c490002c0800e2109812880340823da10000f08026144dcc000a610590000c080003b1dcce8806c081b6190012008048080024140e570806611b134001a080064901bb30801e1ed85c00701dc96400660250380006080002522131c80320b55457000008808201ca040032218470001003fa500074080470f0033b8801cc078f00072080022d2454cc8012068808002c0aced0006008004199f41b08016024a8c004ea3fea800860ee6cc0226080024b08003b300d8f1002c03d9a8014acceaec00160808e250027d880180801529106e788012b17ddc006e1018a8007812bca8001e0ef3cc010c080916700be8c816a08005ad9e81b0833a0800ae70088d4802a4aeae8008a080002b0a2b64801a0800b6fa2f7c0804c08000710800593027589001e080b839000294806e0800ab50025d080163e26a4007418cf14002804863c0068,
  0xc214001a28768c400fe080093500ad00803a02d36c00140806887000d7c804c080025705ad7480360801d350253e080980800dff058b7080102f4bd000f203e84c005201fb1800569301840016081546d0005108002219aac002e6eb1d0005408150a3002b68804e3c015c003c08005e70074dc80080800241028ec4801c080007f03387c8050080fcb5001bdc81300c0564032a08867f70000a8805608029650008ec800c0833b4100008c800c6d37fc001e0800a3d15f0a0802e08087bb007bcc82000830dd90000dc8372736b2000063ff25400600c7e763000004801c2f96ac00260525d00016080262706078c803808088370014d4801608002a1017fe8803c080011908002cf07ef91000e16f09c0018080ba2b000efc8046080130d03b83880200811a2500386880280800a6367027880b4080017b9f72c0829608018492907a480160801a3f0239b8849a0803b1b056b34803a08001cf3ad7c08018,
  0x80051109018c800c0800b1b02154c803813529c008842663c000e082578f0000b0802e080235105c1b48044080024b02703480483c3b840024080001708006830cab5d00660801b470b5ee8808a0801a23001fcc815401eec4003c08613c004e08001c1106c988006080070900572480329f43480022798444000e16a948000c01a830007c081e54700013881684c04b8061801d0b80108080107b0253f8800817a2c8000a11010c00623d1aa000060801a03001aec80281a89bc002c08020ff0068a4800c08019ab033874800a080763d01284080445fa00800420800463048eec80180800c77496e4c801e08024f50e20d8802401d680003008242ef000560801208b47eb000014806407ecfc006804042c007e20ec480016080187101094480800801b910252c4800a080215f020f588078053b3800cc0802ecd012c6083c8080fb930023b08030bff2700138,
  0x2be74003403f7a4013e0800bb7012a808024069af800ea0800aa900dbb4802a709350002613bfbc003a0800a85029a90800208e5aed0000448006a23ac000161f15bc002616b56800526a0b6c03b0082e285000934807e0806d7f001568823e0a38b40014081448500149c801e0801271198aa880363009dc00541ac98c021c080007f8923b4806008059e9001e7c807c083b581000084803c040d04006078513c002402055c00060801a051b73f88044072d700054538c5800a614136c00385ba624000608586c10000a080820800623008a0c80540be7dc005408020e70961bc80140800fa100340c80480804f6702bc64812608001990319a8844a080050b243be4801604fbd8001808003130205c880180309d8001e08069df000414803208005fb17cee8804259b8740046080184904e438807215d11c00325956d00076,
  0x803e1d00968880300a5058001001fc0800cc0800071080017f368d31008408026690fe65880060802d9d0790a4800c0809c4d00017480f608047dd004728800e0ce8ac006a084336d000138800608000fb021834809008001fd00fef480c2b4fad8003ab8ef84051c081546f000864828a081148900077880fa09d644000608007e13e5158802c0802ae3044900803447fec8000e0806d4004208078610072388016d4dc540044080a1e3009ca480c60800f4300341880a003151800240836d750002708038080002f0800241216c4100460800ab599654c800e0366e8004e082061d000164800c0806c2900050c8022d8eca0006ec9516400600f324400fa080385700e9d08014080016701e508803a01a76c003208051f7001750838e1524fc03a40a3bbc00246e0f8c00180e506c000a4fc1a00032ac3cac000408001910414b4802a510ae0002608043e70027448018,
  0x81a69b0000f8804e0801051069854813c080c06d0009e4802408d1ec00320f521800220802273001df4800c0820dbf00012c80081cdc54000a0449e8009002d1c801c270cb6c005c37a5fc02f2ab3af8034e1914fc0014019e64001204b86000d00300c0001e08000a708046c8048080019905ddbc800208019b500205080240800b6f6c810880480801a4d0e50488006080206900160c80360331a0001c0802a010112388054080006d049ec080060802b990055148020cf2384004204ed10006401ccf8005c154a5000d608000bf0196448120080009d08000df8f2a1d001a08003c70a72f0808e7d4b64000e666698004e0230bc03ea0800c5b0b166883a808001a5080039701a10900302b2c28002a0b50f4001caf635c00183bdedc0008b6dadc000a0800b51069bb880260804bdf0015dc80420efb88002e080116307d85c80c2,
  0x80121f032fdc808028426402aa08001c90647d082780808d37002de082040801ab100ccf8802a0a8f340004028644002405cd3c001202ded0000228669400f008002cf02bd5480a04ae9bc00c6080f96d0017a08036082991700006c80661e6258000e080060d004c0c80281b924c002a468f48000ea137ac005808009f71053b4803e08034e10088a0801c1ca5f8003c031f500026080c62300026c80760802831015f78805008066b900437880fa757fd40144080024b04010484b8393f64003601dc00000a0a5f0f900000c8006080001d08002d710ad6100b6142144002e08036f702af48812c19bfc0002408bc35d00001880260199cc00663ebd60001c58abc80044a68e2000c0037120002a28a83c003a05f8f80008079478001608029c3001e6c80300818e7d0000b480ae34452000424d259c004a,
  0x806fe9007c38810242638400ba082afb500093081700242b002e0080055d00efd081d00811641001570808e5bc91400420801b590ba270804e4dc0f40036031ae800320801f67000994803008012df000c1c801608029230357d88008080183b08c668806c282f7000100a6350000608010790024cc80200800ab562919480a608004bd0046f8803c5064c0003202ec7c01ce08000950634c0803c0800503006a1880540800b4709bea0800a46685400a408002ab39737c8052d0656000de080030513b1d483d419447c000a0800061026b08804e0801e01021da4800c08015970070a48014082c8f70000a4801005ffc4008c070c3c0010080004909267c808a081b8170004e080924deaec00cc08029f305967480ee080002509f858800808242e7000088806a080013708002cf042ead00ba0807a110004b08018569040002c080920300ebd8804008006410056e880740800425010a00803608021850011548058,
  0x800013740b0880540800b99783c3080720e93c4041c79930c009408006a1004464802c1412cc003a080002508005110a4101401461e338000a080d44b00021c801e01e168012208004090fc6ac80760812be3001b7880380ce438002808015c5003798800e5384fc00be106b00001e08c45a300005480c808023450067f48060111dfc03e2080283d0463b0801e08a5c4d000024800208db3bf0000508004081be3500010880120800557470afc80300801a89001734801409141e50000148012080074514e2c8802e0815f43000114803060a53c00082f757400360804bbb0026608036086c365000044835458fd2c02d0444094009408000e90eeefc8014080a29b002dbc802228c81800144b33100028080159b01d8e0800c3e07480014080017f0909e0801c1f9638002a08033f100156c805008001af080025906309500a602a7380036080bd6b0001448146ae29f000480c48a0001c,
  0xf964401249d4cf4001208030ef00e7c0802a2ea2bc0074084348f000064802a080033d0117d08016d77f3c02120bb52000280801a2103fbd08062080183503048480120801ad501f4c880e808029e3001c08809208062dd015334809c080ba53001e948006085655d000050805808583930000c080180800b570021f08006087621d000024802a08021a1029e5080140901ebb000028808ecb0484001e0801e4d006a5080ce1d7fec02320800469072e70800e08e490b00004c81de08006df89a2b8806c424500045802e25000640806695001188808c080009708005c9038ed1001c01de98006807bbf80042a590ec00a80809b950005548006bf13b8000408012df157f80802c0804f7b01a31880100800a81008568805408000c53e36a0803206ae4c002e39aaa000021647d4009a08007b5012288803608081bb00084c800c06dca4003208001cd12fe808048bff05000121ebedc000a,
  0x9a20c00380840e9b00020c814203112800d40b4610006008006fb1009d0800a0809a0f00033c805008246dd000394800408002419d827c8030080174100d41c802a06daa0006208016e103fb9c80160801ec10cfa50800c08001750a1f2880300278b8003c043ec000b643be2c000601c8b8000a48b46c00c0257e2c006e11be3800e406365001ce09da8401864efe18008e0806ff7004e6c816e0800c4101545080a408005e700602880286430f8003c0ec6a0003c38158800240801a510394e0804a080cfa9001304803c1f5d04013c08000fb0784748284082b3d90002848004080ad5d0055ec80920805b0f0035d8804e0a5c7c0010034adc002a0808bfd001608801408037f7014d70801608007eb0070ec8030311ab400441972fc001e080013901ace0802e080348b00087c806c0804ad50066fc8080080113900b3ec80280808eab00756c8458,
  0x80031d006450800808028210160c0806608001fd0167ec80369f584800060800d8116c09c8036617810004e0445240064080059313b24c8048155c64006c0bb674003c2cbaac002a603be8006c0800b2d0443a08206d7dcdc022e0a556800780814d4100056882a00811d770002a8811a0ebc4c00249e4a04007008061cd0004ec80440a432c0028081a10700033c8042080135d0109b08008080045dc788c08010080183b001560800c0801d4100ef8880e623317400048f5c5c000e50e5e80004087ea6f00015080380803b5900c32080fa2bc6bc003c030dbc00a20354300050056db0009a14778c003208427370000388046082ffd1000444818602b920019a82d4dc002807274402a208063ef0027c8813c5c1060004e080028d00627c8014025fc4001c0861c2100003c8002269ae000d80800c5b0d20108022,
  0x80151f231cf4825808227c00107f7c340042061c9800184ca2c80006080b269004dac80ea08022210100988006080895100041480080800aab0d9fdc800608023090012408016080a8d7007b0c804433cbe4006a08054530040c880d80800133080025f00f25902d214654c02ec7db644009e080009708004cd033851001e07c5d4007c04a69400080707740016080015d0800281058da10038633a1000480810c1f000be081021854c400160ec130003e02e844001008003a100a314806608000a701777880803294f800040801c730015c08026080eabb0008d4808ad232e000460800fd10028ec801a1b50e0001c2525e800080800119021fe880c60247cc00163292e0006e08003e5208f3c807c0813fcd003924806007dd0c003030612c0024080012531adcc8212055c4001720829b3d0002c481ac03d114008208389ef0001808138086e2f10000908060,
  0x3a43f0005e08089ff001b84801213a370001208006c5010734806808013690044ec806a08010bb0056b880120806b93002cac8020080232904c0cc802a257750003c76d198000c13126000fa0801609016e848102083b43b000468844c021ef001a20800af100486c81ee0eeb7000040800829003ee8801a18781c004e01b4280058087d015000078808a0801949060c6c8002081127f000d708012048f2c005a573008003608017f313723c801603e6a0001a08020ab0008d4801808002e3016564803a080099b016d888048068f2800080800e2f0139288016080894d00582c810208071210005888032096b46900002c80480820b6f000cc48004080025f080037300f1ed005404aae4005008007b500359c8178080170f00183c817608073c1001a788012086e9d1000154821650b55801fe10791400460e4a800024083489d0001688008187708005e0c0d440030080451301d9ac8020,
  0x3102c002a085efeb000030801e035bd400920800cb500eab08244027c1800e605bc0c005e0800c5b017ee0808a07c08c003cc555cc001208003b9007530801e8eab5c00141eb2fc00705bf2e4000608015d70c2fa0800e080300d00674c8028a0dd9c03a80b9fc400ec092b0c00126be3b800341473c0007201bf3c000c09c23400f20552a000280f1170000208050ed0030bc80361e266000100809fc7002280806e08012791e9a6c80e40cd39400e88d9c0c000e56183000040800679022ab880242057a00032037e64039038a70c00521cc6f800785ac01800480807ca3001998803608154ed0027cc80380800e5d317e24828608007cd05ebf0821e09bf0c000608126890031b880160800241057c9c8018081237f00018c80080ac5ac000a08216f70000d880960800c11001efc8026,
  0x323b8004a1a76bc001c0808bbb006c84800e08005650478c0803602d3bc005e08037750007c88006080099b0042b4802001f3c40046d43dc0003202768c00700800347080059f00510d005a0800b510021a8803208000b301a76480420ca72000420fe8ac00ae08004fd029f00808228e9cc00960801a050569108014080095526b168800c082427b000eb08028100001319f140803e0cb95cf00000480a20800b930018808010080d8230032a080c2080dac30011d480f00801181002dec81bc08373a90001ac80b401e5e400d8033d94026a164378009c080a9bb000160802878057000021cd66c005808001d313bdec804201ad18003208011c300a96c801c18d614001a0803481006c08801604700400126b3958001e080373f00081c80d80f6564003808218230001f480300801c2b1b5ca480cc0390c40034080359b0027b4803c2ecefc00180813bb30008dc8018,
  0x366d8001220629cc0004080011bd9f6a4804a04b220004c080233506dbd8802a080017b00981c800e0819ff700033880240800cbb0195508022049d640012080b2c30001f88272026324010607ff08004a08020e30012a48024080097100c83c809a01b438001e0846cf900015c8024080006d056d9c8068026c84008a0800577047d80800a4cce3c022e08001f3009150803e08045c70034cc80340802485000ad481b209dec802320807b5501278c8002036b20004818e690007808003f1340d608046080008b08002a502cf95001a08000e30103608036052334004e05b5c8004e08001b10b8ed480400800aab0b8a34803887760c007c0829d77000aa4801a080da0b001220800a753294001e01df10002a0809cfd00039c80500818e0300034c813c24513c00f001abec00c208014e3004040800c0806fd30127b8802808010b153bb1881a40385b005ee0941f2b00000c8006,
  0x800d3f051f1080c60da1ec003c0800ce333656c80a00800053bc8e3c816808000490800101ca2115403201ff180118080161b2e18c880620804d4100ce4481e02acd0c011e0c2838002c07aed000280803c4f0188a0800e08032ed000c7c806c01a5f400d002ccac0006080011b35400080440803c970324588034135630002c0390e800226b6f6400f02528dc047a0804e850004e080180c2a9000660800b8d7be5748036080260f002ce880180813801001bd880624172ec00120809deb00d72080040800b934bfd0880240800557371190803e08033070011bc801c249d2c000e4bd00000780801a110012d083c60834c400c0080c91f000d348018080085300d54c802e080a72d0084a8801250052c000c08002e7018bdc80da08029f3000788800a082466d001134800208005cf0064f0802808000a76af0e0804a0801039007084807c64191c001808012371b390c81fa1d6e900178,
  0x8014751104e883fc0800eed0516e0800a0808333001704804e335cd00060080028d03b730800c08000710699d8800c1bb28000300801fd30010e0803207c45c00ee081dfe100012081b8436b50004808007610226a0810e08dcd4008e0800d1f0024a8802408bff4b000060801404cfe8002202f82c004e2ed62800444303d000180800eb700d7e080061888040010021294007408001cf07d65480f008076b7000bcc819c080a8c10001ec800c4cdd9c003c10308c0096080023b00fa9880ea072564036c08779b9000054800e080990001e0827dab00013c801608005b31b9c4880080a8cb800360800d4f03afdc806c0df35400280804aed00648c80686b673400885e5b64001e08009ef01588881c40511c0000a0802b6900063c807e42b79000140825b5b000088800402880000020800f4706968c807803697c01ea0814237001fc88044,
  0x80634f010118805409d180016eb5594c05280800c2500ded4801e0900b1f000058803403c4b0003c72a3f8001e08001b719c404812c08002c5008a0c8002173b600028356430002002fe300082080236b0a6044807e08000a3cc9ed0803203db1c001c0800517083e2c8036080074f003858807e0800e7d01065c805c0c7894008208000e5016e90801e08007453bb17c800867457c000c1b6944000a0807c730009d8800e26cc74007608aab0000c0800c2f01a98880060801cf9000e4c8020080019901f1fc808e0844443000090800e080b4bf005cfc802a21b1a0002808000bf015bd0819808099d7000360810a4335d4006a081656b0014288018021858006808855f1000058802a080017b080019101787d00300aa9b40010080356f01556480120801f8500c4808006080002b0fc144801a0803dc90055c0801c0800c0b03af08805002286800a008017330e338880660801c0914f7848122,
  0x809ff50008b8801e080142f008dfc80184c15d4001a08011a5137f78803a086f875000054805a038790006e11dde4001e08017bf0339e8805a33d2ac0016896ad800086515780030080d1d7006ec8802808110870036d88026021bfc0054793a2c003a09d5300020080bd4f002ef080ca08063c5000264812862492c013608001cd3db6c08246029904017c08033c04e40802a9d01db5c80080f0be4000606f3e8001ed620d4005e2c8ce0003808036b90013d0800a0805a9500447c800639399000240315d80032792fd4001603a9c8003e0351ac001c0a347c00060810cd50015d8803c0800b990069c08048086790000808133d90005608004080a4f3005bc8802a0800ce303270c808032740c00300800f4f0165bc80580215dc000214a370001c0803fdd00cee8812e08012370a9754803aa055880140,
  0x806c9100107480201d39cc00040d331400ec31926403f435cff40050080061f084efc84c2a832200028080154322a1f08090099150001808000ef03a140800c01e9d8006801c198001c080006708000893bfd61000610323c00660803e2f007ff880300804c0101cba8800e080041b1f13bc805a14a698004c072180002c0828b25000238802412742000103abcc0007808012230e2e308006cee5b400180800239025d4c8024080042d7ed524800e5553b000040803cf7009f48802a08001d3080025f0129e50080080357b0057a480060ceca800b87e0a38012608005570144e480b6023120001808008e10d31b08010080074501be10801e01cf4400544d571c02b4080043f00d034857c14ac04000a08002333074b8802c0801a7b00cbe0800a0cedb400720805bf3015948800208001a300a624807c0800f9518c9cc8036663fc0000802c330007c,
  0x80e0950002488066080540d0002a4800a088cc8004a081c97f000094806a08008db8a0d2080620827c2b0002b480300807b1d0194ec803a0e6268000202cdbc004019db440026083110b0000f883e8057ee800080802e2d0010b8830a080011b0a5984803e080326b00075880340800c410ebda0804e080045508d66c80140cb50c00460a90b00020673c90003c08009a901c50880a808009890019288072181904001e080023b153938802402e22000300859ad10000808072424d4400d0032c94001ec0e7c0006631c5e4002606c638001201e97c004808001f3018c048016080cb17001278800c08010bb01bbd0800632328c009ebe32e8002a080955f00422c801e080016100c2d8800a080026902628c802c6310e4005a080269f00086880121615540006080009d08c3a8802a08425230001f4801805f50c00400966e40006081352b0000d88036,
  0x453e6000580317d0004e08000a31af2d4806e080279b0d6538801e080051508008e100350d000c0d30fc022225f82000403c64e000240800397009798801408003cb060af0c04041c6100096aa37e4004e08009f7bccd4880d4080264b0022408030398d20001608001a5bd1344802a1511a00030a68480002a0800e9b0116f4801408201a100118c80400801445004a648048115c74001e031b780048080183b13249880020804609003f4c801c648e3400081d4fac002208001c900ac388024080005313f830800c0211f8000c080103f0020a0800602493c00120800955ab8c70807802370000d203ab6c0056b91eb001de05bc4403a408010b1022784803a0827d8b0001f88060080096b029ef88020076e58003a0f996c006008018c70065dc806208008f90173c0801608559270000cc800e0842f010005188040cb83f8024e08000c7083aec805a,
  0x879800052080043f2c471480a417bc9c0030080625100037481b06daa4401c2058870002812360000060803745000ce480260802b4f000ba880100800dc773300880301401d8004270334400200803ae50038a48040537d2c0056080023b00dd18802202238c009006bab4002c087296700002c82220803aa5009c5883e81b1878001e0809d010015e4801a0806341001498806a080049d05940c80500233d4000a08001c917b830803008004430b1750800c096528006e08094400360f899000dc08002cf024918800690cc0c03d8082d14900009c801e0aa400002c3b8108001608000595d267c801e081a4fd0003c0800e08051f70003c4801208150000841a5898001e50767c000a35f3e8001e0802c81010344800e0800199010eb0802a083372b00010480540c24643000004801e081aef100026880720caa5c0534157fac0036,
  0x80015d08003fb016fe5001859eabc000a08003d1004ae88042080c51d00111c808435466c01f208023ad0061f880080284a80034080051508006f7004ce10020080074f02d5608096021134001608006fb235308806008183770006188044080023b0104c0802807fa1002e87a51a00134080008b08000a301ddf9005e0801c8d007be48006080010d080011b0fd2f1004ec65d6c00320a3f300118080004309bac0800234916c003602c110001c0802da90aced8802a10047c001a08089ff00145080c60800a63001a148072025e2002f408002bd08004a300536900a008013692d3c1880b00801bd9084de880040800bb9003630803c0800b110150a8802a0818625001be4802c04e53c0046083121f000060801e7afd6c0158080a3e100353c8132beeeb0011484c2680034080065b29bc8080660832cef0000cc80e6080015b049e98804c0805d5b000ff080ae539f7c0012080008b0800281127111008a06a02c003c080006b033b948062,
  0xdc1310004408043390005d880160b3fc400a262eea8002a081640500063c803c080058f00330c8030d279d4000608009c7a1d0c0803808027a7020f50808812d2c0000e29b4bc051405cd9c0072080e0e300187880de35f034001201b85800200800db7027998803402b8f00012019cbc00300262d400863bcb00003408001c100fa08803005dee80032080013704b10c803a0cd6e00044133ee80048080020901ffb880460801327002d3c80cc6566dc00a8060d44007808086ef00066c8050080d3b10050d480420801dd70034c0800408196b70001f8803808638a50000388072d0fe8c00a8082980300006482dc08138c02d60800a1300191080fc06a388010209415c00060808f8d00242880040800061080008904bc6100420dab440018203d3c00060800d79150de0806c02b308000c3908100056122c44003c,
  0x8014b10d93cc80160805bb1003b10803c08004a90073c880440829a71000bf0809c0b66683000008809602398402fe080003523f910847c0800e710982a88040116508005a081d8bb00096c80266f67d8004602f8140086080014b08003f503fe0100300882d47000020800a08000bf080012543709500620890ee10000288004074340000e080a17500680c80248cd3dc0058086314300002480147462ac00760797e800081323e800100805563008358802c7e3cd00004080463d001e4880083b5b28008a0805347000bbc8034080092500ffb480780f69b4000208072ef003208802e08046cf000b64803e0800bcf012e30808208a011b00003c8012221e980032081209b00047c808201f1a000ce0801073033f5c808a1b3d100208080c7cf0070e0827242940c02a00859e4013894e70c002a080217d05ee5880461f3b6c002c0800e8702d284802a084cf3f000140801608102ad001fbc8012,
  0x51d6c00280803a15000b9480121bc0900042081fba7000414800208013370c09b880c60808ba3007bec8054080025704988c802a796b8000880801619000c308008036020000a080ca5b001404800608001391434c080120f97ec003802ca5c0006080020b0cf4a0805421c09800040b949000440814665000a28805213b4d4002a08004b10066f0804a08231d3000e2c8070080775d003f84800e04c8e000226c2db400a24956d8017607ed7c013002bbcc04b6081c41d001ce080140801843008468802e080306700218480500800eb1003a348022080345500c10880c80809949002f6880180800d2d0018c8803c080032b004700806408005fb0040688036089433d000024801a08001d308004fd01f5290010509c580024082808d0004b0803e6cb1ac0012d8aa9000ac028c98001208002f908009a9004d1d0020081191b00377c8028080587300bdcc80480427ec000e0d9768001e,
  0x80671301098080bc080031d130a38814a080105100cb0c811a0caac00204081f65b0002c884ce0808335006b54801008004d50b42c480360800d03001f50805a03380400186a5e9400927a9d9800401577880008368fa800280802303003f48803608004a39685a4801a080070900408880280800c61017ef880b40804dcf00753080305196f00018084be4d0000c0800208004ff05206480040806e29001224806e080855d00030880163fd02c0068080276b000afc804e080148d0302c081ea3e31840008080033b11510c8054080b76d001e7c80100802ab9024aa4806c080e52100015c806002d18c000608000f1080028d0388b10012080179b04692c80c0a116fc001821362400ce080215f00140080a008000ef0a08c0804e02e6a4007e4aafa80014332300001808254d7000310800c0808ecf000398807808001616da1c88040097e18003808001b7080034701e6b9046e226aec001c08001e71abc5c83e0,
  0xd2ae400cc0800e2f6f6034815a08002e7011d4881c80800f2500616880140802135002ec0802e081b2a70001a4802a080023b006510803e1af4d40018080097100244c807008002419570cc800e08000ef11a3588036080046904ed34807008037c900083480020800af1508b0880e8080025701018882a20801fff00131c808e080252704ce7880e006c6080076086fca100006c8042532128011c30aa00000c2c0938001e564004009a5a2bc8005a0804b0d000954802403bf94000608001b72e3fb080142da11801ae080015d7a03dc80203cec0c054c0b563c002e08077c50120788018117888005c080062b096550803a19f464002a01ba08002c080024b058670800601a284002a084d2e500017080ac0849297000048800808446d50002c88076087539d0000b480a20800295007ae880060800709003684809008005ab03a38c8074080154919507c807008055d90026ac8026090bf55000038807c,
  0x8008690046a48006078e7000680800199080058f00d9410004080187100175880380800fbb0166b88016080040f069ec4803001d034002a0836809000078805a96be14002008000bf080041b04be15006a080030500b0a080322f0aac00400801a0300129c8006103a70006020f190001277da8c0006080358d001ec0800c08000a702c628800e0bad19d000004801208003a90058288034080022d08fd008096cb59d400ba02efe004c80801f01004b9080ba0964ec000e0800c61520540801c02b6680006080064d20a6cc8014080ca25000d1c802a051680007008002c52af2a080020802351003cac80360446f0000a0802a6d013d4c8002080ba7900467880180804ee900045880d2080551b00037c80227ec900010410ef08009cbaea4001e60d1164017a0801cb500530080400803367015780801e084481500006c800c0804787000c5480ea14fa18009006b3b8017c35b840007e,
  0x80406d028170801a08007ed00e78c80220808c890053b8807a080264b00092c810c096de7f00000c827e080035b1b4a908052080552700048c805655bca00048080006d08000830308910034cc4ab800200800c31005048808a9882340076acb318001483a680000408bf5bb0000a881700805bf100bcf881200802b55002828808a080018510492c8142082e68d0003c081040800b11028d98805e17accc0074080333501cbc480480270f4000a0800529015330806008000959d7eb0802a080006108001a5124225003602739000122de73c0080109ba401b00a2934001c4435a4002a2a5820006027582001b8b93f9003c0121ed0007e075ed4001c08234b900024c80020bd20800fa082959900063c8026081cec7000098804608001cf31ed14805a0803d85002e0880020801e0708bb74801e1f9fe8006008a6bb50000c8802a08011590042ec803a7b3630004e1d1234003c,
  0x26d3f4002e080047f06d2908008080011b0800239025cc1000a0800359004794801a0806f4d000248804c080059f16f260801208112e500078c802008008ad094d2c80a0078dd4008c0800b2900a76c80640808a4f000a14815c0801741022fd481c80626f400bc6c2a040006080089b05b5708072080649f00389c802408002ab00efcc800c080014b067804801208185f900050880540803d21001c00801e4bd67c0066080465d004fa8802e080ab01000474815e0839c130000a0828c0802fc3028f3880389cfe1800160825e370005dc800e1d1c10007206bf5c0010a5dcd4006c1e4b6c001a0ad00000d2079a24009c0800bb709e4c4801c7369bc0024166f8c000e5e6018001608082b500381c800606aef0008408018d9000918801a08050a1007f548034027f2404aa0433f800cc39024000500803c890616608054080031d0772d8803005aa280028080c1150007f8800c,
  0x8038cf0433e080aa0800d03002714804608002650800371032ac1000c312c480044080cf3b0001608054124d38002e080204d002a2482360800e71003fb080060ebba400840474f4003001ac840004025aac001216587001021000029080003b0933b500e46bd15c01e0080051571b9bc80207eccdc00665880f8001c0800a6f003840808c08001cf027ad8800c0941839000010808829df0000380812d91000bb0810e08003730149bc804e0813751002518806c080380b007d00801c067d58005a01ad54013a0adea000a208132f10001ac81180d0a9400803accf400127cd288002a0b2a74001c080b8bd00102c80500809f23003854800a0800397431c28801808005ab09af08803808006df854008800a08000a71815b4806c320454003e08020b90150408064081aa8f000ca881226ce8640028961c5c031e08030ef022bd8810e04cddc0042080158f01ff38806e,
  0xa71e6c002208018d7000d388024024bd0002c0801aa7010178802e08008bf03c83480020801c73001d9880300800853008818801c61d2200002138c740004040af400440804dcf000a7c802818d37400922098e800600e426800060805bfd000514806408b16400aa0833a57000230820a08a719b00009486060a0f7000d8080022308003f500abe10094049c08000601dbec00540817a4f0003e4802a0801b8318c4508032080106900611c8004a06d340006080007f08002cf0306d9002a1fb56400240809d2d005934802a080191b01d8f88020080327700360880061c5d3c000408a28710000248020080090700b26480460e359800680803e6300303880840910f0f000050804608000b501aff4801e0800175080062b0165a9002aab9084001e0d24f80128080732b0022e881bc0809995008ab081ea08011d703315c8056080ef2700257080400806b57000ab080060801a2f0acb3c8060142dac0162,
  0xa28d08002a02ca1c015c0a4e5401fe080136701c64082d07054a00154080045d2b40e8801208017330480e4802608eadd9000038802201a364002a08225bb000c90805008009890f995080ba112eac00e40b493400040811a7900135c800649f08000de080785900021c804e08000b503691880020800751046c94801c08000470a64c480540801b250027b4801203dc20001808005db030f90801e101b2c004e55cde80006080204700129c802a24b7d8003608003fb01b6b4800e027d7000100ca6b000320837c430001ac80221a0b9800505e527804740804945000760802208042e300f2f480620800257008cc8800439e370001e080067f07df4c8072155eb0001e080057708005e7007a7d003c082f8a90000cc80c0080304003e0801d9504040081a2b23fa4019203bfe8006004a23800140801faf00809080480801bd105636080400310200092,
  0x80010157455486cc08016f91a26ec801256832000144ce778002208000e9080022d0381cd00120800bf50069f0806e0378ac000c0eff0c001e08005c903b1e08006081c92d0000a480240800b89036994804208002e70529188094566460005608053ff002b3c80b40809a1b000cdc801e0d0b50000ada54ac001a0800101158998805a0801d9f011594803c0811e150001048004458c640062026870008207791c0050080041900d6b480640bd8c40318083814f0001bc822a0876beb000020806a667314002408008590041dc80ae080275f005fe88068080ceb70005f881e40872b510000308128047c00000c1b63b8001c08009050315f0802a080a59700099c802008205b5000994801215a108005208041e7002a0c80b608054710050088010080690d00cbe88014080417b0227e080400418e0005a081738300171c8062552fc8002e7121340020080008b0a71d4807c09d2fc0026,
  0x805597006da0805e04eef4004201bde0001808007e10036908018156f0000480a4af0000608012532c86d4805413aafc01a001dc2c03840800a9311f15c83f4080013d0148748048086fab700015c801808010390eeb848038081489900360480b82b1694000e381b90002e0801807003204800e08004b1005d38801c080011908001cd0ed4e100080d523000400838c33000090805a08047bf00180c804e083e6b30003c0800e080e22b0056d480eecde9a8003802f1f8004c032f400374086517d00003881c209762400fc0800bfb15025c80c0083e56100020c80e2080006d04d658807a08007090bfc5c806c04cd8c000401ddfc00060fbc88006e4c7684002e01a280001808799b5000150800e080eed5000a9c801c12870c000e08003ad00a3a0807e080010d08002c505837d0018080016fb3b664801c080b3c500051c812016344c00360800a3d002790807e080172300639c803c,
  0x8023350011a8803c035e3002f20e304c01d008006d302524480b4d774ac029a08007092cc93080a81b9440003a080647500a26c805a0800c9d04d9b8805a080003508000531a769d000c045234006c0e87c400200498940010080062b036dd48020a4bab400900805315000464808808097c3000294801e0800fd1001158807809b4d8000c028ce000620806d5d0020bc8004080002b14a084804408489af0001fc803a68d558000e02a9bc00103ed3fc00aa08866d100002880181bdd3800f40807e79000210803640d55c004e08000e50800137166099002a0807de90013448038058cf40006060fc803d20800dc701d93c82fe08003057565b8803e0d05ac002808023c506372c812e080ac9d0008b080fc08ee88004c0800d3d042cc080260a7f9c0072af91b0003028b1300028081bf730001e0806c080d3a5008298801808035090092288026080156b01598c8036,
  0x4dca440042b4ecf0004e1ae7ec0024080310900edac804820a01c003c080107b36066482ac08008db0a72dc83a8b6e07c0072069958000a384aec000e08001a308001b700daf9000a08003f5017d6c803c080ec6f0000fc8054080179b022104801a08b3125000020804008011fb010320801408745ab000058803c141980004e08258c0058cd419c000c08000e901be7c805a081c919001ab880301092d8003c080037704e030811008000b5013ab0801208006a3006854802e08016c3044fd0810808001df04e4e084dc0badb80226080066501d97c802008363d10007dc8072080030100b458800408041ef002d30803803bfc00016a022c400441b8edc00401b60e4005a08016e512232880600800f95023b988014166790000a0aa2a400ba0e8c6800900b4be8000e2127a4003c0802e370172ac801c4eec4c0036080290308871080140800581038a988060,
  0x800a9701448880a808008cb0a43988016080065b2d47048044244ccc000c08011ab0085ac806c089cbc01d2080564b0043b080082a7f4000060811ddd000af4802208167ef0001b0806e69293c002e0ae978019208000590c7a4c819413459c013630120002300800a81005a208058019bf0000804af6000ae054424001008000831a1c248026080028100bc3880640af110000cda8068002608007c387020c800608cccb50000208184080002b0eb248819a0d09fc001c081553f000744800c08020270869f4804408000e3049cb480d01d24340002080038f0746a880300800af1003ba88052080013936d4f483180806b4100e37c80380808c8f00030480160801a2f08419880c2273154009c059b6400220801e2b03c1f8804a0804a7d0007dc800a08011a52a84f0803e08001c13cb0a48028080052900b5a4813e08000b308002ab0e245901560a5b04002a080169f002e388006085476100018c8014,
  0x81c8c10001ac812c39229400f42524ec0006080014b00b97080682d6ee0003408068c5015d0880540a65f0005a5d2844001e3a4be0000608001d301167c800808003cb0057a4807601ff680032465f8c00166f2b9801a408001cf4a814080260827c830003ac808437e4dc0010051e4c001a08006859a78e880e2c255240110080020900e224823a02ce4000c0038240001c9272b800626bfc9c017a081ed970003d0802802f40000ec0893aa50000f880229e11d400540817581000204800c080a51100800480740837a210000dc80d03c41c400420201d80276080202d10b3248014080021d0089548006332c7800543ecef0009c239c68003a7f9fd4002a0801ebb0f5cd0801e08028df00632480b45b6e5401746fc74401ce081884100022880ba0794dc005008006111a34d4801208003c7080062b0071510084,
  0x80307d0024fc800c0dcc4400300801525000d44800608fb387000018800e082fd4300023c807207566800dc08000a3069c0082301619e00088080095f14b4108020080060703f6b0800408000670800337046ea9001203105c001a031cf0000a0801afb0023ac800609b2500044080036d077cc8800c0862cdb0000708072088244500002c8028080045d023bec802a0572880050d19b88003a080007109ed8481460804ed1002cf882b6082995700051c81f824bf4c0026191c200028096ff00008080d21f0002008028080065b02f4f0803c5ce098001e08021e50061ec800208011fb0120e880c00807225000ce8802a0e3a1400420851b0b0000a08012a9a374007001edd40020186fa4003a0801795002c8880446798e000d20866a6900013c805208022f7007e1880440801ca50109908070080002507aa308020080aa59004250822e080107303e5e48112080340f004170824033b85000da,
  0x3447c000c0800cfb144c3c80240551ac005a030018002a1ec774000e0809e270006f8804608004cd46b09c80060805ddd01d6a0801215987c00180a7d05500000c800c0800f0b0171cc8050080037100480482ce0800239066e88808a081903d0005dc801208002d700a5c0802c0800fa106e968801e0800a67001924801c65bddc003c080119b01ab44800e080201b0051a082400811e3d002c6082f80800b2d0195f08090080079f61383080060820d11000744814090b1040030080275502e864800a080a76500033080240802b8d039b2880385345f800300d2a58000608247550000bc80544482ec007808001c100c07c80060800a7f115f4880180801505015c08800408b0bc3000090804802a0c000124039bc00920b24319000008809a81945c0060080146f00f90c801413732c00060834bd70002b08102082235b0000ac813608032f9000c608674082b073000328801208004b10311e4800603d7d80046,
  0x600c8002e080582d0018e4802c02fd34002a1010600036019cf40024081c7c900034c8010080c66500030c80fc0808819003f3c8006029fe8003e08e56bb000014800a08006fb00a758805409243000ec080c811006ba8811a0451ac00ac0800b1b23eb9c80420800167052a5880c201ab8400d828b9dc02aa0643e0009e082f01b000ab4809a516b100024072fd8001404b8c000646d855800300800f072d8d7880ba082634700009c811608007eb0e2a38800a37ae44001e08028310108a8802a04677c005602b688000c09d53ff000010801608028750c88ec80321b7780005e080011901fe0c8086080280d006448802a08009f501816c82e208638750000e0819c07e85801b20877fc0318080139d1a9294803603c0e80004080046300dda0800c08000ad030318803c96be500008084a24b0002c080cc39a568006c0ad930000a,
  0x1bc8000300800d2d018a6080280801a93008070802c08010730019d8804c080094d0405608020080137b241420800a08023bf00104480320801ebb00d928804c2b6b30008c082fd4f0000888082223ee4058e0831355000258800208009f70352fc815601a00800ee0eaef40032513f58000c0800373004990809a080285d000bdc802023e9840066080bd1900407080247b831800700845f53000078808004b9e8000613ebfc00040436bc00720bbb900024054798002a080049d3b79b4802a30c300003003eb200002050af400064185b000d208000c108004d50140ed00b41149f4005a8ed570002e19926c00306342cc006239175000400800af301fbf080aa026f14024a08000b3080011504099906620800293080035900d1cd0010080046303c474800208001a3c32e008070080815f0037208090099000001a080017b04d97480047c9a7c000e,
  0x1c61e0000608008dd0507dc80820801c55043c5080a40876c670000b881b008000130f462883de0823add0000dc82281bb39c00600800c9506c54480220800515034a8880120807be9014c1c8066080f7bd002028803808005570515c8800a08003b30c030c80380800067524a3480546013f40022080073700997880384646680072886b2c0094084e29900012c802c0800277138a0c8022089c61300003080ae088ea450000cc805c0807dbf00022c8004100003579abd480240827d4f000abc801808e0ec003c080531d005d2480420801b370046e08054080227300a9f881268c95bc003e2eb77001080805029001ba0822c08002e365cc5884f2080003b1698248032c065c00004465df800080800871cbd818801e025e4400280800757046ecc8030081079900030c806816d9cc006a0aa118003e96401c001208007130afe38806c0800a999461e0801008000610800107037381001a08029a10359e4805a074158000c,
  0x37d5cc00284adf9c001a080e93b001058800408d3c0001a08ace7f000044802808045f5000cfc81b008001cd18f63c81e20801085000fb8814a40325c015a08008cb01b390804a08f1bb900001c804223f90800400800a67002688803e08017ff01654c806a0b96b800b4080001708001190e7901006e08021e5006cd480280f3b4c00c87808fc018a44e590004481da680024080134309caa08010084e2b30000c08032311494003c087ae9100011c801e080bf71000778804656d78c007801c98c00a82a8afc0024080006d080017b07bd8d0252080048b0037b080ba078174024012113400c20802a6b0130a8800625cd74003608006a302f780804c03f5280134080201105888080120a0fd530000148022089fe800446d88b00042080149900500c80240800fd11e12a4807e080240502528880ee08007e10023f4802a080429100412880780800b570b2908800cad1ed00038,
  0x809acf00d4f4807e08048190034808044064138001684914400bc16337c0028082600f0008048002069a00003a080009d2e203c82ae080089b084430805a01e98c016c080095901cb548140080700f004fdc800c06b6fc007c451a340012144bd000fc07783800ce044bc4010605f850003e08047bf0009ac80360800b6f036748800c0801cb7001310800c05e378003a08007d335bf7480aa08000251ab3f080820d8054022a080094f0063e8803021f308005a114ebc000608000ef03b228805ea4deac003056fff4005a0800b650070f8801e02100c001e0534300084080078b08c0b88038080317f039938800608016c300f3a483425faf88003c0800b930079f08004c2863800260800b1bbc3d74802a0800f59001858815408058a900bfa08012080166d049e6c807238ae88015c08000ad08005d101dca100620989a490000148028061c740020,
  0x8001c19432308042467dfc000c0801de1000b0480a2080038b342870803008000c102b2f0801e0bb9a4001e080025705d4f8805a088168300003c835608086d7003a288090567f38005e085c2c100027c803008003cb006e648008cd243c0024082f5450009f48022080115f477960800c426558004e03342c00ba08066b5007338802c0800b230094a0851601b814000a080002908000595735a1000ecd08bc002e0801a03056478804e33111c0002111ea8000c312dd0005808009551f6440800c08016f70101e88006082785100009c802a7c21f80078095e98001e11c754004408000f1010f94800a01b78000660800d690404ac801e061b48004e40920c00b602c510009a0820f6b00011480060807441000870805408c5f05000018801e080871f001a34801e01e8d0000608011ef0189fc803e3cd3a8000603fb140066b91310008208001851610348018,
  0x803daf002790806208005e7040dbc80a0080d015000e4c803c32ee0c000c5c07cc00200808d9b01038480240a526c003a080121d0415e08056082c3c001e8ee0e80078082f9a5000068800a13a6ac004a080468b01a66080841180280144082245d0011b080d00803e2f009b7080f808000d3080059f01e8c1014a080298704f27c812a08003d1011e08807406dbb00036080403f047d14800c0997640046080014b08002e302382100180800d3d015ed0801a08009f7060d2480d0080028300f624803208dc9450000688054024a100082139b54004870bc9c0060080063d00e40c80ae17ce2000143e633800be024c9c00380811b6300085c83cc080013d0169c4800c1af6d400880802ccf06cad4801203dff80356a7580400480800455023f0cc0360899bef00008080660206fc002208289cd000ab08030da5fb00014080177b0009f880e205826c006e0800595a227e8807c,
  0x10fe2400aa08012310178a8800c1f44b00090043e70004c0bd858003049f2480014080035f0740f08006034ad400fa08005cb0192f081b8984580006a100003540f70480e0d9cd14008a4f39a80232080041b2013fc82721ba990010c080038b0104b8811008008a52168a8814208054a9011bec8014b2b794001c08133e700012c8008202444001e08070390085b88028087c337000048801a08003b307dc248036080006b03cf68801e0801fd317ad6480280834577000054806008022e502c0dc80560802e790350c0806c4a6908004c1fc290010a05727400700f02c40012cded08000808015250053c88010080832d001e1880080807ce5000e08801c0c15c0008008001a308002dd026bc101900819b7300042080ec31712805aa08058c700077480060809e87008958800208016db012cf480460801ec7001218801a0800101084cf480065d4948004c0601800048,
  0x1de2000140665f8002a2e0eac001c08004931e981c809e0803b53002290801808000e508006c5013a81001c04594800bc58f130000a080235101080c800608000e30563d0806c080005908000d306edd90062082889b00008c80de080970f0012b88538045348002a0800371022b3c800e044c48004201becc005a0800595008d40801808007570114b0800a0800a310950f4807810ef6c000608000a3433500800c1a7a38002608006fd002314807808002bd01f8c480b8080058f04b054800e08042cb00cb60802e295a340012050760002a0800ceb3d6adc802427665400021b230000164bff84003c080881b000eac804e01adc001827b79f40174334f64002a01a780003c08016130a49d881207b28480348080004308000e9134d6900f40361b0002608066cd00277c8028086ebc3000114806608003479e98f8807e25eaa4001e080078b00b8b0806ca2fd08001e,
  0xaa79e8008a4be7a4002a0800139044a80801e0800e952c4704803008010af2614fc817e08012470477d8809652b324000898fe54001c01e24c00f0083729d0001148006080215b01471880380800337004d08824c080cb17008d80812430a9f8011c080021db2db0080ba127514007c073404024208006a3002d7080e8080004f2634c08080b2f640004e194f74001208003d100a48080280819585001bf0802a08001b108c5148012080024b3fd848801808007790511c8801a080521b00e26c809a030d2001044f022800648bc110012c0806857000af88008080094d810d5880a0045a38010201c40402e408027950014bc80ba495d58002e01a2d4004a08bd61f000038801c134c40005608009c748752c801e0801fa500c48880e2c51b940014927784007608000ef5c44808014080034702a0e8801201cf3401ce080046301cb9881782ae4a80084,
  0x8003d1009a14800e919be800600822e83000188807e18067c00120ec9a8000c075dc0005e080074b012c6c802a0b6a300030af275000980800445003ca0801e0800053080077303cadd000c6c4984002e08001af014c7080362951ac00aa08eedad00001082d00800e3b016310816e04115c023a0814db500374080103f7da0003c080336706b688803801d858004e080059f02f26c800a08057a10007c8803c2c36100020080095f157070802a0808d5f002f5c80ba4d69680084055780009a40308c006c09a29c008c080096bc7c3dc8046080065b17e89080660947c400060811c3f001518801e080064d00d76480326ef84801981f428800f008325ab000218808209d9f7700000c80a2080b26d006900817a0805df10015fc802008012b527ebc4806401ad9c020a081b3470001b0800208175e1000544801ebaed500058083bfb1000600804e080f44b003bc4803e,
  0x9c3380064080052fd6290080900805a77000f6080ba84c9fc00960801da70e8440804a100c540024025a440018080403100cf7c80720979f7500001080900805957021bf0819208001a50089a48010080023905dda4800e1907b0007e03648400c608041f90039b8806a0800641138b9480c2019c100066080d53100033481060800c5b001bd880d85295d8015608037a900902480c0080091d001d94801408019c7006e848016024ee80074080001f13880080221a2464014a0800959737ec882b880b128001209e2d8f00000c80560216c80022080254300180c80328e8f40006608000b508002ab021dcd009011b394002e080013d1b730880200829467000d58805a0b0ca4005a0802e33000610802a080010d013364801208072d9002bb8818cb0e540000c080089f008138808415b56000660800b3f0021948006082ab4500020882f208007eb0129fc80c60801693001f38800c15da400036,
  0x800dfd300678800c0340b0001abbe11c004803ead403f4080170f00215480ba08093f7003750801208002f9009b34801e0373b000b003cf10005808002c549410080620802b4b0045748034085ef9f00006c803e024808000a08022250066cc803c0812b87000234800e08035e70023b08048088d6000ee08356b90005f4801a0814ea50003b0816c0ab94801c40805111006130807808000a3038540801208019a9000cf48016051bd001020fea8400380316c400361b47b000040800257012b5880740c93e0002208042c500e82c805608dec710000108022ad91e404bc08e4ff100002480604c0eb4005c056884002e08003d704a520809c083d7800d2080114501eb64801a08001070617b0800c3edd78001c08007f72ee3c080022b9aec003c08026ef063544800c616d0c0036080202907ec40807270fba4001c081f11d0015cc800e03faa80060,
  0xbd0f74013008009ef0af89c801218406801a608003cb40887483ac09044af0000548044080045d00f9ac824019cbf4020a08081b30002a8800a58410c00261b7d380070a3cfc800140800c5b01f63080180800dcd1618c0801c080276d05dd988066034fec001208002650800683006f79000808000a708002d7098829005464d1e000220800649085a94802a5a07080018080368f034b18801e0801c3d13218c8008a75c340078080d67b00019c807608002dd00ed3080de083bd40002080008b39b4b0808a080035f0056fc804e08002593f0e80807c1028e801220d966c018a6ce190000c08004ff08f77880145e763000d20279ac01ba08c4a80024080003b080050909bfd101b892d260020e69ba6c000e08024cb0137c88040080002b084078803827beb8002a66aea4006608003c7064d38802a6ce50c006a0803f79001b308020037030005808002a131f740800c,
  0x802fc3000a34800608000e50372d0809a72f564001e5a61e0008aa9260c001e08002bd0120f08006172e54004237b840008c1098c8004c57e4f00050027fb00028080039700762080303b8a40001a38d0d40022d93ab800140800abd61ea60802ecc45b4003c049fa4005608004192fada080040801a9300094881ee081b1210004dc869a4830d80050080da1d0001488006080af4300941c802208000fb063dc8802c0805c75029fc080840807beb00d3d8801c16b0000014080425b040e8880160801df5111abc801e08000e50800293013231001a080048102ce84803a0eb8780006148c4400060bc0700030080008903e730801808074dd0013e0802a0801e95002c04801a08003fb00f9388018644f48004208189b30023b4804e04a60800349e7960001808009550169b0805005eed0002e086b0cf00021c8018080763f00054c80380806c7d000514803c,
  0x13010c000a08007bb9e2440806e08043690082fc801e0367d8008e0801a870bb8b481880836f2b0001348060080035519e9748016315150000c080044f05d558802a082f4e3000774801e025de8002408000611c3fe080480800d3f00cdb0807a0b4d54004e080576d002c80804c02c5980068080a75900af88800c08000e506010080040c3a68008608e1d6f00001c825e050710013201c9c40414042b3c0016083a1b9000168800c08018c10026a0808008af5fb0000a0804e0800eb9371d64800608086750008a8801808244d5000ea880dc08002230088b080241cc63800060816381000744803c080085f42561c801444e10c001c080063d05de34801816005c000c08029a100174c806c080177b018dec804e0800cb30073c880c006cbb8006e13b7cc00480f36bc00100802b6900a79480360838435000150801a128c5c0022034998002607a18c008408015370265cc8744,
  0x815e1b000a9880600d53a80024080163d016080801812e730000608000b508003c704b385004408cbdc001e94c880022286c5fc006a05f5c80090080d463000288800634fa1c000808d671700005c804279bfb8001008aa98008038ae08004c0800209104df080900800bdd03c750820c080443b000788836c08172750000e08052081d9450000b4803e04c9c0000a0810cd30002f480669161a0005608006cd0f7a6c80ac0196d4000808006f109059c824403285c006286be80002214d18c005c08054110006dc8010a301c4000208004c70d4920808808a7d1d000030807a1806dc005201a59800482f37d8000e7b633400421daa18001c08000830800833028ad10026ba84ac007601cb7801dc081cf5d0005e084a287fc6c00ea0812e69001128808601fbf400182043ac00660800ffd0181c080300ac6a00006,
  0x8094a50047e0800a0800b4785e06c801e130bf0000e080159708a2cc803a0800107080023b0c10810026082adb7000064801e080149f0042b880540832057000310800a0802b4f05117480080801b9d00203c803a080395b05cc88804aaa7d04004e532bc8000a0803cf10036cc804208186d90001b0802c08178a30003088030030368010c0804609000ea0800ca9d0580096c53d84001e08001c154fba0801208038c90005ac801405333c00063649e80064890280007408000531ce058812098b76803241dfd70020a080356f012cac825e080c4f7001f408018080364f0051d0800a08000ad0370d4804e08002690287a080060800b51b8bb34804a080014bbd71c0801e0800f0d0066f480460801f97003468801208000711677cc802a080038f04c38080300814b39000960803c082270b00016880080800bf50015588046095454002a0800853012c78802a0800b8d0f01748032080010d030400804609595e700000c805a0814227000e40809c,
  0x8984000240800293080055d00bf39002a084f451000104800a5dcc3000180800d2d0086a0803c080046315964880140800af3004840800a0815ba100048c804e080299b0097508008217000001ed8ea14001682d7a8003c080e7d700312081d6d964b4027c080a0c900043c827c08001f709b41c80880834b650000b4805aa8174000e40ad1a80042080108505c574803008011f500feac800236d9f0004015015000180805f6300cde08020090c20012c0eeb68012629353c000c080313900049c80167a2c98004e082529b0000b4800e083c1cf00008080047733e8001e080470f00cdd4800601c170009604dc94001813ffd40020080540d0003d481840809f3b0001d480060802e0d00228080262478ac002808032350617348062080007f567ca0806c01c85800fa0800fbb06120c81925f8a70002c3bc5e801ae08042dd007b248482080125f038ee8800c,
  0x80016100ebe0827c968e08000e2f35f400182577ec0060084f64500028c80042b3614000e08017e90018b88006080081505fac480340817a8b002364804458bd4c001817790400b20826a35000528816a0801e6d010dbc81d801a10c0018080040935a9cc800e08040870019e8801208003710078dc81085951540022080002f0d2a208054080440b005538801a0812b3b00202480040800d8d7defbc801a04be980006113b24002494d0a4003403cedc00380a78e4005e3b84a0014a0801e25002f64806e0e063001c80398e0030405abb8003643592400f60802e390acf8080720801ebb0063e4801208042cb00235880b0080eac7000a188022029634008c3903340012080446f00abb8803608018fd0012c48058035db40012093fa8004408a82e30000b080ae09a30c01b6080065312a1d881a414794000220811593001b84809e,
  0x843133000428807c73b69001c41863f800e408028670026e08250080319f0363c080060803383002094809008d7b9d000084800824dacc0012153ce0001c0721f8000e0800ed100b014802a08118270004788036a023c4000aa3da480068082e871000098824a05496c011408009eb001854800601b4e0000e283b6400302f6c2400760801c3d000d9880ea63d77c022208364270001e0812c0800aab09d8788008641b88000408264230001b080200800ffb03a73080960800a635711d4803a08003b9319410813e0800295005d84804a1a79400036a8a064003c0800301024d94805a08184130001d8806021ea28006c8c5150000a08002690800355025a650008080015d00c83c80825ac91800440780e00028080a9130001b08038090aaf10000208022045dd40020082d2e1000154809018526c004013a61c001a037b58007e091306500001482b6,
  0x80095f0ec464800a0800f5b4099808048080718700225080320800f6704060c801e07fcf0003c747b6800de0801f0f15b344806404ad9c011c4b982c026408004eb114d9c804e01ad5802640802615003430805e037074002c2f086c0040080003518f624801e0807f63001260802a080017f76edbc80600800bc300a62c826c084e71500017c801e0eaf8800b25e4d2400180ebb9c005008004b1004d84805208005030911a0801403baf800e40805d170004d0800a0805fa100c7448012031d58001edbe46c0054080928300e034801208001010515d0802a295f4400920800445831e6880540816e43001510801e0801327003af4801c080045501356c84d0052144003003e554000a0800869001f98800847de980070080080f00a008806208079a3012944803002698c00103158c400a8083386b00042c804235b5c00048492e10003c02b0980008,
  0xc524f10000048006080026b1bde10807c0804c550004c8800e08755c900011c800a08015d71b7e1880020820cc300008c800a08f9d0001e0374c400080cbbfc0036080f7690001d8801e080883d002d4c80660801c2d1ccc90804208249c0028155d240002cbd8a8000604571c00242be614000a068910000e0804c7f00bd04804227eb700108c0b6e0006a083efe700048c800e0800295202730807c08028510013f8803208000bf015ae481001cbc3c009212dc9002a40800dbd004c68823005e7180076080a63d00a47c801835ff1c001208002f908bf3880020800851c43e8c812420ac84002c08511430000bc801e0f8338000448f2a0002a44a4d4001423dbfc0010080028313e5ac808cbbd9ec0040081d2cf000414803808451810001f481240804e9100480c8030080046325e93c803c080108700a2e480b60804357001ed0822608018770361d48008,
  0x8069010004ec805008001eb36284c80042c205c0054c133440162080007108001cf045ed10038081c5bf0017808018405310004208006f700fea480240a0b5c007e08002a1009d588040022188018098d22800504ba85802f86a318801ec0800481003de0803204973c005408057b501e23c8100080011505f2bc809839767c001608054df035178800608d86a100003c801808732a700018c800826f4f40066080f25f0001608010080116f1b6c00802c071c38007608009072b9b3c814c1f77bc0024080c25d00058c8012144bf80070080003d0d4aa8804408035bd000dd0803608257bd0000f4804c08371d700009c8002080103900a43880360a4bac00180862ce9000074811e080160f000ab082e815e5200450080020908f400820408004d503c678802c0c6ee00034080042541b848806819c9d80006,
]

theorem S0 : RSFrame.seg 52065377000000 52065377997574 0x410400000110500114004514500001515511154411555504004554510154511155144000515514054514555144405544154114055514104414554515114445510110514515515554514515505554554555554555555545555555515155555545545555545515154555555555555551155551555555555515555555515555555554545554555554555555544555555555155155555545155555555555155555555515555555515555555555555555555555555555545555555545555455555555555555555555545555555555555555155515555545555555555555545555545555515555555555555555555555555155555555555555545555555555555555555555555154555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555545545544555555555515555555555555555554555555555545555555555555555555555555145555555555555155555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065376991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065377000000 52065378000000 52065377997574 0x410400000110500114004514500001515511154411555504004554510154511155144000515514054514555144405544154114055514104414554515114445510110514515515554514515505554554555554555555545555555515155555545545555545515154555555555555551155551555555555515555555515555555554545554555554555555544555555555155155555545155555555555155555555515555555515555555555555555555555555555545555555545555455555555555555555555545555555555555555155515555545555555555555545555545555515555555555555555555555555155555555555555545555555555555555555555555154555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555545545544555555555515555555555555555554555555555545555555555555555555555555145555555555555155555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065377 * 1000000 ≤ n → n < 52065378 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065377000000 52065376991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065377 <= b) (hhi : b < 52065378) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065377 52065378 RSData.cov b hb hlo hhi
