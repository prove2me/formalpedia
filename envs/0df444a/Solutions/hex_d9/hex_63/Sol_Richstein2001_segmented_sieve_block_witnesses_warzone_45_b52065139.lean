-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065139
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:51.924487+00:00
-- url     : https://prove2.me/submissions/7e1c3d65-591c-4206-ba92-970e33051398

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065139. Every even n in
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
  0x8005cb092b50802a31fd1c00780800373111084816808003d70f03fc802a14af480014080031d004d608034a51e180078508fc80008d61a98006008003f54db6e8802a0878365000064805491cfb4003a0803191000ee88006029274002a08000290bbc38801403fd400034042a980038b6169800ba08024af0010e48198081e93b00025c809c056cb4068a08002a5080059300c4a9006c080084123a820801c0811bfd000288800603e1540026148010001c080041902f0588032242e1c00580800d870024e4801808009d90075fc808a0800013080035b36c901002a0d2aec00085fe1b4003a0800d2b02476880180821385000318803e08001df013c0c802e767fa000a20a7874000c08001c10c017480080456ac002e0803f59033288809008002bd0100988030026fe80014021890001e08001a5a04434803a080049351e7008002080094f005bf480a8080078b033b2c961a,
  0x80319f0049e880840800bcb052f90817a01c03400c0902b7c001608000950ec7f0803808021b50015e0801c086cf7d0000a88074081920100160080d8080373f009d30821408006fb016c088024080085d002a6080b4080017f0fb448800c0e33a0001e08006230034bc801e102e580080080041901faa8802208118db001e2480f0080189b15e214813e081fb5f000bb8802008051070081b8803a08000df8964e480029b34b000420800071080029303d6f5004c01fc8c004208002bd018510803c1cdfb800120800de705f4b481380a97f4011626366801261d605400060801069009ee08042080011b080045501508d001e67b8e0010c0460f8011006494800f401ea8000b633fcd402da080050b04b1e080a4043c58005a0800427005d7c801c01a394003c0800287273c548026083b580004080d387000120802408002f90a363880142300f00136080002909ad948072895f200018,
  0x2f34c00300801cb512f27c851601eeb8023026481800420800b6f00215c8004954c9c00320f5a0800580536b800323cc1cc004c31cc440050080cfb3007a74803605e030001e08016ed002f8480c4080035b00d71c80780817d2b00023480b00800a93a7c03c80a608095170004b08066029514000808014bd09f22c803007befc005208000a7080015b045511000c5cc5f8005c0800241061e80801206eddc001204ddc80124080169300939080c808021410394a080660b194c0078080001d0eb184c0100800377021444822e54829802ac08003a101fad0807e6c8334000608004250800923003c49004208002ef09b58c801e080032901bcd8800808029d504a0c880820315cc00020800b89003110807826980000340800265080048b006a09004e080107900155480bc080302300079c81120503a00206d6720c002a36c500007e080035f00430c80420800c314e8d808024,
  0xb97e1800700fde4800060800265008d9c800c0812ac10044ac802c0845c4300004480726ef098002a15557c000c0806d3f003404807608000477f54e08008024d30006008004453ce75080100804e4f01671080aa5f30d4000c080d8d70001fc803a0800293020df080fc08098c3002cb88032447f1c001c9bb98c031a08053b901751881aa099c93300001485760b1e98000a07ca940024aa1834000eaa5270002a75155c000a100002b254298800c080215f000b10800c5cfd18000607416c0054a5f3b400240937c2d00003c804a0fb858002e4c926c003e3e0410001c0b00b800120bdec400c29dfb500010080011901053080202d39d0007806b4e0001c08068c5001ff880060806fcd00060c8030080136d2301b4804e0800833003de0800809b6e2300001080280800a75cc0900802c06ca7800280801085024078811a,
  0x1ab48001c0800199dabaa080089b40100022a4a2c4004408183cd001fe4801008011ab28b864802c08001c14e30648046080098f004440847a08c892f00002480c8083fbc025ec68f80004e0802519002894801e9146d80016222c6c00062c18700098033bc0001c01c18800540801c450017a0806c08001df08002a502110901e2458e1c01149f167c001c0273cc0006080042d1d98988030069eb800120800e1700120c803633a2a8000e08024f704471c805a0200d8002a0b890c005201a46006c862257000100800dd508127080320809ebf00d3e4806402d774001a080093501e0508016080fa2500081c802a6abdb000140bc248003a080071f00acec807e64f518025211634c00080368440066081f46f000548806008328a9000058805208e38c0020081087d00016480061a4568002a05198c001e,
  0x80009508001cf067321001a08004a900682c8022080bd1d005508802a1fa10c000608001a308002ef009fd9003e08e8ec001e081ec7f0009d080a0080006d139ad0802608067850009ec81b04b247400ca08002d700549080f09058500012080276d00467480380408ac000a08dc397000018802a3400440048083b1490000fc80421867e0002c09c76c9000008801e08001bb08002ef02228d002e100004f1f323080ea1aea4c00c08ac954043e080012501cf20806e0825213000ba48028c2f574003685237800320ad1dc002206db60005c082ab9b0002f8800c081db57000c70806c08001df2375088004080015b08001cd066ff1000e22aeb400180800b8d3f040c80063008f800b408988a90000d08036080cb53001c9c8042b49a40000608016070013548096080385700209880880aae380002078004004808090c1003e74805808087850006fc802a09cde00080080083f003860801608085f900858c806e,
  0x854f50000a04a10c0024080163902c3c4804208005bf0103b080080801ad70736008018080034700bd7080e208016a9007e6c807a080019902a69880160800eb72056bc80600800a57002dcc812c0801e2b02af8481ce08e008020a082d953000054819a0800d8501c49080dc0801eef0076c8817008070ab000cf880160800cf1003954819801faf4002604d2f0005a0801c1305e4cc80423d404800245e0e70001208030950024d48006080038b009d0080040804043000a38802408022870c087080600dfe30001408047c3044368803008033f1006d788078071c08005a080686b000454815608001190177c8803a01dd5401761c6d9800521ba7dc009c08002b360dac480b44a3094002c03c9d4001008046b100585c804e549ba0008602ce5402c4080161b0057bc81b60800a2102596080960803ebd05e9e480e2080009703177080500800ad95213f0801c3b7cd800020806227009a04803a,
  0x325e8002e2270c40024080a7b9003f6c8006080903100f438800e08000bf080014b01f64d004e0802a5f007400807893d1b00030097630005208010f3001e24802aa7c748001e17d804005440782c0032207a900246080026907b5d4825208001f720d7c08064080004f080080502e39900300800067adbd8880264655b4004091ad9c000820770c006a04efd80054029c40016408002e70076b88354080002f04e070800408007f70800871002929001807420800361cc2cc000c0857f730002348014bb384400469427e0001e0822319000c848012080a1b700a680801208001514b4524808007de0c007ca41c24002a0801f39073bf0803c4077d8008a15f20400aa08106c7005350812008006a3012d90817ab40224001008001f300843c8044693f64000c086aca500002c809a14ffe800320724b40034021f0c00180981a6500000c800e,
  0x5b240003408000bf080015101d629000c08095750006c0803e37a36c009c0c5d8c000c120cd4004208023ef00349080240c6ce80006093bd850000148076080a9130096908018080ab73000a80818c0da0280158080240b000e48804c080029508002dd008a61000628842c0026080090518e3d8800a22cf4400260808fb7000758801e0803d2d000a64801882a74c002449ce7401129b5e90012006a9b0017a08021c7000a1481eedb1b8001182cd0f00038be906000044d9d48001a03ec7400360808065000728801803d448002e0632ac0176080478300074080d60336b4000608023f909f6a8804a029294000a169da000080a2850003c26f1880058083f3a1000588800208001a508002830105a5004e3b4d78006408004b102acc0804a25a82400a8080004f0800185032a65019c30687c01ac03050c0130081737d0008c48242,
  0x1a4608007e021704002e0800071140cd0800808c0e2f000020802a080913300170c80363fa220002408008330106a88046080051101b3b481b608015c101236082e808008a500b730800c0800cf111a258801e3229ec0008080279b01f3fc802e08002a1164430801a02881c0054111014005a2a7940000c080020b059fd8803608020c5001a24802e08002c50054608002080144d000d2480060803f370007108078108aa0008408002e303fe08819e0801ca5002a5c817208016b50523f880b053b44800840801093538850801e080120d02c8cc801208001bb08a610800c080389903c068804e01e8fc000a08011ab0048a8808a0807151012fe480060810cff00010880240811129003fc0805013aba0015421f4f801740807e350059d0812008009430239108068049a00007c080025914668880cc01c35002546417c80190080062f060c78800c08000ad0eec5080260801f9d027b24803c08082450021bc8186,
  0x803cf705366c8036080017b4ce4f0803c22488800667ab9840030063b2400ba0292780028080074fd7284880d8048e58001402fcf000901503700042080040f01e2ec809036ffd400d608001a519392082960e2664007c0c5cf4015e080116f00e8408174080247904f718803c023aa0000a08004456d6014806608001af034e0080060810a7b00035480740808e510060d481ae08000e3027e10815c080004908000bf5c1fa9000210e6ac007e08009850246088046081449d0007bc801e0800239080025700dc510068082155d000560801c08000df08001cf034f6900020800d01031d2480300b9aac007601e9d8003c2bbba0000c0803d7301bfd8800c0800ffb1fa01081b61d643c01b00804bb50011f48204080064d0080ac807a081790f0001e8801208001d300b20c801823791c0012a7d350002a080069d002b24801008044bd000474800e3532a00054ac27780036635c8c0042,
  0x800b1b007a34802a081f0370001e08030080cfd10033c0808c0255e8023203986400540801b4f029b14800e080138b000e00804c09b4273000018818e11c7c400ee0834b230002d0813887de0000740804eb500045880900800b3f0f4a08812a08000bf080016f12dfa5001207b180001a080029301b8fc801812700c004608008c31d5a7080d408000a30800859016e690018080296f00b69880ea08004cf004b1c80340800277006a2c808607e89000041f0698003c08010c90482d0805010000350bd31080660948040018082874b000214802e62c2f800180809e6f0076c88006084738f00047480120803ec500748880780456d801042ddc6002763a477c00825177d0015019a8b00402084b8d500003c80180803775064e3c804e096840000208040210008cc803a08005d5ac66c8801ab002640046080144528d5388024083073f000240800e080006b080059905737d007c0800c830055bc801e16d010001a,
  0x802875004c7881c8766f480016872814002a51a4b8000808001b1019c58801233b67400340804d2f000b7c810e080092f004470800808079d500074080fc108218001e0800779002b34803408038dd04c92c80620800b991dede080640802d0700aed8805a08277b50008ac801e132f180012214d3400203fddec001c0808939000f6c80180801a69005dcc805a08100fd001f3880080930080276022a740252080043f034118800a08000976d8f8480449fe894003a095da8005a1e3714006c08000b308c16c80c008003a9005d0c805a4c1c88000e0d75fc0028080a8a900b76c8054083d1c300005480e0080036d077f6c805216344000140817383001dc8804c139200019a08006d30c01fc80ca0800883003c18802a2fe6ec00060868cb900007880200822963000088801e5d429400102ba1840068081386b00013c8078028174005a086288006a,
  0x4550dc003022f71c001a223f480004080058f3c162080440800d1f028e38803a08081af00057c800c56b56c007a08099cb0002c880a8080653f006f688004744540006e08004e103124c801241d440000c02a0b800b2080062308285480240318540014080b467003efc80b8080013d026934840e272dd8041408c3fa100006080184f4af0001a080a54300c9bc80608566dc000a080033b05ee48800e0805b8702bde4806408016eb000a2c804407193c009c08050fb0005cc804811a134001239ebf000701a1990004a166c0c0004080010d08001c909eb5d003e0819b910003e88004058f500042080097705913c800c94aa2400260801cc900a2f88054080017f892f00800a080111500408c800e0800bb90029f080ac036588004a080438b00a354804e0807079003cb8801c30dd10006e080007f082924805a080036d05ed80800c0800cb91c4fd8835407ed4001d4,
  0x3023a8006a081a3cb0005c4800881dc6c00ca3231f0000679629c005408059d1000e6480300800527003ccc8084ce2cbc002405786400180e13cc0006061cb0000808318410000e0800c139228008e0803f3700078c8060509094019412b29c0016080463d00b4a880260821ce500075480520800935031c388380080539f002738819e0800cb500ab94805465d5d400ae0c7a08002840e3480006087f73f00008480181bfbdc00300a986c006808414350004fc801c8a36cc0062080983b006590800a08008291230cc809607b1b0011608000c14a22a4801e080016f0299d8802e0801c4f00386480442e78c400d20800c11003b0080be080035b4ddf6c82be0800a49006078842e080ecc3000304816c0800779079bb4804a0e20c0002408004bd26d3088036163274002ab39c18000421d47000960a7a0c100000c801a0826fc30004d0800a,
  0xfce40004808006a3b926b080060800da3047f1c807409080c014e08184eb001260800c02f508000c08071d10006308062080629500503c80040806d2b00ff9c803608002dd00b1488054080052f2f3f108008080006d058c00807602a74400480801e07000834803e0801ae31d8228801608010bb003c0c806c0800ed10082a4802035e6dc0042081dc9b000140801e02fd8c000c08003f101cabc80300802f11064ab4800cd53124007e05ad28008208000293e0f04c024080186700351c81d6085409d00008080400a950000d40ac1480048d5fe78008a23c51c038e0817e3100151882667027b4001c1c2f24006c0bb92c00ae080051b0069608036080033d03f1a480020802ba9040790800c0805dd7009568800ac0276c0032344e60006a01ffec00140800c91004bd4805e08647f90000a8800208547bb00014c801008061ff000b0480a20814ffb0009c0803e0c2ddc019e,
  0xec8b000300800eb9001dd0805645373c001008019ed00c7748036081be5d001d5880421737fc00aa0811677000dc0806c0800821a4727882ca08099d7000c2c81c8035ca400520801d99005820806e0801c99012afc80160800f53001038806610a9f4002601fe8000060805aa9003c34800a08001f718e6a0801a37aee4022c0bc3f4020c3ef39c007808a519d00004c800a495ac8003c08135a90036c08008080c145009a70803a97584c00780803d7b00182480540bcf64005a75a470007e9ce7e4002601cbe8002e080008b10c644803608009890ff72080420802f090010ec802c080013308001c102c5dd00a083e824002a08001851738b0801808027b9037740803c11566800363c578400240318b400260838c27000058804c2802f000741b19180120082634d00033883480800ffd0107a880660673ac02fe0805f3b00e1f080500566300028,
  0x514ce0004a3274fc00102f2284003208013432fd458804c0c0bd0000608002230608c48014093346900001480940812be90000e4805408e3f6b00002480440801a23186dac803c0b9bcc000c08000610f6364804c080058f00b8a4805a080015b067f08826c81f8f003b808004270800593005641008c080bb610006b882200807cd5003df88006305e4400320a97180048385cb800be08031190012b48066080028d0161a0800e080891b0001fc80160839551000078801206b784002c08002f5007c5480342da77c00620800907072530800a0ede4c00920a171bf000008802808001b716255880b404e240003e2383f400a20a9d000016a42b0c001a08abbe30000a08166080065b002c6480e03f357401561ff058009c080405d05af50800a08000890dd874802c0efc5c029a080014b6602b0807c08002815fb1e8813e1aa15c01740800af1357324802c0800e9500275c8016,
  0x80002b06726480120800ddb453430807806c0e0000a080055736c5c4805406b66400ec32755400160800905a4be60802016f8200012083082100008c806610e0d0000a0800cbb202ee48006d2f3f000180d81e0004278d254006e081a459000d0084b4081162900148882d229195c001e904ec80028578d18001e0803a5100048c803808009f70308cc8066080030518779080348c7c180044028700000a62f58c000c080067f025b54800808038d7000cac804e02fa580076080a44d001764807808000250985a4804a19e278010208008bd003214801c04d4fc0018080039704017c8050531d04003a144df8008c08014d5002c6081fe08658cd00010484900c09e40098080bcb7000dac80040957e4003203ed38001c080114502bbf0803c0800ffb11bd88801202b14c00860891031000038801208002830656fc80b208000bfb9cd008030,
  0x8153fd0006cc800ed3de900060080015d08003cb029ef1004e0809ea10050bc806a080014b080024b098521006e0804751007ce4803c08011f526e48480047329fc0048066c24017069025403d80804c7300b264802a443890001c04b048006c02238000aa0803ab700eeac80c623f42002804a6d6000501a210000220a3052500000c800213a468001008000e334e978802c08004eb033640805e658d0400200801145186334807005f214003008001f36814ec806808018d1010294806c08018070021f4800c0c140c00100803d3f041ab4801e08240f70009d8800c0802f1101a850800c080003d080013d04d989003c081f523000540801e50d4a400120761a000120800761003804804e06ff6000360810d89000c9c832c080384b00aa5483580f6a2c0036606fc0001209c52dd00000c803208008dd160258802a085494100021480220800a931851608014080305502b9488024020410007e,
  0x13145400b40804fa502b44c80aa09c7e9d00000880167a19e40014080068318e96c805408000e9023b648012080146f0017a8809c08331db0001d0804008077f300399082dc080030104f008801a08009770493f481c601b0480498080179f011e6880440f23e0004661449c001e0cf13800240408f0001a0d5afc001e080000d080004f33b261002a04288c002e08016b50ce610802c0800095080035508b9590066a405cc002e08000830220b0808a08022ed0c1a64806e0804e2b00344080ae2ef0ac00460806c5b00f1c880084b21e8001e0806443004b8c801e5805700036063d54007e103678024cd8a3900022049bb400e60b83c00046030fcc00121518f000aa06910401a49a7c0c0070198bac01ac94852c01421f8a08001e08a4b6d00002480120800295036948801e0801f0d02790c800208001394d9ca8801608050930106d48060,
  0x8001753ee67480080801d89000c148010087a845000024808c0808dc50001b480840d21f40172085cc8004e0a0a7c00065f0850002484a8780014080310900866080d0019bc001fa40138c037e046750002e05c3c4001205ac90004208014cb001344806e08003d70c50b0809c1f89880148080092510c038801e0701dc0026080051b5efba0804e08296110000bc80360558c8001603659400ba08005f30ceec88014080d085000eb080be08009ad0afdac804403ef9c009a0809ba700019880080802b27035ea880360dbbcc002208001333c0b288048080096b0155b8804e0800449151c4480de0800047034ad082120800ec300968c8306d0ec4001e6097560d00001480fa080044f430f80808408006c5009348800c0800685003960800e0801d09009244807201f5a0000c0a28ead000008804608065b9001d948042061698001808010870051788056080fbb1000bcc801c,
  0x8008050174a880180803ba701be88805a0892140014bde024004003b70c001893189c00120531d8002c083e0290004a080460d6464001a1000053178720846c0808dd9000b88832a080124703f2f4802ab54ca00006173004004a0817f210002c080120c0f8c00280715a400380808ce3001654802a0436e8004008001390396d8805a0bf2bc0276641c5800060800eb1001c5c801403c49c000a080010d08002b306ca210026a5930400240803e0f002144804608065fb000480804a6b3d74000c08a99db000064801e0802dd30007a8802a3387d400820582c0001a11a14c009608000e936f0e0824603a55c019e0807eeb0071f8814402e730009c080341b038b8880460801f0f0061ec80380aa83400162aac50004e08024f506ee7480960821329000078800c08001f77b0ab0803c0807fcf00bb38804206423c00d40800fd900454c8040,
  0x80097100c29480b608032f9002cd8801c08010c100150080421a889c003808082df000c4480660844d010001c0802817a630002008464450003b0806a086843d00003c808607d990015a02af6c00363fced00006080132706d59c801e47e848000e0825fa500007c80060801087111d4080700867dcb000060801403df7803fc0b854004d4081a91b00027880040800d87008df080148ee118002a53325400040800f7f07d184800c0806e33003b4c800e0a2d5800463df9a40036080006b080013939a5610036206e8c002608036b90011f88034a97c400014035cd800100362e80020080023301515880360802bf309362c8060080d5230076ac8022024a980030087d8630000488012b2947c000c0844035000054800c080023b00fb648012247650001208004d552a6ac802a08033f10037088084080071f04a6d08060080006d080059506225100a80801db7074be08020019fa00064,
  0x4a0ac00504a79d400400802a5f0008c4805a08043e1003df880a208000610800985029185000640558800027df6ec002a0a53d0000608006c559f2f48066b2b968001229983400b8080946d002244810408016bd03ce54813c0800359098ea4806c0849745000054806e02a9d0002e08377e700018c804a080017f13c78082620a8a2c02ac08001a3080052901aa8501981bc18c00440805d5500088c8006081b2d50003e0801001f680001208003f108cebc8038081b1630001648012080161502a42880100800611003738809008002c58119988050453f68000c0475700126078b3c0244225a5c00200e28c4001604c4d000080800751050c80801201ef74009a056628004408011d12e28e080e4080033502ed98802208173d50018b4801e0f6cd8001205ab7c0086081b13d00012881620802ea509ccf480420c8020031608001af080035b037df5003818372400d0,
  0x802ee70030808022080f0c5003ce4803c4e6c84002a08007ed032eb080f0bf15d00546080050900b8ec800e0800b7b003478800608001df01ec94805e080d27f0026a0804e02717400924731e000280822fb7000090801e094a040014085fc3b00005c802a085b8410000c880760df5cc00f6081619b0019808018080035900a6b080140854680024080049d0048a0803a0802ec305334c801e403890002a08224e90013d4800e77f5c000fc23ee98000c15899000700849b3500003080081aa340000a09a3a400fc09deca900000c807408008dd00490c80b2d1aa98010a080266f0013ac802e0800115052f08809e080458f00ddec856e03f1e00068080006d08001cd0975710006080425500097c8064080005316cbcc807899e334000e08008710024b0802a082ee2b00010c803002263400100801087004374805c0802fe7035e6c80524b0600005608036bb007b44804cc015e40018,
  0x80217300167080480800fef06d6008126080692f000c5c8058058cd4018e0801369000cf883e822a358002c0b05c0000a080010f080029502172d0012080136d06d0688006080179b147ec48066080004703aa708062080058f01d7bc802803bc6400865dd4b000600301d00124061a58012e167b24000608004cd03ab20801008018b9000900801808007278d435080421950fc0030023ff4002a082ef750000d881ac3476c000e8083611500045080569f1b7c003008329a50002ec80401810d4004e08001df35f2c881940804f0700092084680801fe102f930802801b60000021bc9bc007e0800d55019f0080340801c09001a58800c08002f5005e80806808073f300757080060803d7b00679c80ba56da1000340800e2f0d4718808a0813c7f00021c802a0800c8309612080303bc400004e02a6b4003e08656d7000028803a12d434010403dc54006608000e9022e208090,
  0x49bf0002c38f348003a0801999000924812039eb1401f8171a44012c0800b5d001ca48366080018500f5d080300800af3001770805c0e3a38002404e1f0001e0818c2b0011fc800c08002dd008da4803a08003cb10c51880200929163000028802a08070750044bc800617cf680028224988002008004fd0374d880d2080016f08002930506cd00a0080103f08433c8084080254b0006848038080114501af7481f018a284003279b3f8007e0800d8b0011bc80a22f0948004c1910a0004ad7d47c001e08034a5029690807004d250012608b86c900009c8266c4b6880058080c8ef000618806206869c003642eb58004e082f85700067c808e1fd940004808004eb009b108036080685d00fc54805a57fe10003e1d958400220816dc50020708038904660011a11ca1c005808000c701dc7c805a080011b080016f0146b9006608004190274bc81c4a16da40072,
  0x2aabe4000608021b50007f880aa15890c00300806bbd011924801608002b301add881c205b11c016a1933d000dc0803533084a9880142a3490002e0810c3d0011f4801808a949b00006c806608058d50020b880a80800b5110315881105831980436080031303c174802a0805125000d0880060800e59001644800850d53c00840fb504001608002873ca998803c08004fd211e0080380a33b630000108010082ba8f0006308054126d38001aba308c00180804aef0009dc8064080015d21cda4800e08003c702108080f00809af30001a0802e080163900f11481640c7459f00000480d80805c2f00125c80c60800e2f1c7cc0803c08008410224f88004080008b69a2c0803040fce000440806ebd016498801609c84c003c08011c30025448032318670001c0803c970041e8801e08007513e04248048230c94010e08004690110d080ea08018df1b014480920801fb5008e58803c08002390800287006a410048080055105d7708010,
  0x6abd8004208011a5068c648074080229d003cac802813d9940050063f44006a080003d18b118800c081aaf70000c0803e0803a79007c84801c0800b110b705480f80800eb901304c80460800053080051b0766b1001850c9a000500801ecb0c82c08058142d70004208008710052a4805a02ca480096080007f18932480200800509003d5480a208019fd0224c8802e4fadb4001808001f38dd0a4800230dbe8001e25aeb4001c087df2f00002480d20800025080002b189a8100d4b9ba3800dc0809d270002a080129b35ec005ab604d8005c083aa9f0000b0814a3dae54006009014010000148148a5c6e4001808027c5000b1c809c086703700005480063e0958001a5d5b9c006423a30c01e2047a280178080e585000df881884922a8001207c48c002a08002090800347018101003c2be2d800180822a75000ab8807624d1f4002a0800977007a28805029ccf80082,
  0xb9649000a2080100f15ae3c808402469c002a080032b78cf9080c204efdc00061a67a0002e0804bbb012264800c0c9ccc0002080059f005f9880220800283005c4c8014025ebc003c0803a1300093480a6019cc801a032052803d608411d7000414802a04aa18006e0811f6300088c8126086faa50000b0805a08077f30001fc80240820bab0005bc80400800295011c0480aa0804c150005c08040080c59b00984080202a8d80007608015250010ec8066029cb80006107214003202e0180018174398004c081f6070002d0804808001a3045c0080502149a00010080800f00c540802c08010c900251880160801613000a4480680805ffb001a0c8024081b2a70015bc802e0fc1980078080006d026688811c08730db0000e0803c0808c1d0003c8803608021c700074c80a602c37001940829c9f0002c883fc080934300065080cc0800337b753d88034080017f08001e700fd510060082d3650002d08084,
  0x80f08f003b88802a08af71d000024801aaa2540001608005cf00981c806c2921340036740c10004ec81054005a0800c77125e80813a392044019e86e1f002a008008db215930832e05db34001205d690005004c7b0001e06c7f4007e0800295201c988112041bec001e08037df0437b880240801d39000cf08006072fb400b008094e7000b548022193aa000061f593c002c06f80c00400800a99035ff4800632d090001411955800a608004a90192e4802a243078002008019930008f880f4080018d00e400802a0803d3300a53c80205a42d400660805827009e6082d6081a7f100224c82f208024f5081810800802230000162a567c00360425880054af82400006083b5570000848042080000d9e9430802c3acfe8012412b3d0002c080005317a50880600800a3d5a70a88072080015b3c61dc801c080a90700174c8006,
  0xb06904001408018eb00e114801c080245f001b9c800e0811f6f000f10801e23384c000cb4fdb4005a035fc800963af094003a34b678002a0afefc001a01e28000580439b000203e23d000ae089ab350000d4873e4948d800060803fe9003a04801003ad0400084599a40016080134f120570815c080022d080025100712900140801da7001610801002e11000080805df100c5c0808e080003b1789a48036c35838000c0802ddf004ce08054030df80032083544f00014c80581ba2fc002a08050ed004170803c08007b50071888038086e281000118805a08003d1097bbc80120c3170004008001cf933750800c7e0ca80024080025f00c7b0801e09d83c00306c7ca400aa08005f3013300803c0a33857000008802e08016c300858c80060800e950bcca0802a0801af3000aec8044c2171c000a08001eb03903080140644d8001205b844008e,
  0x825c39000e1c80420800e3b15712880240805d13001ef080020803109005e7c801c13a664002008027350b0074817a08030670006e080184a1d30004015f030000e080cd3d0058b480341155fc00622816c80006bc9d7c002e01f98000241885080096080051502529c81fe08000a3080014b282d510494631bc800ca080431f000aec80420802ab9039d5080ae080546b0002c4803008003fb05b3bc805c0806e9300020c80360800b6f0c8c50801608029230ce07c8008080d96d003f14806a2c63a0002c0801e6d00e5a88046086c04f00008480320801f7508921880661692d400180809f230097c480cc0800ab51dfbe480ca080061101b030809e0801a890022ac801e080862f013d4880a20800c8300341c80760803e4100a8d880182329f800320804561000934850208320b70003f082042bfdb8003004f5780014220760009a080122300cc0c80480d45a400140be9dc0064080095500489c8060,
  0x8006a125bd88803c32bb500028080cd1500630080c008289270001808068023a700088080042dd9452080ec6118b800e81f9248072e0803bb70035d48034a7b92c004e0a2a0800540ac05000060806983000b04800e0832b1b0007b880046873c0000e746d2c0012021e80001808004d501fd5080300802e6f03ffb0801c168d98000e06c20c00b82dd134005a081a7fd000d08803c1d0a000042080055707a22c803c3cf93c00440c113c013209ca00f000008802e0802f57003eac807208003fb0347b88266087804700013480340805a9500ab0c853c04bfa40004060e94005608008e917e83880400fabd80020025b98001601ea2c010a08003290092788042080363b01eb6c802e0803497001f6880180800bb969d3f88026080044503aabc802e08002230318c0800c05f4d8000c1eec100006080042d1b40bc8032080016724a7608082,
  0x8021f1000f48803808069c10021288028080010f080011b0ab7c9004208033f100236480aa21b6f0009408008f5003fd8801408009590288e080220800397016e0c800608002ef080038f012a5100240801a05006ac8805001f7c8007224da4400160800a670888d880a201b324001e08002f900b0e8800607749c002a08039a700f2588012080201d0e8aac80540813ef1000114801a967b68005e08011a11797b48032081cdf3000518800c0458c000580823e91000b70804e08005ab043c7480c0034d3405340800595018a5c802c3287e400420984b31000010800a08003fb02580c8018080044572591c8098080642b0003d482b007638c01b008000072aea54c02609e5100018039e00002a08018d90d42548042089fa8000408000e5011460800808003df3a64f08006924cac00040c888c00120800293033798802c18c08000283c73b00074cea83800480804a39010bc8801601d19c0062,
  0x81b4d90003e8800c0526a00006080c005001094806a1a20800012080154100d29c8638080a723004814801e091cf000428b7dec001e08001370108b080340814f21002ef880120800b1507e6e4803c08012b5008fac801e022a1000140802f4d00395880ac08000350800209059d9100c02219d00008126d6000127f74d400401b8c04001e08001c10b9340807458734800040972f0005008009ad231cb080b808009050a0a4080320804ce7008abc800c08024af012aac805e2b7178001a080061f002c748030061ba40022080010f7807b08012da3c34006c08011830040d4802a08003fb007260814c089a4b30000f883fc46931002d6084605d00004c802e01fed800061e56f4004801efcc0012071b38007808116a50007f8802c76c9c000180800853006710804808cf0000ee080015b012d748006033528008a0857ce90001bc8044058264003a,
  0x419c401c20a4f88011c080307d02234081300959a0001e080040f028a04803608169ff000f4880121189ec00a40806ca1000af480a608007450cc600822408016390027b8816008002e70737588014080026515275080163b0d0c003e3980f800041dd06000200800ad900b360801e080727100058c8058080074f0642b4804a5d09a000160800d216140c480542303dc001a10f05800423bbc1c00d20252b0001e19c954004845fd3c00ac08000650683ac806c274efc002a080017f015a2080382fb750025808004a3189340807622e6fc00062ea68800380804ffd0005c88084080475100ca108178082481d00012080f2455c2c0022083c6a7000588804a0800a1f0610b4813004673402180800ce55f252c8016080007f08003130235c9001e08031910230648008054b24003c13415c003c6b4a94009a08001f3109158804808010b100cc488038,
  0x8014a10de5d0805c080003d03fd58802e0834e49000114802c08007f741317c800c133b1c001e0800061097fd080040b9bc80018088799b0000488096a3008c003c08974350000848060080100f00b0c4851ea55b8802140839a6f0004b0800e08001a500c554804c0800ceb008afc8030083328d0001d4816208ad8e70000a88030100002bc11088800808058150059088004024fc000380802add00f610807206bb5400340800cf7001254802408002f50059c4801e0800277012480800c08009770b21b8803e0826e8100013c804e149ad0004c0800557002da8800208013870f8e9480480802f1100a9fc81cc080172724915c808c0808fad000eb4804e088e28041401af5000f60800e9500373c805803d494004807e84c002a08000c708003050167d10006174b94000c08032b702e98c803c572394005003893c00041112f401e8022e8c00303d5a040018043edc0064080018501686c8024,
  0xde1ec00b414e94402d0080618b004c8c800804342c005408002ef04cd6c8028080317300354c809e08000c508000ef091941001e068234004e18602800760ec2a401e608f66a700003083240800cfb01e1388002cec5340030755254000602c978004610c4040030080aa8100015c800621fa80000e6643f4004e080009d080018504215901020800133027e2c802474ef240010080650b001914808c08008713540bc804008002ab080038b00912d001a01a9f0000c0801e2f02d628801604092c00080824a73000394802a0807ce5002408800a0801367072b34804208024410110d0806808000ad023980804e081090300043c80ba02951001d8080082371d540800e080332f000f2c8096c4fd98024c08016930d9f6080d808005db57cc108354080017b6407a8801240d90c0034080060701e654800e30682000060801d530bc00c80540837c6d00005c800a08000fb080040903d0390006080088301bb34801e,
  0x8013490468fc81e20a1fa6300000880300f8b88001608044c900588c802a093ce3500001880b00800b99982a38800c5ea78000d80800641625970802a0800e214612ac8064080008b0800107348e4d00f20807d75000f70801c0800c5b02bdb8802c080025f00c7c0804203488c0018080239500070c801cd5dd640008050bf400b2595260002a080064d43560c8066080024189874080020829f7100011c802808000610b219480960e3640005a0805d0b00311482e408045f50052648262080082703ba00802c19d348001e0a6e44002e080a2bb007e308096080014b00cce4805608000bf068d58803002aad801680809b6f0003688078b872b800700d720800aa08001a50170848034080034717f58c808c03158c005a078bb0002808026150163e0802a08029bf040adc805608002b30078a080480800ce5007d30802e08001eb45ecc4804201a0d000082867600064d655e801320bfe440054,
  0x1ee0340600085607100008480300803e05010cec802603fc28002a08041110003dc8048bc67dc003004139c007008147bf0003248042080006d0628e0802c082efcf000a1880180827e59000ea8800a08020b102a7bc803c082c9830000fc806e0251f0001e0201bc002e8c2068001a080340101084c800c0800b6f0032a480e41429cc008a03c0b000280800ceb02cca0800c33655800900806e1701171880261d0b1c00fa4c570802cc0801169000fd080ac08009350025f8823a4f293c00e4081f8590010d4801a359c98000408001c900b880803208014e7001c3c80ae2077c000be0630fc00381053f4000c081ad05000154805a1d8b980028080022326b8a880bc08ab99500004080a60b32440114080038b37779c80140800b9b001f0480dc08fdf1900003c802c0ba9ec00243aa96c002208000836aa8688186083f4c70002dc80ce01eaa00262,
  0x818fdf0002d4801e0805617009ea8801208031c7004bdc805208002f900b3d0814c080348101e77880220897de1000084800e080cbd7000148801c080001708002337cd3a1000cbc035800800801337006b0880b44ef0200052b9bc74002a080b0050002e8804aa6f2a4001608011a7110058804a070ad4000408001af45ecf480d419bf2c012c08005111f50f4803c0800281006b6c802a080098500394086700907e0000208001f300890c801c080019108001df009205002007ed94005a0a16500016146fc40068021cc4004c2cbefc00080c12a4000a081f2950003d8806e1b035c00782c7b2c003c0852e7f00005c802e08001b722edf88024080d26100015080e4080be8d000948806e080148d0019f4802a08013eb024628801e0804f91001b2c80280b82fc004401b67c00123b0060007812fbb0002a39a22c001008001d303d17c803e0b9c800040080024b080028d00fc010126,
  0x801271002f54802a080279d002578801c08017bf002640800808019930014508078087fbfd0001408022080635f000b1c803809ccd81000014803a020178005c080002f06f4a080040b50f8005604ff4c0070758b74004426113c00540818679000ee4800608067e5000910803c080061f109b688082080002908001eb06ad4d0026080013d04a3988240080240b002b288334080010f00fa2080f608008e1014eec803e04e6e8008802d408000e080107300c524800a0236e8008a100001108000fb1da3e5008a0803611000630805c215cc80012080566b018ff480060800bf50756c8801208009552113dc809401d6dc0072080001f080013d4365d90008080cdf7003d28804e1c1434006c080134f0048f480060803455018728801c0318f00020080089f002630804005589002300804c990012b0825c08002cf00c2b883e07233e8000a0a4dcc0006058bd8001212e34c004208a4ca1000030804a03422c0054,
  0x4f4ba40006043f80005408012c11b36d880380888ca900002880a0080a855003f48811c89621000ba0800985066e5480b2081e280038a1a77800d20bc33af000004804e0800313037318822c08001a308001af030c3101f408008db002d08800603129400ae1eb7400052080014b037a6480181000191038afc80720800a93089718834a083d4630004c4801213f6d000044ca4480012080006b07bf8480120800ad930d500803e2d652c0046850bd800c80800e17026e5880d60a45bc00f00801d8701577480f80ed31c0016092940004208ad64b00003c803208005b3005ac880660950f4300002c801c06dca4000208008f96162b0802e51065402300805cc9015b84801e13b3f800ca2d837c033603f0a800ce53362400700371f4001408235130006a4804608001af069258800e0808923002e9480600806d5d000a64800c08130eb0000d4809408001d300bb448020,
  0x3c266000ba0806d2700079480821cab380032080a6df00017c80180801459002bdc801ccf807c00306d0bb400300801a2f125c1c80060806e3b003630802408000290b1918806e078424000408000a708000e3023755003808091030054c4806c08010a301294c806608005d11d62d080d00800aed01dfd083f208068c5001084802e1e0ab0001a080733d0008fc801e0800af30bef00805203af14001e08015830052208008080007108000950d94910052030dbc00740801f4903f524809a08001df4046d080e4088338007274fb5c001420b544001208000b508000df0c6c090060080131903e318801808044a1012fc88030081c93d0000c8809a084600d00006c804e080e7470003d88348d65438003c08001b101ba5081dc07e3b80004080002f0562b0819212552c003c347d540086cadd6800600800f3100cb08801e11053c0006080024b04754080300817eb5001c60803c08c888002a080007108000830731550004,
  0x40be4022e080195103a638801e0800a7fc9336c80f0d62dec00501a741c0066066dd0008e081885f00048c80180836d6900024c80720802303000ea08002034e4c002408127150036c4801e3064e8000c08127c900170080300f3b60008a069db400a608006ad0285c0836e0806dcd00fcac831e0800b2d01727880c64d866400520816165001428802a086b79d00002480080814953000eec802205be90005608040670016e48072080ea710001c0805859b590008402e5d800cc345cf000486b3fa000300ce580000c455bc8004a0800e57003a4c802218bb50003808004431902a0804c27cd380014410aa000300800fd35fe000805a080137b0011748072675ff801f0053ad800320800bf50418b484060e3f2800de1bfb3401107cb41c00e80286d40012476688002a080142f27a1f480620886f690000708048,
  0x801cc902f6fc810208004e101a3c080d808001df080049d00877100400800be103c5d0803c0801a4d0cead8800e43827400520807e55000b588044080029572253080880801aad018e40806e01fa0c007001f644004e1040b800145bf4c0006a039f840036080c101000600800e12ff6400f60801297006c88819c08000f12b49408012080050902ae1c800e02f780003c07b7e8004208152ef0007c483de043fe8002a0a24f4000408005b30109748006082b0630009608054d46ce8002452503000125b22940042080079d06d638801e84a14c00183ade5c0036082bae9000090803e26c50c00820802e3301a25081640925203000028834c2fe0b000600f8250001208003c7059bbc8072080051ba17798802408000077c0800c00e08000a35171d4800ccabe3c003a0b70d80014080064d02579080240411e80018084bce50001d8803a080cbd1008c648048,
  0x80083f093b48805a080011bb0764c80a80995540040080108701a97c80420809d1500201081080800e71650dc081c808006a1004e3083b008384a1000490804c398fb8000e4e7cdc001c1e981c0020239a1c003a08008f50672f0803621a254002c0808ecf001b2c8042044d28020e0801475199344804404b5cc009608004c79e084880100250c80032080316100212c801e3f9448002808000ad1d872880960532d40014123d6c005a080c9b5002c00800a0800cc7009c84801e054ed00024469f38001e0805671009dbc80440814ac100064c80f00800a7b075ee48228083b0d500017c804844b7d4004e080a3fd004fd881487c027800de07506c005c08180e500014c804608001bb091098800208020c3026a14809607da98019610eec4017c080015b0b4604802208004c10ca020804408000a7093da880640f14d0000c5017f800360800167080023b01598501c4,
  0x80098f0b7bd8800c08009f7004840801008e02cf00006080720800599a0706480020809665009158801e0800bdd00192480e2080002b4a9fe8806808005b33d9628809a08008dd002244800209385000220811183002cac80600fb2d40026080055d1bd52080540be4c8006c0802d3b0290e08016a4826c00140e8c3c00100812931000aa480020801549008ae8803c849b30008a08002c500700c80280818f370000fc8042bbf278003c80b8f0004a0800f25019a848018030b140030081012d00042480709d25f40134081112b00049c861003dfbc00500801fe70bb25c800676bc280006081adf5000574805403e5dc015408000490e9634803c1704b4007a08000f102afd0803a9659940014080529702cef480be081b4f7000408802431d010005421e9580002080142125bc8c800a080035b01c11080260e983c003409269400180804f63000414800608002f50078008014,
  0xbf9700138081c1750003c0808c11da28002826d97800e0080015d07574880180805c330012f88010080004f080008309e359001a02d62c005a02a3a000161a98a4003e5b8208001c082f07d000480807e4b4f44002c08400090000bc804208036310134a8802e472dac02ba080a2c50023f8864605e05c002cc23804004c03914400200802f2901958c80661a4850003008000ad0183d0800c0353780034b7a9b0006c03a068002608008415b3984807c28737c00260801537096448803a080792b004ac4803208018df020170800a05a1a400080b91c400460800c83205c808020081075300014080641995d8004408110bd000290803402bae800ea08407cb000264809017c274001a08004810041e080240800d792eaba880183287d800d0067cf800a808100b10010688726080010101719c800808003f10b5c3c804801dccc005a,
  0x57af800360871ec001e0800b0306a560810a08014e30015a4800c080491f00079c803a08013ff00f780801832d4b0001a2fbf340058080019900d56c800245f12800340a5900004e0e9ebc00140801b370042a4807c0801d9f003c0c801a037370003c749ed8003408001610260d08044080096b08f4588004156ba0012815e870005e080269f0015e4805608099cd000c08828008002a110b828802a08004ff08006ad005b450042033f30019a04ab6c01440800db700256481b017c224004208018351d5010800a08007eb002364800c99a35c0044080cc61000154801ca0deec011c080110b1dc024803a0a507800020246d400122f9d10000408000b377dee880360205ec00560a885000100960f0004801ff2004940800b2300956880c6081aee7000274800aa4368800301373880072080a70f00170480b40800e3b0118ec819e,
  0x2ccf4002a1ad2580062237e540064080010708005e701abbd00125713f8003c080c8b700048080cc0cae4803180944985000018805608001df0126c4844a08103ed00056880160803c89006414806c6fd62c00240989a4b00000c80263b89a0000a08a61f900006c802008002515e30b4800607cd80000a08006a3cf3924801208000f1034ab880680815c230001a8800c1d662000b2080137b0bdc84801208000530433c880320803e0f0069dc801c080364d0055d480540800517004d3480aa97d0c0004208edfe3000034800a0800c5b4d63e8802c066830009c01f2b8000a08eee4001a08026810067f080c49b458801880b32afd00000886ea0801ba709e39c807859549c0024030e74004c30b58c00385517d400160800827011bc88032d3f8a40010405ec4001e241e7800380a462cb000008800a08044090005c480780d7634000e5572180070,
  0x2c28b0001208000c518139c8046081bae5000540801a0493dc002408043a900044c8004080028300f09c806801d954008e08021e501c6b080360fb51400ea080036d004a708014082a0d300032881440862df700026082b2194084017e08000df080010f059e81009c2e8b28003608067df0006e480060810e1d0031b0806623568c00260621380094080006b034410801e01f35c000e08005110fc538803408004a30083d08068071800004608144950008c4809c080729501068c800e0850783000220807cc7843800da085674900033481b6080e9170003888048093698014808017b90eb15883981ab6b800c008008db005ed88018080008b03a5f880586b263800120a48bc0044a944ec004208003fd03bfa8801c080150500165080140803373005b2880600804fdb006968801608026dd00864c802a080046300fd38804408084af00500080300804fa50018a0800a080131909eed4802c8fe1e4001c,
  0x8116b30000f080c8082db290000a0816cd02d080008081b14b0001788058041d4801220817d2f000c44830408269bf00014480ba743fb8021202512400363b9fa8008e038604006c0809f4300e19c80321439e0000c08009fd03d948805808ff0d100004880500809cfd0008d8800c050c60002208005d12369ac80740809e87003164801006eeec00aa0817761002300801c0800515018a6880c843533800280800f5b0dba6880561113bc005e0d7e80006807255000060809f8900028c80a60807d4d00b058801e020ba4000608000c7167d308032935a1c006408113390001a480fe1a8b9801ea3d2e7c01c808bb3c010e080ba0d0009d8825a08004094c3f64804204139000786038c0001e08003fd05fd74807c0ad18400440800035469b14800a0800ceb766dd080080ae5e00052d7d78c001808116ab0000fc8080082e64b000074804e,
  0x1a360003c081afc500020881380e4b1801d42e937003965ed0ec00280b1ad4005a0875fa100006080326c5f3c01da08221b7000308807e03456400e20800125032f5880181a4498000c620ac0000208b6ab900001c802e08dfcfd000060801e61e1a4000c08007c3001fa4800e0827f310000b08006508dcc003aae0cf0009c080055d009798801408001b70498b0802e53a3540012080052f3e80b0800604e3b400500800305012a54801c0804be900f5f4808a08002810065b8803c080156b0497a0833c084576f0002888348082aea700019880ce3ac394004601f2f0001802d840002c0878e2300003880661e8234006001b01c01600a11fbd00000c803808002a1013dcc801056e5cc000e08021fb018fd08036082204f000c64803a08003739300308050035a7000280801c8100762080c6033ef40020080010d08001c102254d004e0800b3f00b3988124,
  0x24fffc001208000c19702c0800c080230b0043388008031da80016b553cc004e0809b77000e10803008d53dd000030803208001012448dc801008001a3040404803008001371f5dd4801a8cc07800100802d3b008c88807805f1d8006c080298300df50801e0807240032128d500030367e50018a08011691530e481e028fc5c065408008f9008d6c8012081e793000810801e0804f7b0013bc80b03d3db400349fcb1c001408070ed00526c800c0b64ec001e04dcf0002a41a554003c081ef8900085480060af708002a080492b006c14800c080b3cb0005ec8004080006d080031d029fad009212c02000120805eaf00025c80b201d26800080801a2f001bc8800a0800a4919539c80500b5e74000a01b780000e080b14100163c8012025940000c77ce5801840800aed336c60806e0860cfd0001f480360dfad8000408012df140a90809008021410065d08008,
  0x3b814006628c8480030082282f0001988020080059f0061d88024080050b003a708072082e2850000ec80961963a000120802eeb02212c806c05fd5c003c02f8dc00540800a9f03a33488386e673c008c08a2fc002217f23800080d9238000408019b51eb0a08006080160f06afa4802608135cd000278803408010390d0020804e085a22700006c801a3a6d90004e300cec002e08241510007c8806e0991c2700001c80100802c0f00681c80324723e8004601b69c000e08018ad024370801008013c302a570807202fcdc0002afc91800d0080061f0132788042098574d00000c8032580cc000600804111001b80801c08ff5dd00004880d2080025901f68c8018082af4002a0828c69000060801a080074f0043e4850a0801f7b0166e88126080c011006434829a0d734801261661440022080033b472d58800c0802bfd0b4ff08008081c477000260805a0802eb7002b3c8004,
  0x800935415db8805408000e9048ed0801e0800af101a49c80ba040c8000605a4740014c080098f01c50884c6082c7b900006c80063bac9000ae0801c8b0bf424800e0348f8000c0807e6100af0080220806109000d2c801408005271ecfac80640801ec5005f7c801a35adb8003a0616ec007e2c9628008a072aa400601b8e8c003e1d922800120c599b3000004800606ac7800c4083f5830001e080140800a39535d68801c0800e09008040804208014e30b616c80623cada8009c080013d0800611011b4100ea0cf19c00940b32a4001408000350f562c8082080204700115880c85035480456080040703014c81fc08003975355b4810808a6841000024803e09f276d000008801001d358002a080d0bd00027c801208000492e11c0802c08040db008de88028a273c80042080016101cc8c8032080031d004c908028080006d186960c03008010a5069d8080380800c41002f90801c080576d01b018805a,
  0x9c98df000008804e166594057a0814d53000c1880320803dbb003af4800402256c0014080061f04fea4802e148fc8001208000bf01b1a48002cd0cf000a005f6d0000608003c700567c800e0c24f8001e082d65f00090480cc08935ab00001c81d2251a3000c608001c900b1b4804408001b108003e5020f45007c19bc3c004e080114500208880200ed0e80072082afd9000764801611f238003c0803d6f0396c0802a0b7b040084080665b007be4803208038d7005b00801e0802051088474804008000a703ab84803e4c05680036080560f0004b481c05c103c02ae080011b010d80801e0abe9c000c344234000a05e5d8006c0801c450015c0815e2407e401620802f4d0007c0804e3fb86c000c080c23f00019c81f6315a200006b1939c0050081205b00175c8082080425b0086108032244d0c000c08117df00014c8046280db80020042fc80028,
  0x2e438002aa27724006c95759c010031efcc0060100001f630ef4800e080035b4e9b80804c08066d100817880120c486c00020801da70115c0802808007db004d70816454ae98030a0800f7f155cdc840817756400080800b9300410c801e0819c1b00215880780801f67035f6880520801d4b001914804888a664003e065f48002408590cb0002308004080a7ab00b7a880180800049052f9880020a41dc003c086ead10000dc803008007cd0025cc8022578ef800fc0850f3b000300803695697c0002080023900aff08078053de000a809ba399000010807c0374e800f062449800440823e43001270803060619000600815cad0004d08006317a7c001809d87c006c08036e30209e4806a08000ad08003a102f17900181becb800f00807159001c088026040d6c001e031b50000c0846ec10003b880100af7b8002c080574d00fd40804204cc9c0042,
  0x3dc00000a08004c71eb6dc8002080c8390009388040080395b005ad880aac3f304003a080002f57dda080120e93040030c9f63c000e774100003a08091ed00030c8014080e1430039bc80400800a570f0d8c805a04b570008015b7d0010e023a94021c0802681002dec82be1868e0001c0803edb005598806e0438ec007008da135000024800624ca200008080c03100623080240f0d78004005c1d8006e3adb3400460521a00036081289b0004d480560803ba7000458801608269bd000dd480300800f291b00fc80420804207004f6880a44c901000c483884800740a15400064070a58000e0803c170008548058080624b00081c80440806c6700628482460803ee1007c4883f006e168019c081714100138080069e2a1c0048080010f015e64801212a2c0000e3be49c001243a08000460b8bb400780817fd10004ec803e,
  0x800151022dd0800c080043f423d98800c0838a89000120804a08003cb06f794808e298470002c6c7b58003013dcc8007608000670ccb64801e0805d0b000a50801807cda0004208003375627648008224aa4028e080095921bcb0821a080253101d664804a0896caf00005880780801edd00d898801c639540003008003cb34ab208018080097109a8f08044b84dc80006644f0c008e08000a708004b1031b010140080002b1cc28081ce04b584012a08009050368d0801e08fd5400081f51b40010080045d3916a48074080c54100463c80520801541011448806c067d4000504adda000347757880066b0a9e4003c05f25c00180800e4b09e04c803208001eb012a60807295ffbc0052100001da763288030080595d024bb880740e3750026814cdc0011c0482c800deceeb2c0066080285d01238080280800313107910804246d07c00420803cdf00b6e88194,
  0x80fd9700066c800801a914006c082931b00010c805a08000a708003730aadd100ba01c1fc00cc080b0c01144e287c021a08018e50089b88084080010f0233a0803208a151500003480ba029d88021c080556f032f50804008097b100033080361bdac400382823a4003c08ad6c009008003fd21979480340ebadc00a8235f7400a277b6e00096a68eac0012080d8fb003090802a08000a381108c802acabcd8014003ab68024408039a70031208008d20cd00004080025708003f10076f90012080030522a124803005a6cc0012138ba0001a53614c0394080017b0095c4800c74db34003802cb9c00369270d000167cdbec003208007c9006700803008016bd1ff760800a0959cf100002480d26f25f800741af8000034d62c4800ea0915cc00ec080027731d60c8076081979b000300804208024170007d482ba08000d3080038b027329001c,
  0x800bb93ce7fc8006024e40000e0830bc001008017230021cc801208003d1207de0801e04524c008408020e3025aac804e0805a8500138080321de4a40076080109d001ef080f81fc0400036118bec021a0804eb3026ca0817a0f9bf400660800259006720801e08026270eb26c80080c0a7c000c4656a40036080510b0348b080400814ecf000390805008002390170b0804208000670800191094b5d000a08002cf01e1f8800e08008a5005ac4802e23496000360845b81000054848c045384002408000c508005fb02594500b008007c351749c803662ded8002e08001e701d09480060800bf51c30e08014715c28003025d2b800e20a3740700000c80080802e79066e0c800606e0d800520a2954011c080058f0aab6c80e208000c508001c11ab0f902be08038d706d41c80480801a1700dfbc8042080211303f9a88026080f425000254801e2eb5c000960c0fbdd00000480460385c80096034b540018,
  0x80975100227c800608360e50002e0802e08004ff009e7c8026698fc8001e0800e2f00101c801e08000356e33c080660bd0e7700000480be0800a812e840885760807ef70031448006080003508000710a3e01004a08231bf00043480a82a452c003660b270003a042a8c0024080059f00357c828208064750002d0800808002a5007220802e08000ad01fa1c8014080035f0773fc80b2080eccf0003a8801a081b30d000374801e644cf800480800b29013c18803608ed5a7000034807e083f90000c024238001c081d6470003c08008080771d0022d080361abb74007807d3bc006601bbd801fc029b50020608044bd00f06480360ff3c8001e08eb3fd000034803008024d700731c806a080184d005478805c020b70004e0800cb9013e7c802a080263b0084808004080686b000cd8801208b376b000054801218d5300002080a6e700d4ec80e408058ff0003ac801808b207300004c81200800a810063a483821160700012,
  0x2552ac0042025c980050083621b000058805a01cc4c009a08000c724726080aa0801b9d011b9c800449a9f4015e0d067803ac01abb000200800617002cf0802e03b5ec003608e27800c2081b1670002cc83d80838b400de0a307800360800065080043f04e4f50048022dbc003a08000a703f1f88006064f44000681f8d000142e1af800460800c7300855c80260811cdb0004d0800a080010f08001cd0159e5006608094b50013b0801e08f2bf900003c800c5ee6b4007408020650044a48052a51ef0000e833ddc0090080265301c0f4800a3071a002a0080025f0659a080f0080016102454082700890f2f000120810809045002b80ca7a0000605213400080800ad9002f14804c0805b1f0055bc80120801aa71d9058806206ae64002a0413500010037710003804d360008a0812f050000f4802a0877581000068801e0806251012af480a8,
  0xd4314003408023e30062f4800208006ad0089e0803a08058ab00333c8012281fb800200538580012080e79100010480cc66569c000608015110044c0837e080110503f74c824a080010108001cd025531001808003a901da00800e0801c8b036dc4801808000f11b51a4817408043bd034dcc8180588344000431764c00303bb71c000c08000c5078bac80060805125017640805a080122308cae4802c0828aa10005cc8034080249b01461c801809bd0db00000c8066080454900cd5080320800665076e1c8064647f94003cb68c44004e02aff001042c60a8006003c538060c02c690006408037010148f88014080366b0004c0801cbab5080048175338001408140530001108082080136700d07480121d0e9800ae08000950b6d248018244d940048ba55a4003e15c5b0003a2cba6400200abae400580c3924008608010790010a0800608018d100efec8094,
  0x8016ed00873480760831e490001088008054b78002a073cc400240809a250001dc801802c39c00c0084da1300003482d4081dae900020480c208009fd006970800c080582d0003c8801048aff80084083d6a9000090803009f510000c08008cb12ef88803208013430022dc802408ec6a100004c8036be48600136080015102910c803c03fcfc0026035e300054080e035000308803c0f30b0010e12ece40102192f500154214d880032081962d001ea4811e08016450052988002084e1e50003ac800a08002cf993810800202261c002e107b5000fcaea4e80180843fd803e6640ccc00168ddd400074057b48000c08019930029c0802a032824002e080003b08000b50424510078080283100726081a40800c83004d5880180803161003168806e0800295080044900f93500060274c000a83229d0006a5bb9fc002c08c506300007c80f47ac85c0008,
  0x80d1e300327c803608002830068e883020801f4b0016ac853413063c002a080096b086f98804c0e38b0003c0bf7d8003208b24400100ed69c001e10000250d9ab8801202199c007a082c8c7000b60801e150b5c007c08b83c000602e260003204ace400100800493257934800202c4b800340a7eb000900800a9906a1708018080da0f0002a0804206d7ac000216109800220470dc0044080e05300088c80be0804b49012ff08006080072700258c8060080016f04c83c801208ec4290000608026088727700008c805e080103d013f688018080a82b005388805c080340f057a308052080223102a23481e008006a1037be4804e08004071d6190819e0819edf00170480d8080037708007d3005c950474080065b00b07c800297ed2800240800abd2e0b5080400834063000570800808000df080023b015e0100360400040010be51a4000c6aeedc00120803469001e78802c0802a01000b20801e,
  0x804aed00a53c82de0880285000040805e080003d0800199542125033e4c8fb8002408008830d2d408082b6e56c0012081cb3b00013880080b4cf8007c29e4d0009208005c9008e1c8022080d8290014b880240803d850439e0807a28f84c00280807db700284480200817299000194800439d86c002a039a800014b4d1d8000c084749d0000408024d11c98001008d58d7000018802607b72400109db72c02de0801d69007c908064080a41d0028388314080157f0fc44082c808001c9008c70806e080d9d30036f4803a0801a17012de080021ec53c001c0800fd30099848032080009d08001a3038a4100a0397b00002a0e564400260802a65000be08064171c18002c082f917000340801e0693c400420800f17001180802205532c009e080599f000b00801c080007f1b7038802c08014590185f0802215d14c005c080006709d51c800408004a300f9cc800e08042f100d4b0802808025010261008006,
  0x8000dfcb17e080540800de70a1ef8801208010bb00ca74803c08004c11abdc480b40800851030c5480500867ca300002c807808029ab002884804208deddb000020803634a77c0048080044300737c80360801f85009418803408a93000142f30c8040e406f9400ae4506d003120800305004ba4807e0816c2d0001d080220803e05011f34801a08164fb00077880180800185009b98802e0801a7d004c14805445cf240024080035902ba6480a828211400206b2094009a0800407003bb8800c080115f1cb240800c208d8800d47cf7800024130948000408105a1004cb0800ec1a31400220da8500024b75c880018080072700aa8880a808006490182b8800e0800fbb02935c800a08093dd00c3d8803c08002cf125be0806c44da08008c264fb001860800a8b1feb8480063ad90800160800f6702b944802a15bda80042080024b00b3f4802a0800fe9286e008084351dc8013e,
  0x27c9d0002408022db00a3e8807008004690076f8804820614803960813f190000fc80142540ec000a081124f000d5080d277e83c0020080465d0030ec800608006d900f280801e040c54000a08042290022b0800808009ef2ff0e080540926d8000c08205bd0011608042080016f013de48012080c25d001d68810608003df619a7c800c03adac006208000c1019a50801c08e86970000188138084ebdb00034880184d653800380800c91005bb8802a0804be5009764802408082850023ec814a305b780040189708038a080970f002574816e9b158800681225a80114041710000a258f9c011c0802987010de48036c14108000a0851ad30000fc801411143c003c05257c00580803c97020814802c080094f53dbfc800a14a01800140803c000360deb6c010e0806cb3001e988016080300103503480141a91a40004048d5c000e080576d0005c08070,
  0x1cd16400160800049267d9880260b7ac4b0000048016080215b00c5d080480228c00042094ca40036080acd9000bd080120231cc00360800565158640801808003b924b8b08036198f3c00302f6a0c003c08008bf1ca3048084222f9c00741277fc01d801db8c0230a47dc401240db384009e080028d057d78801c0eef5000660801ec500e13c807a078e30005a47807c001c080024b1b70ec80360813451000678800e08011fb018aac8046094f4ad000030801e2a486c00422e665000d2092f67300000c801a87660803600425a8000a094efc000e0802e390224a8805a08038d700172c808408579dd0000648130297d14006c2672040056080004304e1e8811e36999c001e080b477005970800608000df08002c5013e0d004429bce400400b0e74003808024fb000be480160ca800006608002e701545c82be02a6780014,
  0x80108506f270800c044418008408000c508001251b9c31008a8ee804004408015b5002044800c0bda59300000481f61d4c900114081c42d000e8881080807e73000fa884500804bcb001278825e080a9870005ac80080b09ec004837a204005e5a73e0000208017631e9254801c080002512c75c801a0801297030310802408004a93bea48800c05ca50000a0801f9700453c80385055ac00220801981000c488074090bf47000020802a08005771267048054cf19dc0030048374000c0800cb3001da48010084d7950000b480481503540014aa0234004806251c046808017b91ac834800a08001a511f520800c0800fd332d378801263026400020df36000581a5c50003ea3598c04b00bebb6700000480f602730800160801e13006954803008001b7029694802a7be71800c00818d8b000228800e13d7bc00105b50e4001408412c300030480120475000006,
  0x80ab71001f14838027390400660800fa74ffe88800c0800e59005240803631bbd40036080aa150010a8804c61e33000fe097904006c0804d6b0003d48018080819d00194c80c4ce91cc017c080238f005dd480360800823027b60800a0800e7d089ebc806209a13800160800053080009555077d0072034ea8004208001150cb1fc800802de2c002409f304000a2e9a58002c08009d9055330801008094670009308038316120007216bb3c0162921bc8008808000b508001250e5b19003c081fc7b00027080c06bb89000a808009556794a0806e0804c0d01e8cc838e081564f0001f8800208026350015a4804829515c016e080030501b3e883a808000650c91e8806c0809bb1000cb080060804dcf000494803602130800168d120c0012080782b0071588024080031d133b0080241ac418004229acfc004808001eb6a1fdc80020800f2513142080180802cdb00961080180a45400058,
  0xb73b8001560810439003a3c800a08052bb0063c080560800eb10010fc8052080015d0f4dd080360800ac126a24c8038080524b000ab480160805deb002928804ed4b5fc00120800907006d08805408002cf0800313008a01001e08032e904122c801208010870010e08012080024b074b5c809c03a83c00a45d473c002808000bf05991c80a2080121f00f8e88126cc297c03ce6c178000d80300d0006a0802c2302961c800e10d8a00006089e04000a08000170bff40802602a58c000a0806929000720806608009d9308f7c8002626710001008023830ee230826408671800621823fc0022102720006208001a3013d6c801e080009d04baa0801c1102f80024080cdf70008a0802408008ad31a808806c08000d308000e3029701002c3a3df800785fa308001008007c3826d5880d2080010767d31c801e080015d030c18800e5a8b1c000c4670fc007e080014b1e4538804601ac3402ac,
  0x801241005e1c80345e72d400020805d5b0004f08034080377502a88880140800b230020208004080143b0101b880380800e5d223e58802e924744001808020890462b480140800db701904c805e080259d0120d8816a0800185012ebc807208b3827000080802e347a9c002a0376b0070a08006bb0cdc0c800408002cf080033d01c015002a08002f50054608020082bf210001a0803408006490058f880080800223033a788010076b48000614f2ec00140800b8905fa3480943afa64004408182c50006a480280801951151a94806e0803bcb00e9988064026f7000263b818c000402490c00120805c77001338802c087011700002080220b68ec00680809535002d5c802808006550067a4827808004810099c4813208a0e801da14d29c0198080357100070481740c586c003a0802e2d0007988024590be0002a4340f4000c080006b7306bc800808040f700850c80480800649451724801e0801ab1008cd8806c,
  0x8020b90539e8806e30e89c048403da4c0006080134f0035e880800812e9f0004a8807208f004900001c80280d7124003e9fcef80022080e1b500618c800220a9e0001c08000e911d5588002080083f00687480760806415000d38802026d0680004080683b0003f0811c01a93804d80802605008bf8801e35e4ac001e035310000c08b3f80002080184300e71480b2080269b036e708032080115f0089bc8016080bd0d000a8080568ab32400283029f400560300b8000408051e3000570802008368ed00005080340801b6500103880080800d8533a88880460800e3b0125ac842e0800e1713b730805a08011471167dc8016204030005c085442d000038803a145a1c004208040610006608006080003d08001070a3b85001808001c119ebac800e0803d03009bf880125a8ffc000a0803d7500555080a80809f7d00c24080ae06b2bc00620804c57026de080de085e85900005c83340800eb7003ec480b0,
  0x88490500003c804e46d0a0013a52c5d401140c706c000613415801c6080013d01608c81040801f7b0024bc81ba080032b03bf10800e08005fb54737c8022083fc2f00033080320802b13004c6c8022080048100c70880420800059080008908d7150020080d03d0007e480640803e230088a4824208189ef000958807e041ecc005808000bf0219cc802a08001fd080042700a9f9008a1f5f6c01a608002f90077a881720a0f6a500000c80680800a131ab99c8010080e1970000fc802c08226bd000b6c8024081fba100007c8046080055717ca18801e023694006203b09800120802eb706082480340801b41002ab48056296600003408045f70017e880260818c1700019c803c08007c3105dfc804602932800780800f7f0020e881be08e22c02800cd74c001a08aafcb000028809a8e8c3c0032173210001c155c28000208098f9009be48082080010f039c30801817b3e0002a01e56400b601b5e0004c,
  0x801a1718b4c4805a100001708000e526eb99000a81afec008a074070001808389d50002a0800c12d788001e080220901d97c803801f00400b20803f650003a8801e081b4ff000204801a01fb38000608017e907dec480181172440072366568000c0806dc30063b080c608001fd08003df01d405001001d0ac006e08071e1010b8880221e033c005408001d3008ff480142ec8c40024080919d001d54804618d02000c808010690493f0802a0800a7f0045c481f80c96ab7000004859e0801b2507353080145c4e6800fa080d65d0061a480120d6830002a025b6c001ece5380000c01a9e800441e9e60000c08000c195d86880300818103000fe8803a080018503404480300801b6b000c0c800208000650464b08048080001f08000fb16dc01001c080dff10009d8806e13702c00464309e0001205550c000208005ad086e48805a37920400400c56c4003208b125300002081d2,
  0x9d940800ac080003d08000679c0211004402ef48001c080431f0004b0800c08014d509916880784863a80186081399f0004d4801208001cf0c6408805ac6a9440030080db3b00447c801a0801faf014630801808000b52f7a008048184f70000a1f4d0c00480b13cc00020a2068005a60e14c000ad0680000a43d9ec8039008028bd00de08819c0329a000140803b5f002c48805a0800c312befec806408d7fdb00008480744e0e3c011a38a4a0003c2f9068000a08010f353ee5480300800b650019bc800c08001b1567a5c80aa08004b1007558813e09c998700001c807203357800101a1888002c080033b010ff081184599c0002003e5000004080ea5f0001f8800c0800061080021d046e61003c7de5d800a205799c003023876400da080016734261084b408010390012a881500801ca517ad98804808001cd00a668805408002ef9a7730804e0a26cf700000c8044,
  0x95ae2f00002480260802fe7068f38802808037ab00c828802c0207a0007208038650267d4808e08000bf026520800808255f1000d90804894a9800082080010704d81480180806db1001c4480180806179022e3c805a0808ac7002598802408afacf0000608008080026b01bc70807008006650034508012080010d080033b016825003e08001eb04f310853a0808447000394828808992c006c0807dbf0012748018080038f00590c800a0328b0001e33f954008a8e2f60003207312c002207aa18001808006b9635928800e04006400100804d59000444801e0800c5b518250803cade308003c080013301eba08054ca53a80012037e24000208006833f78b08016080988100045c80120800011080010f1655410060080f0d3001380802408003ad34b7f8801408025010046908040740fd0005c355778003a2e27d40060752d840012080011b00f48080ce08014e3006ecc802808001c908003a100afd501440804d05000f6c8122,
  0x8012530010a88010105e2800e6080302906d1b4803002aff400160802b99006810805419e2e80008a43c6800d8080071f00242880460808af1002394808c08366c700009482a008095b700017c81da6b9150024c08001eb0207e8820e029c7c0002080227f11cb78808a080032900caf48024080079f0064fc80220800373069d68807295c90400060833065000378802a0804e9100459c800e0802395011a98807808012b9003b4880580b368800300807271000438800808067130072f88034080000d08005ab2d1e01008a02e58400683de1e40028086de170000248048d5774c000e0800199008f608006080015b8336bc80d608345a10005e880360800b1137b6548254092b7230000448084491bdc01c008004935b6a4c81104dbe4400be14f910002c04673800120803f7d0041cc8168080009508001af04fb35000a08001d30093f08084086d48007208007cf01104c803e5949f8025208000e301f3e48058,
  0x7197a00094082fc9f0001988030080ecad0019c8802a0801cc9000a74802a081c373000090800e5c5a5400160800a7f06e7a880e60803037001bbc8118095844002c0800fa10051ec854408009850856a48098084a1e30000bc801c080713301a1fc803808031f70006bc809a17628000020801b7f09fb74801c080048b01088480060801ac9009738803c1077c0005608006550ef0a4805e08017ff0097c8803c080615b0020a0808c01ae88010803f5780034080287500327080067bcb7c004408014331e179c809a08000830800223052909001e3e6e8c006013f3ec000201d2b800660bd4e400e8080008b11c76c801a0802b4b007be88052080721900b0ac8014d92c44001e080033700887084ea0802f6f0140dc800c1ffefc003c081e31d000504803012f2dc00668f082000620801d4b00094c807608000b308007090212d1005a08001cd03252c8020086336d000104807849b9ac0046021c00002c,
  0x14cdcc019a0bf410002abd9af40096080055d06e3908082027684001a0801fff029e28819008005a7193278801e067584000c52af3400b608011ef0016b880060800b6f00bbe480125ff4c80034022ec000442c3888000ac697bc00420800e09002460800e2fd8ec00040ece5c011a080048b29e788807208002ab385aac8092080062f002cc080b2080128f1e36b4802608027af02035080d0096541f000030805c0800949006bf8803417c8b000d408030590023d8801007af5800020801273006ea480ac0806a8d012f3c82061bcf20062808149050027f0803802f3e0004e04244c003c07987c002a2788b8000a15d47c0006030408001801ac88007e0800be1010b6c802c021e5c0010080148d001644808c08001b701354c803408000652e20e4809c239b2c00380bc704004264a4880030083c90d0001588024,
  0x28df8007008000531e4d588072080021d359d6c800808014a120b4fc80122d00a000180300b000040858c0d000048805601d174005a0823e2b000128804c0f5370007a085b44003a081e72d00016880504c8538005a080051503befc801c082b969000804800e099599500002080dc106f3802300803c8902907880062c201c003c0226c4003c0523e40010080224f00069c807411ee1400b208001f320e32080181c4a90009e05170c00726c6e50022c718608013e082697d00009c8014d795cc001008015cd0db99c80443b6a3400340804ed101b8948164a0a38401841c158c00d208004bd025a70814c0228f800480802627000688802a082cfc300077c800602d1b8001608005ad1ca4cc800208001d306fcb8801e0801d710380248004080095f00d194808408005f320b8cc804808001f3062a9c806c07d85c0278080089b0660148208,
  0x36fe4004208001a30832c8800208d78400a808000e508002770ecca5005a1a848000460800d210217a4801a08001a52e1240800a0801475003c0c806008042b5011ae48020080aa17004a5c801e080059901043080600c197000466648cc00cc080382100195c828a080022308dc88833417187002d8228ee0004808013d901d4d0807e0802fa500824c8004080058f0198e4806008005990092ac802008080410001cc800a0812ea7000348800208024b505078c8012598c10003c0801feb04b7a8801615387c007a17b688007608005ab00b2148032029468003a081b25300056480500800abd38df4c8082081458d000e108012089a540018082351f000d8c804e0cbca0003c4d53c8004808045c7001a288048082eebb00031880ae08f0c400aa08009f50062c88046ab378c01aa08003130400c8843805a6a8004a2fac7c000607a998003c0384b0005805a8400254,
  0x800a9703273880040801bbf14f88080420807fed000abc8006462810003001c47000020296fc001c08140330001ec801208277e10004b0801e0802ce90087b480720800761072570800608008531ce60c80445abd94000a080935500229880147442c0002e080026b013a64803802347400be080f97100052880680ca108007233df64000a1cbf30000607bf54000608006ad009498805a0820659000294804808004b106cc54801a0800fa1016d20809a8122a4003808016690014cc80c023434401fc08041b700e034857e1a76c800040800347397680802c0800a1f095ff88010080148004807ec48000c083e78f000120800c63c708002c08011c500197080a2081f2f500051480fa2f36b8001e4432d4000e08001e7a90a20802402faf8001c080026b5620e080060836b8300009c805408ad20300002480243fa3440006080051701ff68805c0800d0f002960800a,
  0x2b1f401e608016930540308020822cb00046086dd9f0000b480020801a03072620807035e68000080f3e9000280828c43000120801a080485b0006d4802407640c00040808cb100024c80de080014b18d9e0800808001f300ac70802e080015d15696c8038080055d2e3b8c806c5540d400ac080f5b700030c803cd06e0c002a080028308ec68800c0800a7b3854d080900801d6900fb7080665fc9f402b40808eb100027480a205f6f8051a43344c00120805171005400802aad8dc40048637b9c00081137bc0016a27020000808079ab000d70801208170bf001454801008000b34d751c80080809a91010334804e0801ecb0029e0801c038358005a4d71ec000e07f948001c080c3b5000960800c0813bb3000228808068d878007260233c00646906b4017001f51c02a008005030145ac81c60802987021f308296c553dc00cc30ba340072,
  0xd3280000a0807735015714806e08001a360b230807608002b329a57c80d2c11100002a08002a5229f2c804215eec8001808003a900fcd880065c67fc00506e638c000c08044f90003ac80720800c6d00deb0821a132abc01ac057f1c0048278bf40012154550000a0696cc000e09833ad00002080ba0d6a7400340e3e4400cec76a3800faa9611c04760fac58000a0800409074cac801e185cb80018201d9800140829759000ce08006058354005808006b9066e34801a058310004c0800301344bf880c2370a6c002e0800b6f0057a880365e035c0024091010d00003c80084bd33c00ae0b0bd8003a25db2c00f201c30000060817f090019c4802e0801645000c78801e080a8d70005c480500736c4002e080020b080036d00d02100e40821127000138804acbeeec01ba0857a5b00003080b008033c1005a50839a,
  0x17d4340046064980009815c7f0007c07e4f800380834da10006b8810e04723400040805b25004a6480440809aff00023c81f605667001d60809f37006afc83d808028bb006724803602c078001eb3c2c400e20804a6b044838801e28068c003e271cd0001c2aa12800cc033f00000c0f7818004e08001a3017e2c801e08727000c6080145914f67c80440800e750b6d1c80160805da90004b0803e260d94002401ad1c0174081580500215c80340745ec00263213b0006c080591700353882f8a1d2e800180840a4b0004c8802008015430019e8804608a82590000cc80ae1d8a10002408009590028f88042080095500254480620822a7100044080103df0200050080098f048a00811e05c88c00e6080094300228880360800fb50495c4806a0800fef0019c8805c18e800005a080029308002e300b3e500420815f7f0003b881d236f8340152,
  0x20cc0001e080030101b07c802e08005bf016e7880381ff2f8007c08000130d98c081e6080037705543480060800b570083b880080809c650001a880d2081c4ab0000ac802208000e5080010709aad1004837c1a0002c183f2800820800397080044f0116dd000208047390014008004080076d074d4880ec08240bf00046080180800851005b10807e080895100ccc4805a0800f0d05dd40800c0fe8e800580801c2d0045d8800810e33800d6a6d54400ba0802479001128807a045fec0186080032b00750880a808003f1012f68817e0508d401ac2331a401240800a3100fdd481ca0805fc500348880400387a8002608011a7004d44805808010e70c279c80360800b2300fae0801e49b03c007e032688001e6049440036080014b05fd0080020800949a65274807c0681e4006e8b5458000c5513b000342404380030080072702848880142526a000460800b3f7cc73480260801ebb119458801e,
  0x82ee950005988018a9f4a8002414e3900060032a5000540800f5b59aea880304d3ba8005a080020bd0e6c4801208125f5000230808a94936c002e026dc00038336fd000040803eb90586f880920208dc007c0801607008844805a2328d804cec1074c0162038cb8001a54e4a4001008017f30118148026080045d005518802a0888d3f00008c8070080027701e35480d405cdbc001e02456000305e30000070d2d26000f00800abd008c40818008000e30800119136a41001405b2080018080bf5f0061d88030081db070002a8806457e04000260804c7303077c807e08592800120801d890030748006307508005e08018fd00b60480260d1ec000481e95f001f604a3ac01b6077e0800480801c8b0f70c8836008001c108003b300b0890002080160f06a694800cb48d8c00300801bd10026fc8018033ed4003c08000ef450ecc8012,
  0x80586f0003c0800229e484004e0800551093ee0819c01ba3801d408102710003c080301a9d60001ab37f440004080009d0514ec8036080007f08001c102bf69001a38f0ec000a080047f00597080c208da1c003408004270800805003565006e593ae8007c147810005c07c628003a03bc1c004808000714e09e4806e080006b08000953e67c900120804783000cec801e080618b002638800a0c582c000e08084110006c880521d382c00082570bc000c080759d00054480764cd6d0003e09a64c07de0294d800de080026508003f501971d000208099af000188804804d218000408308a70000c0805a080dac90002c4809208007b50387b880283f940800120694bc00420426f00024054228001e146e44008a100002b686058805a0809f95001b54806e0252580006175b1400180bfc44001e0802159003530804e085f84002a08027e300fd60800c,
  0x80385701f578807e0800b930673a4805a047ce80048080217d0011b8807e088e7630000fc805604e2b000400803a27000d5080667a385c006c3741e4002a0e3418004e08000a7049e0c80240a13d5500000c803c0507fc006c08000e9060954803e01af0804140800e7d00a580804008000477d9400805ac746f4005608001510635e08064426b580002192184000c13d57c00a80807897001fcc825814dd54005208000b5076c98800608008f902910c80240e49b400540ac6e7300000c801e97afa0000c0877d13000078800c0805d4f000330803e080050947419c801c4fc92c0066441e10004e08003a9009744800c080015b23b794807e0800bc3017e8080200fe4400016080169302cfdc805611ff08004008f89800ce28b1e4001808011a52b0cc480be13f620023608022910006a4834c08014e727b124802c3192a400d20800c9d009c208070,
  0x8007571c6a5080f008011150050b0804808016cf0889a080180a07b0000a05af24001e08052150016e080544d7a9800b408925b7000090801402ec88000a86adec004a067d0000ee043e54034a0800fad0017b0835808000a7097da0803e252b8c004008010a30016d4804208027370a7b20800c52c84800140800377007d60804208530950000ac8010071e2c001a08024f503b0d880040818253001d40807e080002f42417c806c08005cf07bbdc808cd8f26c0040467ab400382009fc00240805e730058e480064e04300030080735b005b308040080076d9196b080480807ef7002520809c04b438005008002bd08270880ea5bc0dc022e059be804b001ba8800820eb77c00140806c770011a48012023348002202c52c000e07fb3801740800a57111b60803a084b65b0000cc800203d0180072438cec002e08047dd009fd88018,
  0x96f2800700802069003648808c08000e303284080100801f9d0031e0803c0800da30adb088104033a6000100a4b8000380473b000180800923062aa0807e0722540012205ac002500eaba00216023634004a1841200022087e640026039670001e2a93c4000c085a7b50000bc801c1b678c0020083029900013c8048080e02700068c81c0080732b00330c80081e1b94003a5ecd70012203209c005e07bdb00024720a9800e00801f010096b8804c030090016a082093f00026c80220d10b8001403e0f0003a080143308e20c8152080a1ed000cf883b8143658004208000d3014cac807a08018d1005d7080e40226b800a6100001fbf577cc0060800d01006630803c0802f7d0440e880aa02146c003a7b41d0002a01e3fc0020028ffc00427595f800480800b65009f3880fa080002531158c8062,
  0x8000a308006bb0204b501081c644c02ea55a79801b408397ff0002d080b408002f50da3b8801e0809185005dfc800e26749000900803749000b508018a988c0009632b364000c13129c008201ad78004e08009250ab4bc801a081cfbd000bd88048080a3a9001108805a080f9a3003c14800ca7575c0046082fc9b00084083ae01c9a4000808042dd00075480280807c31000bdc802a1eb670021c0800fb33ab7c880126d1ff400506be864004c08005e7017d24800e0380800060080219702644080ae081103b0005ec806c08058730011448016080151703db60808a0233340080080a7d70025dc807e080013900f83080060800107063c7c802217af00003202f8fc005a03baf800540840e910002c0801008008830021608086088e44b00001c80540815ffb00151c8198081538f001bbc825604bc90027c0e0aa800140801a2d0176908064185a48003008022030010388008,
  0x47e08002a08017e91e1a7c801e08023c5006c4880300802c9300292881042bb0400048080079f004ab0807865054000cc08036e30005d8801001b558002008012fd012dd8801003e718000c082b7650000f080080804879012a00809a080059503bd0c800c086cfe90001448018211554003c0802b8d000e04800208003a1284c188070080094f00325887da08004690052a481b8081ffcf0004cc800608013870052d88034021b10000c89c478001a1bf17c00520802eeb002760800e080029500760480045c924400020800595002a0880580823be7001098802a08f28c005014a26c000c080047f4032bc804e08737a10000a0801205410c000c08000b5018a4c8046080092b183648802009b038001c08005a702ac60800c0804d8d000fa8801216d49c00140813ed30010048028078f3c00620807c69004b68803c080374f00103080de019d5c01ea080962f0010e0800c40c7280156,
  0x753f4000c0800821ae99bc806608000c104f1e0800c05a448006408009f701bb408030082ddaf000060806c815538004a080032b00babc803008f806f00003481eabd7ec000c008003f50275408422080061716117c800c14ec3c00100800067080006d8ecf75004ec5da080048080008308001af15ef29008a08007db00338480ae03a788005008037f30031e880480823e550005f8801c31be4000843a39380032080033757c47c81da0961fb30000208004080113901b4c8802a09912c0044cbbf34000c08103bb001ce48012080043f006700804e08012af000dac804608020650ef538806208015cd13bd3c80de0800b2d0068d8855e2ef894007c080016f05cfac80240803d190003cc80265cb370000a0810ec1000114800c080bd9b0064a4800e4d511800d2061994003409dbfc001201d1a800420808aa3010bcc80300800c61002ff4805a0801e3d000900800c03cee800120807ead002a3c8006,
  0x800cb3840e9080043b8a28000808006f10022e8800602711c002e0800b5d0435908018295ec000cc0834ed70002e880322582ec002413061c01680803c2900061c80ea0b3938012c03b780004c081ad770012d8802ab366f4003c080f9e90015548018080003d080004f132a8d00420808dad000258804408009c70100a080c0c23120028808393350006108088080006d20a0c0807e080033703609c8044081fce700050c8048083c73100008c80220807f3900bbc88036080009520b71c805a1f4958016e0ccd14004e08001a3cccab080080807879003d408064080035900c378804a0697dc00220800a81002e20810e08507d300033c80b00812e87002fec80100800aaba56cfc80540802135003924806812b66c00340800ed104223481ee41be3803a240114c000a042750006080a390000222f444002e080035f36aad0805008094e10041b0802208001c1ab1c8c8030080094d0b45648044,
  0x88ff0f00006c80180801021081534800808012cd003df48034081d839000b94802a067608001e080a3af00669c806c08010850eaa14800219ccd0002e0800493262e9c800817768c00522558a000c208054eb001cb4803a084d6fb0001c8805ada31fc00243f417c003e0804b0b000550811a815bac04440804cf30005e4808808000ef01dfc480320808639002f80800408009d9024f48807e0aa51400142dde440018784f7c006a0823a710002d0803208d2ba7000014801c0809b6f0007a4802473983c004a06672800280827b3f0000a8803cc94b30001a08032630004ac8010080017b013434800208002f90304b8825008002410a64b880e610720c01121438c800200802b3f0098088046080006508001150e21950020082782700064c800626cef000100800139080019900bb510024080006108002a1065dd9002a0801949007854812c0e1f0c050c080165503c6ec800408000a7b77cd480b00ae44c0006,
  0x80e72f002050801008778430000908050a8379000221b2bd4001208005bf86215880260800ffb1e0ddc80e8050154005403f2f4006c06120c0006048720004a080025f02152480425fa3580060081690f000188806401b480003c0800aab008d488014080013d3b46a0804008030b90078608066083da410005648008251ce401b00800c0b8feb5c82da0557d000aa08008050b426c801c15b064021846f7b40292581730001404af48002e036b4c0006080001d1b0000802c2929d8000408003df00756080b6087a4ad0000a48022190cb00006111c54007808050a101305c801204ed50003801af60000a080136903dc148038080252705fa4c810008023510128f4804402170c003c082580700109c80720c4f5800960802ecd037aa485c408002b3080038b0092250174080042d02489c801801f1b4002e08041f90089d0801808002a5612de080ae,
  0x8027ef0029448004080076d02ef74803c0ce40c0222080130d03bd0083a406a92800580804c7f0003a880020800c5b00260c8004411f6c004a080002f0dc0588028080eb3f000df88020080229d0020f8806c2fe300003c0821a31000a888034080001d1ecc60801408019330222b8805e089521f0000fc801435f33c004c080016f11eb6c8012081011100058880a46a73f00138bc7f2001fc08001850a60f880c83bb4180042080230b032bdc80be083a37300049880aa080a70f00078482d66f7208002808007e1563748801a0fd12400040f44f4003629b560008415f5b8001e188a6c0126868110001a0802fc300312480160823e990000908044615c8800460801709001374800208008dd0027b880d0080a5c5001158802a4684d40042057a20036808a40c3000050800416867800680ce31800f61b77d400d21e27e800587df2c802e4,
  0x80004f080037307970d003c081eaf70007e4808e0808483001fc880060966db700000c80240206dc0018080fe05002c64858216ae20007e124a6400140609d4006c0806a3700190c8006080078d0083388070080170f024018807a082fba500064c8024080565f00214c817e4d9f40008c080113909ab28807c08139510005d0813208002e3bb1bec800202d0e8002408003f5012e00807c1c0a88006c7268700036198cfc003809040810000148054b2754c001e0802fe70005b080dc3a26d8006c08001b7021420803e0800ae5068b948376029568000e0602e4005808006bb3115ec80260800aab012f20809ab82ffc005408000a302bbfc801a0811933000d90801e1be6cc000a0800de70ef70080683f9cd00018ccf800008a0484f4004898bccc00061bec90004608009ad12bf34809809338c00ea081a7590001c0829ebdfe1c0012b8a52000ce,
  0x80e4a9003e6880600fa7d8000a08001cd00c87c806008015cd03267c817a973e9007027dd06c00120800af311dd98802c08295210000b0803c714598003008579890001d88016095628900000c804a084050d000038802208005e7db1eb48060081d3410001148014089c6c002e0800a2136da708026080023901289c80120208a000040802d4300bad8801ece6e5c0018b417f40002080047f15c8188030089262d0000b880240800445004040803627edbc00820804d9b000810803808006410189e081da08002cf045fa4805e080082900f570806608000a3017c1c8038317414009643a0f80228023b4801d408016f90193708040093b3970000308008130b8001d40806d0d000f2880e40808df7003770801808053ab001c6080580a1e5000a20874edf00006c8042085909b0000a880060822cc900110480127ea1280014944090001c08005d10c39d88018082eca90000d88012c133a40044,
  0xda0fa8022208008ef3775e480c6082009f000c2880280800133632e68800234ea04008208012c1019c80801e1e576c000c0581ac0084083e8bb00006c80740800cb90042f4816c08892270000cc80360800101031db8802c080085300c0e0801c3042d800321253a4000a08016b500249080120800e710c3954803e080812f0016d080ac0830f7d00028880741353b001300803be102e53080060800bcf001314800e0b3ff80010080f30b0049c8807a04211c0030083760300022c80340fb07c050aaba428002a45e2a4003e12a9280006080026b09f754800c080d8bf00461c80c6080044f0800551006ab9002808005db0d9ff8803e0804f8100118c805a081e63d0002c88048100001f71b078801c5fb9b0009e22ce14009608005ad021908808a080044903787c80720e82d00006a498ac00a00805ffb002f7c802a1455f000ae0dabd4009203abb0001c1804380050,
  0x1810ec015e16183000de3a116403660806d0f0002f8800408005b301ad0080440800a67006a88802e7a8224000c0800a6102664c807875c114001208005770c0330804a05b6b4004e035d400016d1a74400262fb9580052222f6c0014080147100137c804c0a666b300000c80480801e6d019f14809608001010a95d8800204201402ee0802fd1001028800a0ee26c00080802353067354808208018d9002760809e08001af080069d00d0b5000a0d62f0005408000c108b2a88050081c4450001e8806c08011ab1aa3b080941b583800480800115080064d017e09000208287c00be080970f000fa88012c9453c021008072950003e4802a080013708002f9035ca1017a0802b4b017b4480480801a35033fcc801e08002a129a720802a27858c006e095a700046c1946400380b8f94004208132f100119080240962f1700002880a2080191b12935c806005905401620802a9700062082dc,
  0xccc0c01920800025080032b0647d1000c0803cbf0021d8808008000f1447de8803049f6b800426dc444004608004eb408b5880081f25c80012028294001c08003590bc9c4807402b92400640e0a0c0038080011b0682cc806c0215ec0042044ea000ba56f4dc036408743b900006c8032092e84500004080243b64680054b8d5100040a213b0005a10d3c4005c04725400e2080001308002590ed1210054bb7ec8003008000b30a5648805008006411f05c8810e08034ff0250ac84600a632b700000c8012063498001808000fb08003350100c9000808039a70009688006081a30f00011c8060080d4dd000d94806c080025f006e24802a080092b039a40800aadd0fc0012081d7ad0001f880d242ea6c01681c502401a0126c34002e08129af001398800e3883dc007e0800557019ba080781f93300006524eb4005840578c004a0800083080009d1c9fa1006a,
  0x800449006120800e370f7c0036168e1800460800fb536ef7c800cc4b57c001e64df58007427ca90001c01a1d803982df30800c408006ad7030e0809e080299b0031dc800a12069000120805441002364802a08002411add68803c9445e0003027060000480800dd5005a90801a080042d4e139c803608000971086b0800a086446b00006c8014081678900013c803c080fdf30003c4809c08065ad0077cc82be043dc800a21cf2ec002a1c325000040801ff300ee08800c09c09000200801d6301b37080060800b892bd3b480160808f150030488066080d099000eac804e18b910002a0800a490675e4801ed1d9c0006608001fd00d884801e08046a90003a8801e03e28c0092086d8b90000c880700800d790031c880780812fd7000c78810a08000b3080023b1186ad02a4081989500084c81f810545c000e0fb8a0008e080057700af2c80240816c490001a4800e0c692000d6,
  0x8123eb0001f080180b49a0003c01a1b8001642ed0c00f0ad28fc00320809287005a2880e408002e7cc76f0840201e8540132080399b00282880ea65df2c00a0092e35300000c8042030cf0009008002e30244b080260801c4b1c56bc812c1d6ecc002a073858006c0803a2b0713c0800a9ef5ec0012080184d0d360880180811c770002e880120268d4003c08064670174b48014081c6400a030b76c0078080164f1f6074813408010f1001d9c80580819eeb000114807a3b580803ca08007c30320dc82d8080123710e34c80100800a570061a48036080121f01a80880780800427003e288020080091d006158807c0800a3d411ba0802c69e5e8003408004a300f1e080140801537008cc8800a08018f500873c80c20802c39094e208040839ee0007a0ca3dc017e086659f0001b080022fdf4c0024450fec007c080187f01d154802c37588c03121421300028,
  0x8003730217c88020082229100009880060f1a0c001801d56400d032238c0032478df8000cbdaa9000344c2ca8000808052c900866880820d57a40062022ab000a80800d0f004fc08004080005908000c529ef99000c0d2f60003c046158003615545400d20800e8f0612a8800e08000c7d09304802a2e84880004086ca0001808012370fedf0803ebb258c0024080001f11e75c803013b99400a6080007f04e000824856a4d0066408035bf0332b8800690aefc004e0dc200001a08041bf00037c80100800d017bf084800c453aec009c95f334006e0805c4d02548080040801f390013088012080aeb90053348032027bf000826df8e400900802f45002d54801a05b298000c2696800010080033d00f120801e5f5bfc003e08001850ae6c8801e0804dcf0331948004149bbc002c080395b043fb4805e08002bd0075f08020,
  0xce1a8016a0805deb01809480305a83cc00461d7c48002c0641800100082860f000780808443a53801700800107014bb880ea01a40400d6061c9800180914e8001a02cb6c0028a8e85c0024080052f039fb4801402c44c0006a2c99800ae080b8d5000d7c80d8080156702ff6c80400985b0900000c820c41c41c0106042d380012080017503153c8488b5fdb4005e08008a5864738809e080051b0033f4801c080025908d084800c0800493006a2c803e0807a7d000d408028406a10002a04a274002608030e50044f0805a08024c50018bc80d003447c000e0327e000cc5ca08800220801d75014b44801a08003b3019750805e0800241248c1c8014080017f05c62480a208001c9032198809607aedc002e080004f080009504e2a10012145b9c005412fdd4006c0800043080006506d77d006c0aa964003818589c029203fc300594,
  0x21d98006008027c503faf8801a01ab0c001e0803571000d288036077ddc00340800ae70026ac805c049a3c03b80800139166ac480080801d7d01b6ec800c064b44003ab92650008a2ac5c4004e0834447000060810a0800f47016a2c8046019740001a0802ac501582480ee080b3930010b08014920678020a0800af1014f3c80580a3378b00000c800646ed38010e081430b0000fc801e08000ad0e90a0808c14157800b408006fb351ca080540801d3f01836880346f1530003c0801855260e0880c0081a0a1000798848e08012b9075aac80060806ae7008230802e080061f016ecc80180800ad927d1c480260800515019a18803cd99be00070026a00004e09c15c001208045a3000b40803e3a085c001e838c7802e641c34c00121fff08009c08002cf038760809208001d30119bc801e0800035080033d0fd00100e216380c00260816a950000b0804208005bf00745c806a,
  0x800a81005f58803071bc38006646e1a400900800529008484802a12a81800441169c000280804025025d10800208715c7000104803cd6b604000a0801af3053160808a05b71c005008075f500325c800408001b12dde9c807e08000b5303df88042080a229002004801e097dc01000018804e1bb8bc00060800e95001d40804808002dd181230821ed6f09400ac08074b100024c827c01b1d401bc08020ab002a848042080215f00160880020800c2557775c801c0b7084000e0800ffd2c6950801e08003ad2b4da4803a01f7a0005a0800e09000ffc803e044e70001c0803bb700f79880b408004550235b08050080311900cbb08042074834000609046000360284e4019208018b300bdb081cc0802c870047b88110944a980046098acc003c53df8400aa086769d00020080603346c0002e0800c6d06243c803008c78400060d3b78004a0802e5b031e4c8046,
  0x814a95000ad4816e080082304bd20807808032f3005190802a0887247000084803209fbcaf000008800c03f0a0003a0800ab500192c800681bca0002a0801a4d056964801e729b10000e0433fc003c07a9240042081c6800280800647006798804e080152900d374815e212dd002220842c710004f4837e090264d000010806672ab140018900ea4002808a72c0038359abc003006028c01f808a36e500005c807819db0c007e08043a5000ab880a67cd4e4001204b4080042141aec001e0804fa5004638803608024b5003cfc80064f98f0000c0800eb7018ee88048080cd250020b88030080f2ef00016880020906eb500002c802e01c60800902f8ae800bc08010a500d9d08462081663f00182c811401bb24005a1000283032b10804808198d3000140802a581bac0034080201b0008dc801832fa540090084c1b900039c8060bff55c0006,
  0x80059f1dcfa0803c0800aa90d972880da0800aab05b7fc800c083d37f000314804e2024c000d204987c002a9d5448002814aa980044080009509d3f0801c3187f800861bb2f4003c08015f70715c480100800dd3043ca4806e080062f0e519880046e07f000080800337285fa08028080001f100002f2a6b1100549a561800ba027aec00ea08011e7267de08008080025908002dd00c7d100340800119020c5880540800a49008dc0801e080387d00c7bc837e10efd800d408006bb00392080400502e0006605ea4c0018aadaa402a208005770045a081120802d4300390c80440806695003df480540ba65c00060490c0000a146874002601b020005226ba4c00140820a110009c48030080043f015d6c802405c1c4002226b938012e0800c6d002a44810e10969000780801f3900c44080a2080052f2c51a480580805a5b002184802c15308c00c401c0d40018,
  0x80010f176fc4804816d1b400b4080188f0433ec8048090a4970000248086029cc8000608017630016f480100800167080047f00b0f5009608016391d9bb081e82220a000de0812f310036ec80be65c2c803360698dc002002542400a80ff61c0024027d240052080e7dd00474080325aac940034b61cfc002a083cb2d0002a0801a0800335079bbc82521256f800300809ebf008918801c0800c2f01707080020936a400520805dc100157880cc7d397000b0129bb00094a3576800082d44480052080433700600c80660220f800084702a8006408009851d45d0803e0804e8b000d248042080049d006b3080ee080079f0f2f4c80c8c0a6f4036a1c5ff0000208b78c005805d954008a08006073e9658800e01bb14002e34b57002b402abf801920804219001e0480040edad4001808229f300060c806c08001d30308f4802a,
  0x8032a7001c0c803008002bd08006d300b86d003c92012c0016490110000e01dcbc003a0814ae9000c6080060812d870000cc800e08ca3800c611c8e400b20e0e08043a33863c0012085b94f0000b080700573f0001e082874d000bf4804e0356e800c046138800da5bb154005e03580800e60271ac0064a5ee1400562b45280060728ba800dc0842b810001b08086080f1fd000fd4802202a600006205d5fc0064080175d20d99c802a08005b3072c608008080143b0018b080940801951001458801a01e7f4008a4084a0008e469ddc00cc04152c013a9b0ee800300817c03001a68802a2325c4000c393b0c0096080081517af8080a00800139080017b0141c1009608032ad000594817c0802a010010fc8118080529d00045c8080080e8310013fc8052080e23d000408806c0800a6f0503d080da026d040054080005302f9ec813c,
  0x8452a7000120805a0837b0700006c8006084e58f0001e0802c08016d3000c9880b40801c130bd8e081d20291e401e00807439000dd480360802b31000d50835a061914000808174a10010f4803c0805b25012584800c01fb5c002e1801e0003817a19000948aafc800c80802065000788811401f3300006c09afc0004597564002a0802a1d001ba880bc08017e9019f90802e08007bb02dbc48060089f0f50000b4802c09f47c0022099fc15000018800203767c001e08024dd003908802a180000bc4c384809c0806fe90130ac8018080260f014ecc80101710e40282190848024808028bd00db088010080030500ccd88002080035504bf44801004c2b4000c29e4c4002a0800e87006ee8809e080082300c3dc800a08013932ee618816214ae34000e2f0518007204fd74000610da58000c08000290c1ca0805a04c8c4000c1ebfd4001e08002f5007e288012,
  0x20d40000a0819ff7001b24807a2464a8001e08001e7039c44800610ecd0003408023f300451880140375e0008a0813589001dec801c0857b7b000144803e681488007808002090f48f880640800cb303dfe0804408017771dd81882a04d13b800121f904c054a105120001208031ff02c9ac803c080015b011ae4800e2ad67800540800acf04b68080100800e5918c420801823805000244f97b800c81741b8002e8ac5dc00180800fbb405594800608018b90963c08014080887b000208803608003f1080045d00b6ed010e74137000120a762c00d008084f7000bf4800c0deb1c00b60803ee100375880280800e2f0bc6b880081e2528004608037d5003fe480660b6eb000080814e7b00020080280805c0b0012308012082adc006810000b30eec54807e080319f02abc081ce0800b6502bf9480640805fd5011d2480024edb280004089062f0000908024243eb800b4,
  0x80130d0239108002663f4c000c080635f0008ec802401c534000408009234568c480120805d130002a080482b2d50000e431a14017e05020801bc1f3d4000c6080087192f6dc85a2081ab2d0019108036173a8c000a08026f5044df08002a2a454002a080899b0058288034082a24b000270801208001a31a8c7480420ebb4800246bd0c0000e02743c007e080015d0800409011099003ab682cc001a01af0000a0a43c4000aa0816a5f000254802808007c316d00480aa08023c50020188048239c68001c0800049381c0080065ba82c005014d334006c0c06f5b000004801608004c70085508078107fa0016412608800ac08132eb0006c0825401f828042408001c1306f30802a080059f2dcd8c80120804f2d0022688024080032b005c7080447b10b8007002b60800780800755024558806c04b4e0000c0809257000588801408000a71753608030,
  0xc6fa40042080032b021fd0805eac500c0020552c040006080127d01c7788076097ecc001409470c012c080d16b002084807e0806cb301d98080c60f2b64003c080983b0020748010080146b05ad2c805413497c009c02febc004230a0380060080013d080040901105903ec08010f1001fa08006080145900da5c8094056244006601cb60000243679c0136cb4330003801c180004c049e78006c12d6b00138d1d720018004bba000200800347570b2080823e1a5c00485fd0cc00566a4120000c0802ce30025a88054102260003a080823300078c8128080021d0be60c81da08014b10620a880e408010510042e081de0c66b40092831d40001c0800e35012af8800804a3f80034085aabd000030800808085f9001b80801208001c912f5bc803408000fb43b804806c080285d08d3e480ae1fdf40007e03fe64002a,
  0x8028210373e081620230c4001a2a18e8000608001010800107021d55003a081125d000cd8806001a538000e3949f4001e87bbf0007e08007cf00d6548094080064d00c29480f2086aa530001d882e002e428003c08016c3067890801e22bb7c000e080abfd0041388010080312d0011588050080330701cb3881c0080050b0072a880383199d800280800043350a78806208010af0cb134805208275d10000908068050200002a06249400220975d80026055f3400c408014e700be44801a312020000608238eb0001548030080c17b002a64800c080092b53e68480225260f8006808013070095a8802a23e22c016008da6e100005481b008036af00fd2c80249acaf40090080468100642c80aa69983800a601caac00960803fd3004ce0806c01a02800cc582b7001fa080ae230021c4801e0800b8900f880806608137c500010480b8a4c5d401aa858630003e,
  0x80136901642884200497b8000608012b500dd04802c6d47a4004008003d12e9f2c800e08001cf04ab18807e021a5400246c82f40096080003d0859e881d2080042d06d68c80e003c8140012080028d0f07f0806a0802683000f9c803e0800aed00ffa0809a0e292c001808021dd024ef480480800167054eac8008080037300aa6c803c05c9ec0060cae754004602623800c80801de1101818804e106d6c003a0802cad091a288048191028003e0800151098adc8018080d727000944809097d3ec00ca150258013225d58c0206af1e4803584c74d8002402f3a00030080010d0110408032080291100568c80340bee9c000e144f68002808003b918b4488006080033d149484800e0800c5b37d260805a0be3b85000004802414dcdc001608000490800407040d89000c08000e308004b1043861004e0d32cc00240800dab225384807a0609280396080b6630071ec811e,
  0x8000c1224d188012080028300786c8006080649f00b62880080800e1d115948800c080009d08001b103947100a002967000440a295800b208001b705aa1482165857080344080155f02df50805e0800eef306f3c800674f748000ed80e24003c021b4400780809bf900b8ac80220800d4f00b4c0800c08000970351d88014906500001c03b418002008024d70619b880c616408c00d891cab4004e08022090023b081540819b6700067883140800d03417ee0807c0c034800429688a400440c5086b00000480640297cc001e0811eff0001c88050243a1800041593300042080205103d23c802c080060d72b9b4805a081520b000160804c5d79f8007e08087350002dc824cb8e83400083852d4005403d22c001208063e9017f68802e082d19700039c8084080116f45d224804a0895fb1000020804e08406e500028c811e08008e1002a18801408013f90bd820807233f854006a,
  0x265a78000616ebec001608000a3016bc0820c16ea2801da080357105d51480106b2734001808007bb00504c805c08004c1028a8c806608000650231208030083323f000140821410b07800420803127043524803c1e22d400360242d00084c6fe28035c080116f026e10801008001f7080051b00d8910018080009708000ad08526100e0080010101de60808e06732c000e08aac390000988094080cbd500018080c80902b0003a22923c002c08107b7000d04800a295890004e080063d050fac8002080a4ad0043908012080115900416c800a08054e90151c88020768b98003a02c184004e4e7cf80032285d34008408032ad02b07c804e03cfa0019c082f2810005b8818808008bf0f5eb880180808bd500126880245fd76000420779fc00520803f3b001cf880020800b8d00e23482b80807cd500b11c803a324c30004808013ed1042808014b5a8880022080007108000899269c50006,
  0x859acd00028080b8080ebdf0038d0808c08c50b9000058800602240c00700ac1ee100000c80960801885004c2080c80800e7502b790810602913c0044080059f10bc14831825517c012c0800c833c6dfc806a84e220008408012bf28a3b8803c08005cb007c20801a08016e506335c8088c648540038094b4c00480814a3500041c804808000df575e3480363c5ce001ec0822b9d00011880760a93d9b00000c806006e0f400420804e79009a38801e1a5374000c080289f03426c80d20800119091da0804208001cf1fb504839e080061f027ca0833c85ece80030d951e800460800a859dcca480184737b4000840d4ec001c0804b0d00030c80180abe72700000c803608024cb08e368801a06948400120808e7f000530802a0804783001774802e0800551339d2081d60801ec101511c82a60823b2500008880e2080ae71000dbc800e01b5c8001611ca9c004e080002f0efdc0803c022ae80068,
  0x801105029acc802a86d6a8002408052ff00ad408006080c49d0023ac803c01e5340080043ebc004e080087102936080183f93d0015a7f77cc00020800a570017d8801210ab6c0034022794005608b82670000808036080137b0201f4801c080f067000ec4834808003d7030b4c814ca4500400be080080f03df0880960804db1003e04802a059208000e02f80c00221f3e780032b5f5d4002a081546d0000e0800671d28400660dafd8006a0d3794000608069b500b98881b209ab7400069e5f28000408058a9007c50804a08050fb00037c801e08004bd1d41a0808408023ad00102880b847ecc8020c675df002dc081ddfb00146880f00800fe9007528804c02e86000120876553000054800c030e1c002ad9d8b000440793d80078039508005e01b8ac001e055b60006008003ad00f9608018082d30b0002708038,
  0x81096700022c803008024cb01363c801202411000220804025031a1c8014080ece7000394803a080d65d000690803c19eb2800361e009c001e08005d5008fd0804e080002908000471176fd008008899cf00008c80640802acd0014dc816a1eb1b801a20800b2d3056c481200802ddf0117848074268634004002ccdc003808005090030ec8042a9dc3804d203c20400181ab14c003626ac180056080993b00e374802a0379d8002a04e4cc001e0886e21000038801c08052eb01ec3080484f37400056080091d008aa480700803bf50031ec80020800abd21a03080520802f7d0006848014082ec8b00073c803a087a6cb000090847603197c00182059b40004083c1c001a0a349a9000008807811eca80090141c3801980d2668008408e3c9b000010824c1967480078550618000a08002f50484a4806c0801bef004af480189f5e74006c72afec003c,
  0x8003d1049e188044176c5000160804f7b006d8c81020226e0038c08000d3020648827408125470002a080900802bf301398080447eb1e8004009d338000e0808c270077b4801e0812ccb00016080060800b6500241c8054080052f07f444802208f3c7100001880ce080011b063814801601b120000e080155f0035ec805a08003f5016010802e081ec910003fc80184dd2f400080800f0d29d3ec806008009ef03c5cc801e0800977c4fbc880663400e4000a088c98009608026f501e924803c08006a344cf64802008018a700097c802408017b30723ac801ed878d0009c07b6b8001c08000c108004cf0363c1008017e94000b80383700008100001d6f10408150882260055e080032976980481f2080972500a78080180800a1f0064d0801c083b3cf0000d88044080007f08000b37fc6f1000a080051100747c8072037038004eb84d3c003008037f305e1dc800c0800869223b3c80260804627018da8801c08000890306008086,
  0xdfdd0001a08000a301757c801002673c001e0800b11036ba0801e080089f01b42c807a08009a9015f5080120b1b5c005a10b00800220521dc007808566d700009c805a019a7000ba019f8c008408001fd08004b10081fd03780e66040108081b7c100009c8162080035f0118b082b208012af1ec30c8020083086900008c801c148adc001449cbdc004c33ea54002c080078d0037e48048080017b016594801608010fd1161c0805a1c242c0002ba4468003607325c003c0921bfb00002c803408078770003848032080159b002198801e08003d10a6aa4803036fb74001802f17c001e08079f3007450801c0809299002d788248080de590027c88072082b855000214801e086fc8006023d628001c080006d09465081a408053ff001ed880c603708c0020019de4000c0801d99002e24804229aa40001e0801d09002b0c804008023ef097c14806808001df0bcefc802e,
  0x7328d8004003d0c8000603a9ec0024086acf900012c801e08004cf2091a880020801f01003014808208008a505976080200803167001be08004cda3b800360800fa3001b9c80300803f5f000384800c084afe3000324802a08049e1002e20801e080071f00dd1c8038080062f01753480960814ec700011880301305c801126e0fc40134082106d00008c80fa08448f1000168803e11925400642c9a54005c137d5c001204584800a0c33a68003c080023b32c070806208016c3007c24800c048b2c004c081ed3f0003e480240804751004644806008002ab00b4b48176080161904edd880d602f57402b8084d83100027c808c080146f00e6d4801808043b502196480a608016f70028088038080098900bf68800c0a8010003a0800a61d4225480180800029296f34c168087b9dd00002481be080010101db008136080033b013bb481ac547214000c0801915001edc8012081a953000b00801e08002bd00ae44800a,
  0x8003010078fc800c0800c890030848072080067f4d0bb08024080010701d808807808005db95f268801819d3280054080002f0582c08020021700003008a3a00004143b6800780977580038070528000a0802fd1000f9c800c673a7c001807ead40072888d98001a024c8c00040c57fc001e080055d002b80815e0838a890000ac80c008005ab03ed64807c189c54009608007450154e08222080177700495c80f802835400400a545c022e080316d0022b082060802c0f000afc80226e88c0002601b83c00040803cdf0094bc806c03ca44001408baf7f00003480462b27e0006cabfe2800020d807400c0156104001c09902400660800151019680805a08001d300df44803203d91800fa06873c004408018070012ec815608011270010c080e40e6ea800a80809bdd003bd88070323ad8022408038c500a0008324,
  0x94674001e35950800620b72a75000004802241061000141895d80064080c6910003008012080092300b00480262e81d000160806a8d006b9480080808acb011af480520801bd90186f080980812ddf000680800a080650b0021e4825809ff91f00000c8152080002b1171288046080108706e2bc8086080fd6d003b8080300800a6f005de0802a1c7764005a2fddd8006a0800119080016701e6550036080003d08001df099199006e0fc6ec0010080327b0031748002081890d0003c8807605c8140062127f1800be2cd5f4001407deac007c06aa340012080001d08a6d88030081f3e5000d68802a0823ff90000b4800c769f5c0080082598d000104804639fd50003608ef1400440810a71000344807808fe1e9000034810e054d9002880800b5100140084500800709002020803a5fa68400301239b4003c08001b701a8ec806e03b998003c08005e700b540800a38df240030,
  0x8100ab00250c82e0080a37300738c8108509ae400ce0803a5b00578081b608d6bf700003480840814be10001cc8298091a4c003c704ba400260804b25015e18802a11e7ec003a5c5830003808028ed005ba08022019914000685dd900018022fe000060823b7900018c802c05ebc4001c9a6e9c00f20b3a20002a0800a61b77e64803ab51ce80038080028d0768e8803c08029e309bb3080fa42c654020a08040b1001608800c08002f594ffb08212025f24006c067ebc000408000596b928c84d61161a0005802265000020806aa3008b7c80300200bc00280ab5f40008b5625c006408004a928650c80020671600030309340001633363c003c080003b08002bd0a20e50014077c5400901bf67c0004080664d003e4c806037adcc000e0808e25004d50800a48d32c0066bf0c7000323be5ac02bc,
  0x1e1b1c000c01affc0060084f7c000424f18c003e5ab0a800180800bfb004c288082032934015801aaac004208000c108006f101e5e1002208000b51b6864c01a08005e7041098802808002f915f9d880de08000e50148d4806608020c5002b50802608f9e400e8080c7cf00957c80a25e79d00032316a44011408009f7004fc483820257a0007a0e644c0034d6dab400240800be984d674800e0804be300d0a080060a358c004c08e755300006c807e896ac0002c71f308009c0809ca3000370806c0801039002138811201f44c021e01bbc8000a080647500bb74801a080042d02fb70800c0813b1f000838800c080a3210002008010080189b04d760800c0b98f800302d5b68001228d754015e08568eb0000b880280800f4f1b7b48805a080654b00441c801e0800f0b00c9d8806810dea80042aed99c009608011150093b880880801da500523880e6,
  0x51345c002c080134907205c800411411400d2080125303ed308018080166f000e40803c0800b2d010f3880d808008bd003af880545fab1001520803b1b0006048216080143b005020826a08001b13b05e4800608000c7027a40806a06b3940006026ca000900800095683dc0804408142800240800083080013702213100240818e9b0008f8801008215f300061880125a513c000c983514001819eef4010808043e102af3c807842b8a4038a078eb80060081678000c09099000061cc47c000e0800161080022300e009000a0804511001ddc803c08004a901a4e4801e080055101b84080141b7058001c0800bcf59d4e0805c080065b013ef8802e0803eb9000b1c80780f8f4c00ae08000590e490080800801d6310ea00804e062cbc004c6eaf8403e6080051111c9008046357954001a3f9f4000706ee56000144cbb48003608005b30379e480c673ccc0004e,
  0x8005654af57c86aec3bd8001c208015d7000f44803c080f7730034fc801208000e3080010701c0a1001c080043f00c378802a01b7140030b9b2fc0012080092500a8308068080050b006e808024083e31b0003688088080033537da18800e05788400d6080052f00eb20805a01b18c000c08029bf027a2c8008080328d00895480100333b400840804b13010284804e08006cd2b8b408050080002905896080402fd4200024034338000e08347d10003ec80be5e2840000608011a70038348072847d700012080011b241fbc8030a0e594000e04019000640804973000a98811637b554025017e62c003208030df008b5884a4c5dd70002a08518e9000044801c080b2f9002454802c07373c00580876eb500002480140209b4009405ca6c0032b281a8002202ee84000608029a1072498803c080015b08001fd04dee1002008002cf023fe0804208006a300b68c82040bdb740010,
  0xa0a068001072f2280002080092f08807c805e08030a30005e8804a080510d0108a480100800fd90dc47c804e0804e1700c5888056026974001808013870443bc801c08000ad080011904ecb5002008009c7096a2480c00802821000c64802204e33000427b3a4400140826c3300010c806a080003b04d850808c4b51b8000a08071ef00198c802c03b26400d2756de8028666957c04d60916e0f00001080342d52f8002001fc78009601f30c0046080015b0282f0800c080103f141318806c0b940000ba081d5eb0000fc8002090104b00002880340338a001520800bdd0a2cc480460805d6700069080500a5cd0004801e5c0002aad2874001c3a197c000808087cb003a0c800408018d7004c8c804e01f380000608001bb08003b9027da5002c080148d007dcc801e140a2000480801e2f0e41d0801032b7700030080010d01a430802008000b51e34d080b20285240128,
  0x80114522b37880240f04500006099c240042080a83b0023a0803c08006f700d90883b0080526d0035c8831e080e92d0001b480286e84ac001207861800180f1c080120085131d000048802a080059309d71c81505e1424000e04abd80042d554940022800010000e080134511c3548016080006108000c702d529001464e92000280828f790000f0803e3f5734002e021438002a080001f220ca480020246e0002808003a1003db0809e080085924287c802aac3ac0003401eb8800a80ebf68009208aec2900009482f80800bf544d594802c080be25001e7c8552311138004208051d300247c8016080060705866880442800005b717c0800c7bf03800d0c1117800440801549027080802206b9dc004e141ae0001e0211ec002c0ad26c001c2ef3bc00128b9110002a8392ec0014080546b0028ac801c0804d3300bacc8002,
  0x3fbd401d2080028102c07080180f6e40004a080a9930018bc803c02102c003008009fd02600c800c02f524000c080386f02d32c80be08007b502f538815e020dd400220866d790000d880c0080092b0c91f880320800397004a9c80a8080d715000b848046790d580032089653b00001c802808bf1400380908061000034801e0800dc9010a38804c080082100d1108068211ae0001008006fd065b8080180879300054082899d00010880f2a7614c00ae7b9d880504080025928eb608162173ac40016082ed27000150800608007cf2c0394804eb44ab8002c1627d0003c08005b30055d8805a08093950003f4808208003cb1a94c080b008026ad00412080700a5000001808006551994d0800819c04000340802c93074238803208000d308001af0ffc35001c08001f7011784803e0800c070dedc0802e046dac001e080013902122880c208080d7002eb4802831359c0014076ae4003a,
  0x80455500633c800c09a464007201b0c0000c08017b9000f78802c08666010000b080280802c59051f008006080075198a864802605489800ea0800b7b03854c80480815fc5000acc80300815a4b00029c800a6ce8b0018808008ad080e40802ebdd92c00120802cb3000540808c0801639000ce881da080019900fc7c84e095c4dc00fc0c84940132d7906800660802417006af480160800aa901fda080240801693159d08802427e790001ab8306c00220803e65038e08803c08000e908003ad0622e100060800be902781c803c049fd4001e08007db93c420800c08b062f000018808a08001011cdf048080890c5c004609f2bc300001880901b7fc800120800d0119aba4801e0800565055de8801e0804423010194800e08001b1008ff0801e08004c71ab2dc807e0801e130284d8807208065710004e48022080152b039ed080543b9d78035a207f9c0002080d9330001f0806a080824f0003e480722868180182,
  0x471b0002e3e7e64002c41e324003c054f94000c592edc00ee080083fa19f70800e080291103554c802a08032b30004a0804c2644680054083a279000060801208005510040a4806208044c901bf58847408006f107f9908012080115f0119b484200805f11001d0c801e080a7650002908028080020b0112208032121f04001c08195a100069c809208005ab0a83a0800a0de384000c080008b08000c70dac65001208011c5043590800e0807fb50074ec800a080023b0161a0803c08199ff0015a8805612bd04003404ca7c00363ef1d80006080059300c15c805c01edf4002e0800a7b0390d8800c0800061150090802a04452c004432c74c00ea083416f000100805814169000569ae06400105a6d8c004a08004ff003e5080400800bf50048f08032121694026e080011b11d150848c08024dd0013088014034f9000063015dc00600800665002ecc80120413000022,
  0x572b7c000a097f36b000018805408019a901d370801a08000a708001012b32c500ae0800b995aa8e0809001c10003c695fb8404320bc5d00016037a1c00380803bad005dac8016324918006208c8bb500001480408d510c00120800d2b0260a080122afe0400080801a05080cbc80c0080015d12ee5480a835fc2c002408000b502ea2480240b0a7c0004080032900be5c803c25e27c007e08007e10057308030211890000208010c101444c805a0806a3d0008988004080230900453080182c3b8000fc08004250daa48802a0ac03fb00000c800601b94800781da2880018034ed800260934cc00041db50c0056080022d08002ab00b159027005d0f8032e0810b830006e48038436a2c01141d8e2c00760800a670016c8804a08003b90149e4811861c9bc024c080043f00c8dc800c04f0a400501413dc003a080002f08000470a71c1000268657c0006,
  0x2e9e00038080055d0061d0804636d74c006c0429cc011cbf227401ce23f648015a080062b0033cc800208a2c0001608004fd01ec54807e63cb58002008007e101af08801c65202000124eabcc00c808072ef010c9480240b9157d00000481c80804339005d34801c0802a5f0acee4801e08002b30436e0807e0ca79400800823f6f00019c8058080004708000531ed32d006e080164507a008803602216c0046080006b084f6080260805f5d008b0c801009b7840042094561f00003080cc083e7b30003188060369cd804ce08141ad00063c815cbf8c5c003818f5bc002801eb94003c15d4f400380801d0911300c807e04876000e425bd48009c0800b89002b6080c45d1218001808012af044cb8801e11046c002c080217d0095fc802a080020902224080400804bf100e1c0801808026ef020af0800e0802063000a4c801671326800060804adb0003848068,
  0x5a3300066038cf4001808075fb00426c805409faa7d00000c800c06438c00181f7e1400020800a81003980803c08002d70ba7e8800402e20000180802d71001d708018080327b0004e0809808067270008b0800a080444500036c804416e674003408003ad0620c4803c0802e0d0005ac801a0800f47001540802808001f30168f0801808000590615c080544f33f8002a3fa9440078080025700c51c80bc08030d109e6bc800a2c59680060080e42b0001c88042080071f0ac29c80a808023f30166a4807a080065b0062c080a0080011920ee00825808268c900069081b653f85c035608011c51bf68880160800a391ac57480140db10c0036080281f04ae28802a0804e17029a7c800c080020b1217b480420800acf021ad8800a0642fc00180804291000b4c8020085dce300011c8028203c7c006011547c001204dc70006e5ababc027c080b5ff0001b4817208006a1006288801205595c002a,
  0x8003f16e7fe4801208b71c300001880060800e710077ac800e08002950881c0802e0aa7a8f00000c803209cf80015a2301cc002001be8c001205fe88001c1a565000c808018f502b820805e03a044045e358298007002899805a01dc4a800203e3f480006080103d08ca14801c7ed47c003c08006470ffe7c80200861d3f00008c809008000ef02f3d48010080011553217c80120802443014b088014028ac00036199e040006020de8000684a804001008007b50125ac80960802ec10591f0806c628b48000e0800b6501bd548066322d3000101e8610000c0859e69000048801205f0dc00620802d1f005c5080f0081784b0006108306080159b01243c85100803dcf00182c802e0805f7700169880504fcb88000608019fd00634c800403141c001e249288000608023c902493c808c5baa04000a080023300690080180803a1f0119d08030,
  0x8030c70068bc816008003c779fe3c804a082c7df000800803c07e2d8001c08044fb047730802604633401180800cf70d758c802608020c30049a88006020d4c00a0080007f080028302af550102080003b08002390586f9010a0800a930b18548340339dd4006209122000540804fb70021c8804208046a900989c803601e2d800e866bb98017c28a18000120b5c4c00120806ef3001fb8801c1c2300002a080078d08cfdc80142a8f140078251f0c002a080006b080014b0b8f41002a08afe1300001c80641d78040018080094d157a94800e0817d290001a8800658b9f4000ab252b800fc01be4000c00812cdf0000c0811a08027ef0bacb4808008001a500c1b484a208001390104b8802a26f7b4000205e7b000a208001e7080051100af6d002213cd580002083d80d00008c802a209330008803cd8001e208023d5000f148016080690d00ca50803e01e81400722bb1d00052,
  0x80065b30e52c80141ae60c00420800e5900a048801e7af984022c0427bc027e4713b8000a218184001a08000e301f930807e28bb8c007802df040268039a4400a40d6e7400120438f80060080042504128881300664080122cdef5c000a01fcb0000608002bd0685a4807e0813a8f0000d88038a01018003a080013908001f7024475000c0802ea506f93c8008080059f009adc8006aa419000b808008a50fdf808006bda5fc000604fd58003c09051001a60290ec0276081c3910000e8833a08003370323048002abbe4000180801bbf0236f080121d52ec0244c7763400620800af30b842080120806d270010c4803c08fc61700005c804c01a1cc001e031cb0000608000a30fb25c80620800b0308a4a0802e08003d710a1b4804e0900a8001e0f3ccc001208009a90f0bb8804a080006708008690251cd002e04a8080062,
  0x8000c503d2a8800203486400d20805b19000640801c0800515006588800c100001d8d06308012074fac000e0800287027610801c080001f080004318a309004e1d46b4000cce304c00088de5e40016081d72f000348801e0804229008dcc802a6db7c80056080008906e624805a23d1180010026a18001e08002331089cc80543d64dc0018034014007e817908000605fde4002608038330006b0801c72c4c800360529740006080003510176080fc1a56c8004e08021950062ac803c080009508000970abf55000c0801349077d8480781bebec00ba0801d4b1bcd6880320807a270009948064024e7c000c080d53100012c800c01f6ec00240811fa500081c802a08014d5001fe0803cd59a08014407bae000c6080018d1f479c81280e41b4002206d140000c07e948001e0804bf700f84c809e0f7e10004e1011340058080008902f3ac8018,
  0x19b88000a080363500174c802063e14c00340800a3d107b5c8012086140b000078801416661000169272ac0042662b80007a08d2d400120800e8701af9880180801bf7001528809c08002ef06d400803c08005d5005228803c080018d05ebd0805e080010708001373414850008080041b031bdc8034080b4b5008a6c803804d0a4002408064c900502c84c008190f7000384818ec730880108082b3370002188046080314b00ac2c802a08002098a0a38804410000115fb010800a08008c30cdcd4802004ea24001c080877100024c806007a1b400320801609088d20800ace2d4c00360800e7522ef60803c0842e8002a080005302fe8c80a408002393a36ac806608003b3042400803465af78001a080123100de14801604b348006e080007f080015d3a19d5007cac8dec000801bd3401f20800313258370805a01fc840360cbbf7c02d00807f3900050c817a0800989028ad8801c11d4b000e4,
  0xca026c00e6086db170000b8800a0801cb7010f7480500a700c001629f9b8004e08022bd0006b48060081ff1b00027c80a414cf5c0012080136d0016d0802808001c907d820800e4bc19c012608007510efd88823a080070902306c82320826ba90005a0802a6a7d84008008015bb071c8c802208020c50bed28801208003c708005b3003e65013e080008901f338820a1ee06400660695e8001408001851166e0803c080144501feb8804204a54c00400b973c00540800fd348a5cc801a0814e7500107880ba080061f04edcc80b80610ec00800800ae7003cac81ba08006d3004d7080fe01a27c0034080c9190002948012035058002c0818ebf0000d080a608001df0180fc8018b1f1bc0062047d1000780933a0005e080078d0025d480ec080012508001cd01421d00480df01c004e453ee00012085ec3f00013480d66b40f0012e100004937e8a482260802c5707ab388384080083f01dee08194,
  0x840cbb000054806e0eccc800480803259000578811808002f565c1d880e408007ed001e608338298550001c16564801ec0806ac90008a0808a08021590a81ec80fc08131a100312c80120815c730000f0804408004a30241d8812402472000208ba360000cb30c48000aceecd4001a080c8810076c0805469f0f800600803bf500098880040800377125190801e0de2f400080802867006a6480420ab8800016080004707d334808a037bc00054080013d05ebd88048052e48006801c5280060274f8801f008000a708000b50352c900625bd7bc006608040f70005788144080105157778080f60377bc03ac0800607004ca480480803d0d000ad4801a08005d1572c78806a081e2bf000084801a0802a1d0a771080c60810a2d0000d4814a0917f00028080676f004200801a136eac0004519b64002a080037305ded0800c081b4b7000b888012676254003c277644000c,
  0x8005650bc3408078081a6d70004b080c295d28c00760800ddb001aa080ce3a76b4004c098f72b00000c809208018d10041c88216080076101cfb485462c0710000a45e844000e0842e0002808004635864108048092040006e0800dd5216254801208008f900ddc0804008337d50000c08024025038003e080074b00283c8016080033700edf0805008000950193d0808208bd6fd00009c800c1a9cac003c026244004e080006157bb80806e080144d39ea4c804c0811eab00017480180236ac001a0800125020ca88070bf69b800082c5d680016100001d388b3c80480813b8f000144817c05b54400ca0801f67002cd082ca0800f0b0450e4807a2889580040080017f08001b702e3990134080040901c00080580f46500018080095f57402081d40f3e28010401a710001c08088ed0016f88044081cfdf00013080660806d2b000244801c36357c002c080108500cb9c807e03eb18000a,
  0x801d890045e0843208011830adefc801c0499bc003002f8bc0006080174100148880140805e85000e50807c1b17e8000608000b508003fd016fa500a80800bfb036ef480f6051210005651a154001008000df35b704803e081e4550001e8800a080035908003f500663d001a08001370166a080060e42bc001808005cf5cc32480043659c4004e,
]

theorem S0 : RSFrame.seg 52065139000000 52065139998356 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410014414001145514404555445554510455550555555555555155555555555555454515555515551111551514451555555551555555555445555450455555555514455555451551555554555555455555555555455515551555511551515551551455555455551455555551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065138991808 0x0 D0 7663 = true := by decide +kernel

theorem F : RSFrame.finOK 52065139000000 52065140000000 52065139998356 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410014414001145514404555445554510455550555555555555155555555555555454515555515551111551514451555555551555555555445555450455555555514455555451551555554555555455555555555455515551555511551515551551455555455551455555551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065139 * 1000000 ≤ n → n < 52065140 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065139000000 52065138991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065139 <= b) (hhi : b < 52065140) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065139 52065140 RSData.cov b hb hlo hhi
