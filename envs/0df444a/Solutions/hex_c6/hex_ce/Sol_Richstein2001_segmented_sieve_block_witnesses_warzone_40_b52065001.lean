-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065001
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:27.326174+00:00
-- url     : https://prove2.me/submissions/111c2a73-6fbe-48e5-9a03-567bcb7a215b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065001. Every even n in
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
  0x8005f3cab1c880b679769c0082080038b165eb8828e080220f0668c481bc0801de102cd3c808649bce8001608000ef02d96c8038490b4c00120a73f6b000008801e084e8d700003480041385f4002008019150158a480103d548c000c0802921000d74801a0806521000a58809c08006ad0974b08364a76c580050081842b00021882d00356c8001e023d64008408113e300052c80303aeb6c002808271a30002f480020471b000280802db504398080260210a40012041c30000c01ece8002a0803ec3002cfc80cc65f0bc00420800c310a820880d00801d23029778806e08045770012f4801c08043e70005dc803c3755dc00360c795000120800371921dd4801e184530007a08338f90001e48004080e90b00081c801a16c360004008016bd013fe0800c080011933ef288008080015d080020b08c8b9004608005ad05e104808408006a30050dc805415e10c0072080489b0276489610,
  0x37c0c0010080155f11baac800c03a0a4008a08000a303031880260bcfcc00b80803c0d0016d482120258b8007802c0f8002808017f5002448804401e7d000300800a8b06d9d0802a0812721000adc8030857c2c0064080178d006b4c804a030a40003a08001fd0094d480360874e0001a28904c004003882c006c08021350007d4807e0800bfb070bd880b408002c5af1850801e08004690de324802401fcec00180816f0f0000e4802cc499dc001c11cc7c003c08272650003fc80a86fa3a40074080576d00a2c4808297e888001e08001eb033654813201f9c8002a76701c02b20edba001be080067f00943c81c6080319f030be88024080079d0563d0804805d840005008003d1077560801808011a70029f0801208060bf0004f480240e7ee400ca02fa30009e0e492c009c0ece4c004e0261a0002a07e6140022,
  0x8c7acb000030801802d840001e183bdc00740803cb5000b84803408001b100b96480183535ec003c0800de502913c803c0805345000354802603eee8002e08013d9007a4c807208006a100e8c8802a0e3394000e0b0ef1b0000088078082637b00018880460809bf9000f6c801e08000ef839ca0804a44218c0066057e00005eb15d2401d601e95801a8738d3801ec080199705c5b08018202bc002f4031f6801f2080013901ad548038287c6c00480806f8f0129bc8036080179b0028b88018080c49d000b48801608008f901395c800213bf98000c08351070000708030080465d004db08076049e6c000e16daf800fa43799400ce031fd8001608003fd09e8bc80140b97bc500000480060704a800ac5ea2e0002c0c768805dc659f90002e0809a4f00029480020801ad5001250801c02a4680012080151704d7e4800c1d4b4c002c,
  0xc8868004a080062300454480b20ae510013a06988c0054a400a40262080057742051080c2081155700040480fa0800eb900c67881ec08001f700d50080e408023dd002bc8800c035a60008a0349740044080b45b0007e4800a08001f3078690805008073c9000eb080189996a0003c16f7480024080013317e3a0807208003d73281cc801e01c1c0000a08011a5016f5c81a4095dbe3000024801208000df0800161302c41001408b8b800a6a23324046208002f93dc098805008001071331988052080005923430c8026833f380064080007108001019dac11003c0801633066288800e080a03300398c80180286dc001ec02d50000608050ed00895c8054080006d05df448006201770001025f710006676509c00bc0800f4d001234821608002a10301a08348087bf000222ce56c006808009a33a2cec80100806e030041c48036038cd0001408064490027c883960843def0000648076,
  0x80042700f96c83d20805227003c78850a081d453000a148026064e9800280654d8002c1d37800034d07508000e0800c730126348046080078bba093080240814da30027a8800e080df730002748054c35114003008005cf00265c800a18add000320800061080007f2afa95008403e0ec002408d6d5100001c801e1cb400001008004a311c3a0800812d7f000280837fbd0004808008080003d08000530b81510040072390001a080014b0997b4802a08016db1aac588030081152d00084880a2083bb6700012480ba58e730004212ad6c042a02e338044619d91400360801a7d0095808048080738d00023080583cc5400018080091d128370803c08000a3080058f01954900021eee64002208000ad7a0550802017c9b0004e0804ce703305c80182a9efc007605d6d8002a08003df003e64801208002a50c1f20801208008f5131afc800e1dda600012080f91d000c1c8070101ba400ba,
  0x80038f32c244837808306310003e485a20a6508000408002950149a0800c19c6980020081244b001138806408021f50e1fc08026224d7c000c08000950242ec8006136d9000040800f5b5439a88014080281f016d20803c08784a300005880120e9aac00400de0cc00080309ac002e1734a80020024f6800300811cf9000da8801601a52c00de0809a5700033080060a5281500000c802c0705140016594d80015808abac100007086b8080004f10f7a080b01f6900012608046a900089c803c084430f00010c80405f837400260800593355430800c0ff478000c0524c0004e080ee73000224802a0281b00010080334703bf108012083e92d000144804a06da980046256af4000c09858ff00000c80360800c2500265880240806a4b00fba08006189e1c00021358b0008e28fe6c00141298ec009408ad63f00005480300800709422dcc800c,
  0x41a6f001e80804bad003020849002304000c00585c0017408082cf0003d8800232a074002208011051b2c1080500800fd15b7e7080040848e8003e080027700ce14803c1369e400ea082220004008015910667e0804408000a7080033704daf9001207904c00160808ec7000348801208001a5045d5c802c025964006035394400102df51c010e08002ab0f9270802c08002590cee88802a234fec01440881a19000134803a0d2378017a0dd70c032c080136900313c82920802b3f0027d8800e0800cbb022edc806008046c700fd34800c05d1b400a0080e1590001ec8042080033d023700800e1dae2c0030038c0c00042c20bc004e0800337011ca08042080982900039c80980800823004b8c8054080814301449480240344cc000c080016101673c8006044398008e02475c001208047b1032178800c0800029080016f132cc1001e0803edb0034bc80c808322f7000064816c,
  0x3dbcfc000e0358780034080016703cb40800c1b1c98003c0801a890a737080c88597e001f60803e77025d0480a40800a3958639c816c08009d915a314822808080230011ac813a0801fff013270816e02c00c00103d9f8c002c080018d009adc8010084f90100003c800801c2f400340f9d4400260f4738000a042c24005c261e5c003a047118004808000a7056bf88020080e81b0055b8819c08013df28d5b080620800551c7534c812a04030802b208002950057e4803e0801709084838802a0b065c014808032b702fa0c80de080022307a448818c080004908001f7053ca100e00800c11002ce080781e34100012080e8400160800f2946cb60800e6333ec000408012fd000e1c802608002391fbad080b854e4c0004a0801ebb037054807c0800b930188c4800208009d900577080a60802e8500120c801808017f50baf6c802611ea480024052160004208f930b0000448076,
  0x80a603000aa4801e70b1e0001a0802ecd000adc80b209520800aa08025ab00af5481960ae0780044168f8000100c2160000c08058b5008b38800e0800925156064809c080011b115b5c805a050b40004601be04001209003000b609042550000148048081c477000904820e080094f0a0248812c08016d91890608014080b76d003068800608fd1b900005c804e534dd000ca0a69ec0038440444001e080319f001db08022086306b0000248056081c8050000a08036080079d00226480a803574c00942003dc003c0801147002b5c84fe0800a1f007a2881100591c8000c080a65d00c610800a082cccb00072c803e0800115780e008058c365d0001e08122ad002a0c8002080015d01ae708042094d2c00dc07dfdc01160804c0d000358808408553ff00032081422184fc00200819dd70002b4810e08007c325c640803c095b180046080071f16b9fc800e08003a11df720802e,
  0x805a290156bc80fc0aab9400943dbc24001e0800e9b09049880500800685006d888030087c28004c08025730075008006080298f00bb448020097f0c000a13c3e00038180000d8666b08040385410006c0808c3b00052881d619846c05b20911f8006051e5a800120656b400481be7c4002208004e1009db0805a1700040006027d500042289d940030d0bd2c000c0800905d7a5dc803c0859bc001e23bfe00036b49f0c001a0a910000042aa728002408029ab029c70800e9ba77c006404c4c4007e0dad9000ae8316cc004e89eea8003e3c5cec019e3459200070082154b0003c081940281a801f2080c145003964828c080af3300018c801a05ae38001c080061f0111f0805c086e453000028804608007e14a20a4803003a8e4000e169c30001c7da7f800ae,
  0x8003a11a8e848080080015d010d0c80f6080a15300646080240800f1700737880d001e0d802d2081aec1000d8481da0800cf713dde0834843ccd0000a08bfc0f00002480cc313a4c00060800e3b002868801ab31e24000c080079f002714805208000890484f880182b60c8005a080cd97005d9c800236dd00001c08019ab1a464880d80835cf30006a8801e0800bdd00e3f4800847b654002a08017f30d148880120800355008344807611b2780002385e7c00c4037cec00ea08004eb14170880264adf1c013e405440007058962000de081ad3b000174803040c11c00300803143000534801e3278880086975184001c7959b4000e087f98004606e2a405ea0800a6103c4e880840837ea30006e080302dce800024021f68004649e09c0044150cf4011ace0710000a1ec57c0018603abc002a08000b501cbd88032,
  0xcd557000300804e1d009ab08054080013334e58882c4552cc0008404e91801281bafa801560801b3103400c803c0832d590007c4803001d024015c10d2840160080085f70de74804e0800445050790800c084a8c9000078802a30000036171fcc02008008c313a40480c608067e5019f5880c007ec08007e28000075f657cc01813753c000608000ad2d69a0800408008296432a880120810c19003834801e0800af1018a988062168bcc001c08004a908a74482fc0800665033fec817ec7168804e20bc36c000a83be30002c027aa800160800f4f3c576c803c01c05c006608000e307d778811ab63b5c001a036b00002808015bb1c7370800803b62000362e3cc4002a080760f0024a0801c13ff98001a08000d3080010d02799500b44314340052082814d0004388066094098100000c8008041014004820e60c000608016f9031870801e25f04c0034,
  0x805a670107f48090025b24007a0800d3d0365b0801e081763900010481da08007f707f2a080d605ca3c00ce2ffdf801a20801f7b0e907c80c61a34480018080001d080022d1b0bb900240800a81001d108008080133713e100807208001cf00e26c802451cd9c0018d95a4c00c41a9a84002026d6940324081b4cd000b14802862b29c007e082963b00034880123659c400140803c430008cc80220f7fc8008c08023830c2ea0859e084944d0000b4800e0801669001fa8803c2d6dd00012be993c0030114cac0004199d3400120a8420007408013f30059a8803c08000650dfe408036080006b0fa22c804e0800481019028800a2fad14002a080014b01f8908012b40924005a08000290c9b58c04e47fd84004208003b90108a8812609c44400020a7288003408078e5006ba0808c0800377005ba8802a08004c7002fcc801c080008b08001f70a064500922b5f680004,
  0x91a98006a080254307a3c480920808351004e20803001d8c0000608002a562d50c8018080457f00e954802e11abb8008615065c003c1ad584001e095af80004080160f009a208066ac94f40026080079d006b98808a133ea400220907ff9000030805a047cf400360804a890011108372081a5430001a4806801f564005875b97c00121b7e480014c19ee0000408043af02e848801408004fd2974f08040c600900126085cd970000e482ea29af1002fa080247f000d0c803002963c0028080001d08c70c80060800f47125be080380801bef03e21080180801307030280801c03235800c8084bc9700024880461390bc002a226d58000e081de51000c7c80721125580258069d180016316a9400140c48fd9000004801c90c9840038088c2cf00002c80708f145c000813cea4000402db64004208cd0e70000308006,
  0x800a13001c0880a8a78578004a0802fd1002eb4801008000e90191048012080d513006330805c08000351fbd78808e080153700156c805c047fe400540aee3c002202d7380066319e3c003801cf840102157148003c080098f002560805e086e5a9000024803e07074806700802b8d00cac8804408003fd26f98080e802d27000080805e1300cda0805e01d0dc00066e0a780018023e08004a0861169000074801807255c004e0805c4b002558801cd0563000324c4c84007e0809a4b0004d0801008057230002d08018082b61b00006080ba08008cb004d94805cd0d29400160800d81001098804e6662c4005c0f4f1c0150936bec01ae08000df080010710dbc9022e080187f03b1fc80d408003a97cb6a480408520cc031208000674e68d0802c08007b504fbf88004080480b00b2b08024080102121a0f8800e68408c00160800061025da08008b024b0003c,
  0x800371021f54803201d7e8000c0803457000d40804c0800047080043f04e139001e08005d5006fcc800208383c300018880600b4bb390000088024080368f00dc60801c082c1dd0000d8801a0824445000094816c0805f110034a480e60800ac101b77080ac10b6180410ad68d801500815d1b0002f8806408000291bb7f0807808020c3016f8080500801b5509d8a0806c08013eb007448807808039bf0068c8804c054180003c03ac9800242010c000267962dc00520801247002fd08098080603700592080102a3180001a054c640022092da800fe027f1c003a08002c5183af881b8080157f0201e880160800b2d001524810e08017e100342080501ea7c0006a0964d40536080187d18bc00808e084a035000414800e01dc98000a02a624001a0804813000380802e083dc1500003c80260801297000f88802208008692cf3f4803c080a699003ef480300371f400503405bc000401a2a4004e,
  0xcac0fb00000480160c5dd8000e0808f6900110c802a08224710000c88082080618700641480680802a9d008f8c807608001e71a9c28803840f56801c8080044903db9881c61e1f14018c0804ded0018b4804e080206503c978811404e45000680801de10252a0801223ad84004e0800af3954a608040314b2001e20803497000c6480780801f0f000a3480460800ce3002a60811408015912c1438806e0b692c0028038a540008026aec001008058a30192fc801403f61c002e5ebd980048080004704eb2882820bd99c005017bf3c001e0800445004ef880040800e872ee720801408003fd141de8801601bd8c001409e5db5000014804e0800239548f7884b4083b0f3000660819808001af4ec0f080080800a1f07b6e080180805aef007390800608033a3000b5c8072d5d880001008077b300bb2080680821de7000110807e08032ad002a64802a0820357000dc0810c1f4058002c030770000a,
  0x804bbb03cee88014093d10005a0802cb7004e048064080058f003a44805408017f500965484a0027f64001c6276cc004408015172992ac801e2393b000820803c4f00398482f40800f950077f4800e080011537fd1880840800a57045ce0801841b2b000a60803f790005dc804a08356350000708022080d9f7000edc80cc05d744003006e8d4005c03d534001208025ab013a3880360806be10012f48024080667d00026c805a0800c9d00ccb080342070480020b70a180054057680011802811003a408004c100435880161de704000208005d10112e8800a1cdb8c0026081276d000458801e080317300827c801cd5cce4009808003fb056d44810c08004c74e3b1c80c2080078b00d0a88024080074f007c10801c032dd8001a70e994008a080121f00115082a4081d8e5000b8880f601f1c400a80802b99001c8c80f22a2048000642dd6c00700d37dc0014,
  0x344154001808ae7c00020801d69083158801602f424017a081378d000168809e02c884027c080c7070049f4803c60abdc0120080076d01b2548006095c2e9000010805219da0c00141c04e4001c0800a4900b2748018080ce9900291c802a08001c900cca881020800c9d0063fc803e55481800300803d37001f788096083c2ef000094802e08003c702796080180810d9b000570801a05ded400b80826659000d148042040b1800363194dc001e08033f1009d20809c0803f3b001e18805608000e56e7b8c81200827cad0000c483f00807d3300bdc4803003a184002e080388f03dce08006080023923481c800c08110c50000fc802a080038f0d07b880060804b1f0214bc804e080035b336f00800607bd5c0024080025106606c80140802db3032884800405fae40024208a64000e0806d4f015f388040080075504c848802c025840001c080028709a6c88036080006b02e0bc8078088dc8b0000cc805a,
  0x800df30020e4802802718c0030080a5a7000cb480740800a6f00502c801208064db002ab8804801e0e80006080244300409c808ea19b500020082913d000290808a01996c022e302d20006c6b66c80010039e58000e0832c8100041c80160844a470001e080a201dc1c001e0805c750029a0806c08007610052f8800c08036050021f080380801645044800800689b63c002808009235d180c805a08001070189f08074080091d02870882ee0804e67009a2480be39e31000de08055fd00677482b80801421096684800c08664ed00003c800e080e94b002090801805ad60002e08009a3047c94804e427b180002080146f2d50a4801e080302900adf8800408005c91616a0800c080154902947880080800e5906be48801009bd18006e122b940054042b14016c672b9402360800305338870801608201a1000294806816129400240d3004002a9497c8001e311ef40070,
  0x89f844001a36f050001c3c2c2800260800a75604e7480041bcd5c001a0800dc9107e3080161c9cd40008080163d00b84c803440cd34006c039a44004ac06500011e084a5090003fc81080804091005c34810202f4f0001a4a2fb4049e80674000220801d350567cc800808018ad000934800a08001d345a2d88008080bde300057880ee080a105000f6c80f208a06a5000028808a085c5ab00029c81142e7cd400220800dab00b7d8800c0800b7b004a10803608012b501fa4c8036090fa23000018804a0800653093a3c80660394e8000a1c6d6400325d934000940800c111da528802a0800a8b097f448158080040f00cb9c801008001991c61ac801208008ad007b3080d40803cf7001fe880120a144c00100800e9b00fb1c803c10df04002c03a33c0024080148d001c3c8022cc35b800960b10b400420805245000df880480802d610038b881b00800ec301e3d88512,
  0x13656c005a0800f250033608042526674003e0801f670139a0803c05d118001608045d9000894801808006f702769c800e21c010001613c404006208003a90715008010080049d0a1760802a6576240008080bf5f0001c4800408005a7799d7c801a086ea95000040811a027c0401b00841c4d00005c857a08036370014588026080dc270002d4808208009a30ac24880a801b4680080080144d01e838802a2b7a6400be08034190489188014596320004e08053ef00137c800a552db0001808002e3cb7840803822ed700024080335b00f6c8801c4c287000b62aa6b4005808007730eb494804201f530002008000c5080011901bc11000408007bb01b67880240637e0009015f000039e3784e4004e08015b505cab880cc08006a311ef1081fc0800c8904bca88248029d58006030bb28005e8a36b4000608000890f9d8080da028c34003c08059e302e13c8028,
  0x80510700ff3c8186080019100d09880c608010bb0fa04480fc01a4b40078c936b400204abebc005a07e320001c080033dc8ed58802c08060df006070801e21241c001e080161b0017f8806c055cc0001e08027a700dd0c80100812b3f0025d4801a0802d890044b0838e08005111ea28481b202ced0002a539b0c003a9825480108080336701a9e88026080026900c2ec80220800eb70015788056080055114cc74801820035c00d20454d802f208000df67c6748024aa796c0050a5dd44003a08176b30017b8802a08005290413dc80140801e8f0cd60c800608000670800283032c8100340801e07112c088038080bdd1007538802e0c108c002608144e9000400800c080c3a70006f8801808145cf00177880ae89f20c002a0805aa100ccb8801008010f3006c4880121b933c002a43bed0002c9db7e8007808005cf00e578833008009fd089f08800a0800209031efc801403988c007c,
  0x80085103e2e4800c13861c004c05a5dc005c0937a5500001c802a08003ad313598800a04d3040024af7634004e0800d01021a8080140e58b8021613a33c00b405212402a65706e804da2db834001c0804a8f0016bc80369f6a200014080114700326880040800611ac9e908038080353b00ab80807c08245800023a1a740028080f40d000294802c08024bb00388c803a080011508002c5032c89000c0eab100006485364002a080007f08000c5042931002408000df08006b90127f90014505b8000400800f4d17df00800c2884680062019954001c0801949000b04804e02745000187ba9e0004408070c7001fb880460e2b6c0018080024103cdec809c9859a4002a0800fa3005670802a48641400b00801f970444448406080006d2717d0802c080285101016880be8b61ac0042041c58004e08001250bff9480202ac9d4000a08ba88005a,
  0x8000a308002650ff321004603aaac00629259d0001002169000127bfd14003808056d500afcc8054058d84003c0804b5903d3dc833408000df08001b10f000d004207dd90042e08131e700082480a208002a50084d08130080011b14c550800e048adc0036030c580028049ab8006c0807a4b0032a080680800e17011890802204a9f4005a733128004208018ad0045b4803c08001d3652314802403096c0008097064007e0802dc5001678801e0d036400302907140016033b4000b0080177707ac6080960825631000ba4837c02e35c00e60807c810102b0801008000b303fbd0814008134ef000e90804c08000a71290d88180685428016e0805227004c8c803c080042583196c802c0800e4b09af3c801808169ff0000c480480805597001dbc81263002800028080006708001a50543f1000c08000ad0603d8802c080091d005cc08022d0e80400680868f4100002c802804929c0014,
  0x80013300d6608034081248b0002b881ac0821e930000a080ca40a28c040842582c0006082d2a7000870800e080124741e64c8010080438b0025bc801201f8f000ae60e9940020080006d02324c803008084e300b4a480280835b310002648024082943b00006c80060804273019e30806e08011c301a5b4804e08000e5096d288010080262702fa188060080686900a518804e08054910243b481c2195a08001408003f5007970807608001330800577021e1d002c0d34ec00060e6b40000408fce800742425700054b7f8f800a8187e9803dc0801f0100f960804a1557f40024080d94f0008848022081300032608000c74714f48004982e3c004a01a618002a0a0e2fb0000148012137660001608001c100ecf480d4080032b1c81848046057240003c1992a8005a07653c00420804c5501dbb0803608005950188dc802a080fd670007508012042ffc002011d7cc0006,
  0xccda0001808000f1015dd080220cc00c00b406b0ac00f6028c9800fe5ed084006a141c18004a08009ad0398bc806c08005ab2d6004805e0801a350a49a0848e08ee0400120877d1f000160800408003df12ae18801218000050800053b8bc9d000e0e651800181170e8000c6bedb00028233e80005c05f12803040cce40001808a7b0f0000308036080024105589c802001b1b40054045494005e08001371a3580801a0557d40048082895d00071c80d008001eb0710048048434f7c03de30e67000200b88b00042223c940006061700001801e5b0002809a980004a0b18cc0028080c28900062480bc080023301363c801c080050900bd84807acf2f38003401b69000024945dc001e694f30006008156f5000370808e323f7c006c0804f49011274800207a8d802d609cb540066,
  0x80c51b0002488006080064d00ee0c80120a50c8100000880184fa54800100827ee90001f8804a08efabb00002c802a08067c101cc108046080017f080019900f1150018091aac0002249190009a0815b5700123c80080a05440024d7dab40096080029508006fb007889027c080018d289000827c4a6ac8010802975801c80803bd7000c588246d277cc00160800a7f08d87080140416080004080d5fb004080800c2135b800184a03b8001208061cd00377480122be030002a08000a78feb548032020ae8004ca8b160001e8c1e1c005c1e706c001c0806ef3000d74801e0800427053298800e080213500082c80b2080015d0800161013039002a0803e0f022f8c8062080048b727d60825206fac400a60804d5101a4f080481d0be0005640a21c006a0c7020002c0a4b395000008808208041ef00045c819208000ef0800233034261005008005110a25808064080004f264fa8802a080649f009d2c8002,
  0xb0ba8b00000880240802db501c820803408024fb0011588032144b8c0018080c3c700924481001ecbac00860b06bbd00000880a008003732a23e88062080079f0a9d9c803a6730e00080087e8930000e080100822237000180806008041210362408072080215f000d2c80320671f80054080069d05bc30802a01dd9400c027c0c4004e0438a0005e08018fd0107c480080800bfb024bec8052033e700038085930f00028080f02a1ca000be08021730006cc80320803a670382c08040080ae67000540802608002950136ac802408013d5000d9c80720800c2f7ce3c8804e08030fb0010f4801c019a7c00922b295002a40802c390008e880180828cbb0003a884980801ca501d35880200cd8b800420d94e4006608000df01b148803a0802239005544800c080088300dd04800208057770015e880100852edf0000a8807408272c5000100800608015c10b908c808e088dba1000048804e0812247000294803004092c0182,
  0x800f5b00341880300364e8000408b5f00074028ca8004008042910012788024080165500636080b408013af0070f8800c1bc36000200800251012260803cb31d78002e080470f0249b48072080039700e1a8807808000e908004d50104b9004e12f1a40060032c0400180800853101e14801e08005cb00261080300a857000b4130d58001808009711258c8801e75363c001e081444f001b0080320828ec50000ac80a6080009d06c1b0805a327d8c00623e661800040806371002f7080200808ad70096d0803c0804d5903fd58810c0800565990f0083de080069d00a67480d8033e4c043208001851e65d0800208171f5000124801e01a7d0001e08bc76500007480060800515183d78810c513210001e0800b934a2e0c802401a484004208009770153d88008084e5f9000038801e03f0bc001e081a16b000d0080060808909004634800408be2400568d3ac0002408167110018388048,
  0x5938c008e3bd37800a429fd20006a02ee3c00c60800dd30c78c082180429d0000aab80340032247a780006080149f2f3a6480360750a0007625949400f808016e500968c8064d5ac14009e5b69c00064064d5801da08023ef01aba4810208005c928c440814c080d4e30008a881480800335023c58802c2ac940007e080028108004b100c79d004608000e5d02ac880c072010800620808f83000d8480120801b910be030802208017630cdb848024080492b0317c480060801537001f088068080031d00c628801e08008210d43fc80060801c8b000d608006080431f019834808e03df9800740803d7b0159b0805e0d191c00e608004190082b88042080068520a05c80460801bd90caed8805008000ad0199188474cca4f000fa0a32cc012206c6c8006408efb0003e03ab4c00580800fd3331e0c805a03ea90001e74328c00060c63480008,
  0x1c9a34004e080147500c198813808040a30021d880261154cc00d6080483d00f75080320f7c1c00100800823045024800e080384b01b5f0802e35b254002a08026150018c080d80a5f9000f23d2df400044966ec000e06435800065375e4007209ca783000008802e0800503057aec8032080217d000bc8802223682c007e0807a2d00a45880fe92cddc00ae08e71f900004085d408000d308f478c0440a7db00016b4c6b4000804e49c0064080031308003d700e9950006080a987000c00803c0800dc7001188801e688a4c012e08021e501865080720a2784000a0809b2f001758802c080438b000ca080160803d750008ac80141665340022324b88004e080025908002ab011a3d00c608001cf08001f30961e101da1d799c004a080014b037e2880c00ccd5800120801dd70ec834809a054b40006e0800aa9072824804c4b1794005c0800e4b017c1480ac22140c01dc,
  0x63189c0012080a855001f8080060808d400420e86b0001a080139300dfac800c0802a6b0007cc80100b823c000c561d8c002a0860a6f000048802a080100f0065c4801408036b9000614804608011c30018908008372500005218e18400ae08000ad08002690beb0100fc0801e2f00232881160800059170884809a08000c5080010d0170290294109080002a496674037a0aa1f81000008813e25f6cc000a026658003c0804b8500063080244b3c4801140871dc50000c080500801d35001f6080d808004a3015a908004948828001a0dfb4c00305fd44c000a0806b570023408018085a84700009080080801f0d0d2c80802212804c002c0801ab900e24c804c080006d060174801a0800e5d025f58813004f488008c027fa00292081135900473482600857fe50000dc80040db1d400900bb4c4001a0800d2b00202080ba0832c630001cc801e0802f450426d0807699ac740018,
  0x67520007013b9c0009e080006102ff6c803c0801c13001d74817e08067cd01bcf0808008001cf02873080b2080092f14112c80ba1b2c58002c2dfda001140a8968002e087029d00003c801e037aa0002608ac54700004c8024019aa4002e0801a6b1f9b90803cd7bf6800a2080002b08001370677ad010415493c008405faac00040c05c403740273c40102080153713a6f0810664b17402763c7638008c080427d024f20802e05aa5c004a35e810007e080bb4f000134801e01af3800400800ed5007f68803c068ac00020080063d2f3d80800a289f44001803135c000608002512f68508054440e98007a0803eb90011bc802224ad700068065d800064081600f000678817c080e7490001c0818a0e6bd4008008548a500026c81f20a6ba4b00000882a0088a56f0000c882c4080068357f400802408c54a1000038800601b5e40004,
  0x769a00010077040007402be98001025d7a8003064a9b8002a08005ad55adfc809008001e70280d48018080dd150006fc805a08001f36d5000809c080044f08006f1003889001e0801da5003ccc80380812ff50037dc80160800059080006756cb51001e08ccdc000c0834c5d000054802608022e50038b080a005ab70001e02418c001e2ad7b8003c0812d0d0001208008c428900052089e74f000024802a067d8800a81cc21800240804c73006480800e9d7c14009401fbe4001e08000bf080016716170100180803941015990829c0ab3f80294080ceb70005b0800612284c002802622c00780821f65000d44800c0806d390059c48078080031d2b9044808c08000fb08001f703eddd00ea5a9d9002e805a920010e080c4370002d48016080091d008d1880480a0ea8000c0800bf500c0f0803c03fdf80006080739f000564802a0544080048031848003c0800175225a508038,
  0x1d3f0800a20805903016324801e10ff580024943ff0003c0a34180004086418900003080260801a5100215c800c12d1b4007018273c003608008f5daa900802002b34000340805a0d0009488066d0b05400424220e8003008000293c1ed8823c080ff0d0043d0804615381c002a080a9430033308056080913300564480dc07d21400020800e7d004da8803035429800404d026801d40801c2b1b57608050184ac00018082a80b0000b080360801db7082a9c8046086987b000048801804e7f800080809c4d00d318801e125854000a08013691884188044080d369000580801803a15002f4080ba0700090883c008004fd0164c8802a080051502d7e480480805053001424803414d54c006802e1ec005e0800c5f0028b080600b0bb0005a080165506743480a2068da800300800425004fc880240800c73584970803c080bc6f000948801a0800185026ffc8192,
  0x8146b9000538803ca1d3700190080062f19daf0808c080c2ff0006c8800c0ef1a000220800b2d0149ac806063674402000800c91578e7c80340801efd001df4803608549410000d88014083e5d30002208010025b0000380805bfd000410810206c94c00543636bc0390ad557400280800bc34b91a4801e08013913a4cb880b0080501b01358880220830c8300009c80260bfe8800c40809400018080177b00621080060805cbf01a7248014a11064006a080014b0220c8801a081792900175c801c01c26c00c002ad140174739e6c0008d506ec012408003732bbc6c80440ba43c01060800ef909586881dc0802051000f108052080019101d2a4800e01add0003001a4b0006c0800bf50e873880700656880032559a0c0052136950001a01fa2c033408007d3013b3c80e608026ef063ad8803a080080f3ba03c802a08002f5123900803e40e35c00c6,
  0xb362d40020790e14003a082ebd90009f0806e170e84002a2a2f60001e080058f03fc1480340fe514007e080d387005940801a081992700043480e402f7040078080222b057c5c801c1584840288080008b080018d03764500d425c13c02f2059e800030082aaa9000120800645ce940032084f5a30002b0805e0800d3f00569480620800b6f001a90805850f88000742db7f8006c080364f0038c0800a087b2f300009c803850758c006a0800043080009704f609000e07b86c00240802d1d02a7b4806c02c5f400480e4b84004e01de00000a080143300117c806e08078970006d08190083d09d000450816a08000e308003ad03527d0082074c580312080332b033c0c801e2ba3b8000808086cf006ef8802208000bf01e33c80320800d4f001d008006416a1c00f008040a30093f4800c15c91c000c41e604004e06ebb8000468a6c000060379ec0026,
  0x5a23800280866f430000d8800821f428004208151c300050c800a1051e000f208007ed09f52480dc019794026c0805aa300907482643d57c4009c09d18c0384083a80700007c80340800125053c64804a1774a8000a08d90c0012ae0f90002408000d3019c98802a080042701629c800e084d6f30001a8807e0df44400160826f210003908006080cf5f0002dc801e0804e0b03268880660809d5b00210c808644ce70006008341950000508034036cd80032080006b04b454800a45be50007e67ea2c0326080986b00eeb882160805cf900136482aa0800a8120f7d8801e05157c003060e364009208013bb00428880280800649003d088030082306b000138801a08001cf053f44800c080015b30418480580800265010dac802470d91c000e080006d029d28805408004eb08497080060801f1b015f5c800a0802047024f3080380804d9b00f680802408734270001b880040800d1f861db08036,
  0x80065b6e3610803c08002cf62077880300803cf7000cd8801a02ec0400228fc3a0002a12d554008a01f5a80060080004708001cd08e8a9006c0f91e0006008038e30006608042034d0400263db6d00046080b9d1008334813e080179f01222882ba028db40006060ff800a84977c8010008063410201788006080585b0016d4807803fa140038080215f011044805a02a14800ca08047e1007d7c8458a3fd8c000655c91800184565d800e208029d701395c806e0817711001b08800408113ab0030f0801a0800ac136ce14802808327eb00030c802a2330b800d840c99801a6080055d003c148004153c9c001e01da48006008017cb03dab880484d9a780020236cf800181a3068002a24cfac0048145cb400640800f4700171c80ce0c00700046080031d0860ac800cc63b1c003c05049c000c09e85c0002,
  0x1efe4002a08003c7107ac080080297b0000a0e38a4002a35f4a8004a08008ad001a5c80600801b7f00599c801e0800283007508800a080561701755c803008003b30684b480720800071080021d04c92100140817275000128802a080562f00442c801204a440001c08000b5039378800c05d51000083129a000540807fc300071880040372900014080044f02b208801602a77400300806c83005bd4800c5a33cc00143261bc00163657300002c65144006a0804b3102aa088002a44eb400ac0800223026cc4801a08000fb223e68833c08000530537d081d8080006b9a6500813a08006ad00d40c80d2080d53500029880180801fd3000b98805e592a1c0020080148d0013cc806c081dc0b0002ec801018f0b4004a30c010001004e5100002cf18a4001c325644001a128f20013e01bb1401ce17e5c8001e080fd9700118c801c0803ab706bd848012,
  0x801e9502aeb48034080051b0164c4801e0802ff901c57880bc12ae10003408d2c37000048800e020eb402b808095e9008e24818c0961f4004608209750007f8800e1853cc0024080138702ec34801681bb38002a058f2c00ae0803217000f4880900804c6702071880380803c5b001378802a3634f4003c08004eb00e8e480b808002ab0751bc8024022f7400f808077a700226487020803ff10069108048080127d000ee08010174e400054080038b0d645880a401dad0005a0803d750007dc801001c5540030080f8d100033c805c0801eef0067dc80044164e400200801c090c4e8c803408002a5a26e64801e080dbf7000468803c1b4c8000080347b0001c080296f0169f880ba0ba06c001402c774004216c628003408000654f14f080482434e00012080085911cc1c8048081e0310001448096190d40000823aa70007808012c10020c088c808023ad01d3d0804e,
  0x3778f801380804dcf00601880f80ac16f500000882d60803373000464809c08072e3000e9c8234080122900466c80e408007ed002c84808808026cb000bac8006080033508d94880261f6b7c001014b38c00965fe8c0007a5fb874002a02cf1800d808001df08003d101dcc900100ffa68004a08138230031e480162089380002029f3c002808000e5022d64802a0801a690042c0806008000499dad0080540800e95003f188030080052f0893e882f60800ceb007f1c812450285401c81dc91c016408046cf0006bc813204d0a801d808017950037f880bc080132d0975e080180803979037b70803c05006800180801727005d08801052e288002c045fd000160db27c00260bfd0800160691a40030729a2c00180887dc00620800649087b6880dc0804e1901d2e0804e6b8d04003e0879d2d00002880cacc264c027e33d2b800160800f4d0862d48050,
  0x1dc07c003e1a216800649e3bb0009606f3e40074028dbc002a080275504eae880540800c610cc0a080460800e7d02c07c808a08001af03e280808408000c10800283020959001a0801021004f248012080020b06a460805410b08800a208247d3000674806c04525c00940800337008cdc8258180000b396c3c83ecca2ddc0004c1865400209d583c001208000b3022dc0805e34e06c000c8d4a7c00260800907006f20810c0800d210234d881040800c0709b0008012080007136f5e4805e0800053080005919f4a10002433bd4001e02ede00012138fec002401a674001008003f1003e0480140813c150001fc80d608005f30220808018046d1000f60800ae7003a14802a0496b000306a7a300032399884003c08e818f000034801808006d3143f9c80060803541000568800408002b3009870801208000fba5b5a48068080099b2eb7cc8040080083300f27c800e080025103e900804c,
  0x1dc19400720aa01800b4080080547daa080ae06b20c0004080199700faa4810403680c000627239800661158640034080131904017c8066180000bb2e4f880260811fc9000164804208020e30010a8805204fe0c005408400e1000054805405202c00b6080017f00980880dc0b2200010e09c2ac02828200e002dc0801edd0077288012080018d06db9c803e023698003008001f70800425012179002a1c0f9c007c7c661400aa0804b65008c18805a080020921bbac8082028ef0007a08098f500cddc80840bdf05b000004801c08001df01f194803206993800960c6ee40022080031d11d018803008156250004c880082790e8001c080004916c6e080602092e0000e0801ae3001b8c82e6080007102fd7882d0d75758017408a2ee10000908048aecf60000ebf94ac00069d1f38005e08000e591e0e4804a900b98002408001910137208016,
  0x549c0000c0241c8002404f260003c08653d50000a880cebbb22c00b80802e3f017334848e04244000ba080fd31000f8c800a080058102e7e8809608001750124448012031d2800860fbf2400060803079000d30802a0803bc30007e4804608020ff00e7908026095ddc00100199d4008c08002a5379e8c80d84d3974004608000df017070806c85b8e8000c0800bb702f94080660802e03013d7c802a3c3960000e129e8403eec638e804320800ae5b288ac801403b1ec0006084dbc3000110807e0800265041104810602494800086b67c8003a080ac610001ec8024083524300009c801216bc480002049324000403dc7400200802d4900f6048022ac6c980008080085d00a9a880a882674800acd31250001e03cf9c00480845c40270083e8a900054c818821109c0030081a0a10000a4801e08175810017a88066,
  0xc3378c000e227bf000887df820000c08031db002bc8807e080563300066c802a081331f000168803208005d110d7f4804008005d50640ec80420db8d0011006d370002e0b5a6400140800b1b11bc2480040630fc0050080654b001574803c9d6c240012a35ae801e4a913a001ca0804d8300865c8016080c9d90006608030080006517e140805a0f4f140044077524004806685400280811ec90000fc81dc664a3c01fe03ded001b00896f1d000050805a0800713002ecc800a08001eb0156a8803c0803c430071708084080015b01e5b8802053a448003008002a516e988801008321370000a880145beca00022c27b7c001e1016a0002a0805d3d01c524802c0c68f0100000481321d1e9002165e852c0078080e2af00082c801808a404001c083139d00021c805a0af8480054636510008a0800ac1042dd4801206d4e8003c,
  0x505580024364a30007004f470008c0801e2b004ad8805209a5e400140800985168a04800a140418003066c0d8003e080334101c54c801c0d104c00260800a3d18b9f880420805671005f6c801208002bd1b8dd08052080017b010b9c80e60435a0030c0fcf88052e08001bb08006d900814d0058080002b080041913b63d003c08028d9001f5c801808008710fbfac801474ef24002e1460100068bfe24000340341b8002c081a30f00038080ac108858000208002938b70e4801c04626c001808008ad00216c80260800b4700cd10805808013f30030c080120807a11009084803e0800409009ce08064054b28005002a878004608006cd372774801e0802e2500ad70808a4014840056019e70002e0800eb70029f4807a6e2960004613695c000608019330009188092081c06d0001c4812608012bf003148866c080119b03260080101831e0000ed8eef4001c,
  0x849a6800720894adb000024801208843dd000120802a08134ef0002c4828e087a9e7000030803608005652d9f3c80fc082b22500009c83381bb57c002456c6a4001e0805d9500027880104bca0800b408220df000e1080080801433033380806a081ad05000e1c805407cf4400189b307c00381aba24007e080016f080051501aa99006a0800dc90b796c800801b8d4002a1c561000040802fed00cf7880561c438c00b208012410f2c58800c1b21000048080098f008490801a08009fd0208ac80160d28700014623f68002a0854f550000ec803021e404001e080008306344880be5137a4045608158050004b0832c15c9b8000a32253c0026afa258001c08010a50011a0800608029e30058748086102608002a08038dd0005b4801e0761d8004e661424001808101ab0003ec80120801d63001a688016080028700824480063564f001d64ab5340036,
  0x80005908001c104141900441f09300082080038f08003df0080c50020294a0c00ee2a2eb002e2080003b080007146b2ad002cd232fc0028458c04006e0819643000268801236368c0106080075186095880062c8b0c00140dc67c000c084d61700011c80f6298a2000c0337de00192a82b4c00840800e0960127c800408001c101c3ec800c08019ed080304805484b9dc01fe08088eb00c9f0800685500c0008080023300da74803c15e284002e0808461002b80800679926c000e0800e7d066358806c0806d0d002180806008030df0766c0830405d9a8011608037ab03332c80460cc00000480f357000261e9aac003601f5280034080010708002cf072cf1003c06823800d202b1640056193e58011852e6a80050080076d2378c880a80804b4300f4a8804c79c3b00014608458017a080146b018584813801b3a4001e084c5970000588010,
  0xbea4400340800ce500132c801e019818006e080065505975c803c14ee44031c01de5c00c00807f630030e480420800eb7001758803e01ed0c0064080098f0079a4800cc451140026080040729d74080660800f17016f0c8178065c7c03660809665000228809008077e9000d08802a02364c004a0808ba30001f0801e5ce93400240856f6500013c8006072e20001e0809d2d000a64800cda029c0028080032b346d9480380257d40078084fbd100004c8054c12e6c000a08006f701f5608062084db4000408003cb0532d480e6080116900b3f880ae082d15d00007c80a2bf4d48010c08019450076508498082d32b000a2080ba0800d3d0017ac80120a9968003e1207dc0004080181d0176348008080028708003730064e50016a5a3f800780804903003798800608002570241bc8026080d82b0001c0802a080611300c10c800c035eb4000c44ccb4001e080118d001a008064,
  0x802b2701bee48006035450001002cb5000021a8b74005208000470bed8880720aba66300000c800c08001f719b48c8036080224b001320801a7d954c0022080041b02e6988042994b84001208003f100d80080fe0817f8300059c821c0e224c00d001fa7c004a13194800460801b2306c8c48006081205b002d00806c0853cc5000318805608014e7000afc801c0383f4009c86b9d4001803222c00420800bf505fd18804a082c5d500019c807008007570b2adc802c0833c4700005c852e037c100042080058f04af7480040804bdf00c144801a080095913df30803c081d86d0006688028080003d08000a74ed069002026fca8000a0806ee301356c80300f7ecc000c027e9400060801d7d002190802c539278003008c801d000028806c08002e30254c080100803a87035d608024082274b0007f8802008b72950000388034082c999000ab080e00801381012eb080a207b944000a08000c764efd8803e,
  0x9897c000208021a100c388801008007d30076088018080118d0019388060600fa8000e2c3a640046057f00005008000d3080028d010de1003a0800e7501cc14801e534990003615b7e4007e080006d113e38804e357354009205d398006a08009ef01e99c8120080127900449483f2081bb0001077ff70040408032290023f8804c0805c870222f0800c08006ad0c5e6880140203f0000a080028101c14c803c079e3c011609ecc05000008802808006c5d3e3d8800208016bd000b2c801c3fce1c00020803835021098802aa453fc004c0800c1108a654800e080b8c7000740801c084f2cd000258803210a7ac002a52277000a008007b592fbb080480800cf70145808050080095584c76081bc01f46801c608063b300ffcc8062080326b000ed8811a080020b014b4c846609abaef00001880b4080013308002a5012031000e08027c5020dac804e08022db002468802208009ad0192848024040f740008,
  0x806ef9000a1080ee0807d1d0004ec80620801ad709695080182ba260001208058ff0031c480520c8658000c080002508005d50c3c0100140800acf00392880e403263000122e55cc009a0677e800a83dfa580164081293b00266085a4d17af8000601a76c007208242e90006488014082983f0004408010080015b020be080140814dbf0000b8802a08e954003a09acb0000602f0ac00360800cf10b18888018080002b0ccb5880300823a2f00007880325c6da4003408f1f73000024800808020ed002ddc801c179e74001ab90de000280801eef001110800608038e3014c94805a080b5ab0002d080720800761001fd48036080042d00408080e0171340000c080a3e500177880240800175080032b02de61001c629a7803803a8d18013206d84404ec080201d00394480403dafdc000e6b3470002408011ab03da9880420b16d40022080191b009cc08008080632f002d10803a,
  0x7f2240098049864002a0600c8005409e7100528080219700f6a08244059868000608005950f5a6c804208072d9017fe88002c482e4002a080099ba7f6b0800a21b8d400320800bfb003128807814d3280006718b9400309a7854004c08318b3000114804208002830069008012080258d031fd4800e080049d23ca408034458b68007e6c56c4003ec4e6a0003cb4a418000a0805b4b00042c8012080008908001cd040bf1002c080c7d500362880ba08031d5000adc807c085209f0002f4817c172a8402b640d088002c0803e110022d0800609c19c005a0805ebb01c510802a0815ba100107c80ca08018d104be28800c080cfef004590813a08033d300185c81962375700024080067f02adc880b6080033b01405c80100800bb7001b54801e08001bb00b940802c080042d072d88807012c0a80006033d74015201db58000c07a6c0001c3ac128002c,
  0x4452180024c1bb1000c808004cf417d6080240825493000e0880940809b170094b080060a1d840002080031d11f8a080040805da30051d8804203b9ac005a0376e0002009a8a00094846318003c209b8000260802c4100237480460800f5300109880d808000c70bfef88018080035500a0f88020080006d08002090de9b9002808006cd002418802645f23c00188a392c00760851f490000f0803039d590029a080b2c7000fe4801a08b178003a2cdec4000e02115800583b125800121a32ec05b8080061700b6c480620c175000183ae6400024408ff80022085dd010001bc802c4e3db4001606eeb0000e0288f4008808000c513b56480f2080141b0342a08012038f2c00120802af1040f48801008cfa1900001880240812c2f000a50801e07adb4004a0806c67018e60801801bf100004082b1a500031880a891b5b8001e,
  0x8140f30015548014044d7c0016a5952800aa0800b570029248012080308500866080b42e727800c008006bb0030c8802e080a85f004c44800e08128a500074080061734bc00be080c8d5000138823c0607c002563ed0cc018608063eb00d06880b008015bb003518810c089a525000030801208002f90071ac8030773cdc00fc080114501b51c801e058278001e080023366510c805c08026dd02a9bc801e08151b50004a8803c09313810000108058080010728c080803c1a4348001e0a3aac003c080010d03aee4802a0803ba500060080140949b8006015c508003c03bfe000700506400062080d891004424800c08001c1009074808a0802c69004ed08004080017b054f1885a2037c6400f408000c1044e5c80180801c2b0064a480804168240096080001d2b3cc08030080c31700076080060863d400820800067156090801e08067190019a4801e080a8c70014b880243a7910000c,
  0x36a2c005408007798e00ec8092086b3650001488010080443f004248800608002870d61dc804e080006b055a40811a080cd810003fc80c6080038f0114008180b54d0001fe0a9449100000c810a080006708000710be7b1427008000b3b043d081aa08063670039ac80fa0800acf373848800608047b10004bc80320a54e800420800be9061814801e093b48001608762c500018c803208f25b1000038801e2aee0c000c0800425060cdc80068a3d88002a12460400a0652794008403bea4004209b3e8000c85cd100038136900008e0800061076d7c8050094fac00640218f4003608107a5000330836c46435804bc0b51400032086181f00002c8046184710000608064ab000eac801a23beb000069a2964001c01aa9c000e04ff3000340800a6714851880aa1d27a40060468bec002a171220000c33a59800240801afb209900800a,
  0x80003d04db2080a208001df007d0480060870367000030801a0800c610043dc80060802047002210801c0bda98006686658c000c08004a900801c8002084c9a3000070801802d08000040801bf709985880300470b80086080ff7f00047c804616ed80007e080df330001a4806608199ff000108809204fb940010142794002c15572c005a080015d03417880400ba7f800f850345802a047618805dc0852a1100010080480803a03000cb0801008003d700c9908012611c7c00064186e0002401e7f8001806bec80012d164e400120801bef1870e080080333d00010084b743000030801402a068005a08004eb3d6f048028080b1bf00033c811c08016090524248016080340f056220802001e6a0000c027e68001002875800c60a74ae900000c801408029470008b48052080003b04b69080a211b35c0002319fa80058082b4410005588042,
  0x8000e9080038b02193100660804897047cf480081f6544004808000df08000e303e78d01200800db7099c648052080159707ef6080a8474ff0001e08000ef08a534806e8cfa2800a0080298f017868832a08430b100012c800e02f1b800129b2f540028080611b000624811496d02c00ba0e1fd803424a7a440014080060d0057f480d208048b90012b8800a02340c004a080187f006500806008001510d9f4080a6145d94001a080b7c1001cc0801c101478003c0800de73633308050961ff000d808018eb005ec0804c080008308001b701ba09000e083a15700009480102dc51c00120800e71002da8800e96b59400945d05340020055cfc007e0805077018368802a08000492e285480960800c252ef5b880580807ea700910880a40801db3004a3080641c8a3801520ac06c007601c06800600801645009438818e58dbfc01fe0800a210021a0826808005a7002e50809803926000a0,
  0x8041ab000de0805a0622d4004a17d598000a08f5bc001e080052902179880b40800067032ee0802c6b4728002ebc651400180800943003744808a931db800185c2818001205435400240802e1f00717c821c0404f400d4080051b00d4bc8316080397900a140818e08005bf008e6480040800dfd0152c4803c0853ec0032beebc0002a08028ed0370248046080010f22a5e08018080011513c7d0802cc7b358005a0803c6b006b5c800a080009702fa908050081c26d0001f0802e0800c892cc5bc813208041f3001f508038321f40000c100d0801140a9d0001780800b9906183082de063c6400820802ddf02ae7080027125640054030c3403c0080747b00082c80041473e4001408011c30042dc800a7004a0002008b44750000a08028080024b01c2f080480800061802a408012039e7c0014080028744311c80460c08280018be8b280024,
  0x4d438021c0800175057400807e0be81403122388e000de08014e7020dd4802e73e708002c87185000340815a69002988801e08043a901a64c80c808062d7002944808801cd0400200e5a44001608002a100b940800606eb2c00541cd604006c1de43400060418c800860d3c54003c080253d0e353c80e817079c00140a366c00240499e400280bc7b4006608068590026b8800c036a5000120801a0300ee44800c0802e2d08e0ec830204ad700654082f07d0008d88006080276b00484480460802ba900087080080800853019ae08004080044902c95880744c50d000100800445b868f080360655d4002c0623b40024080125f000fa4807c0800a310037a48012080022d01cf9880080816c0f001aa88016085ad0d0000b4800234c9a800ac15baf00008039ac000100800977bac5a080180806ebf007b90801a124924002e,
  0x80653f01a4a8800c028050002c9abef8001e0b594c00940a3a28900000c8020034ffc009a08000534fbc008018080009d085ad0806c083e51300025881201c39f8007408003fb02603080ea080183701261c803c0887c2300014c800604fa68001e0800a1f05d02c8012037888000c0571000046080121f029db480800752bc006495502c040e08190f7000e1081b81914a000360800493013f94804e0807603005a88802827e628006e09b2b0300001c80120800b5d072d58807cd2b9700060140550001408007790068388022080454903fabc80bc080742d008c6c801e080229100a97080060295b4006608002f50ed6e8800a0800f434b533480300832dfb00054c80b0429c5c0012153be0003401d0b8003c0939c0001a1efe9c0004080006d0558e48044080b5990002a480b2080a321000ca880080a3bc80006088240500002c80121ae9280150,
  0xce258021c080059300742081aa080029319aa74807e0806241001790804608002dd10542c8008080ea4d0002a4801208036d10023508028080004f080015d470f41003629f04c007e080f403000708801208007c90023948024080440b01e6fc801213d56800605450e8002408009ad065c4080380800fa31c2f5080400385b0001a140d3404c2080049312434880160805539002ea48062080ff850009c8805e049fec002408003b908004550059dd002008002c50054c480220671a00050744680001c081e2e300040880f8080333500da4880700c59e80030081d5030002588018080040700d3f8805a0802a1d000d2c8008080b663000b4480280a46c5f00000c807408d0740018080214f000b8481a22c73d801e208004e1061a74802a02f660019602e5cc047c01b08c0004108e4c001a0800eb701eb00800640c6dc001021915c000202ec900064080079d014088803208196ed00131c802e,
  0x889cef000040802e1f82f4000e06a378004c080003b0d6470806806bd20002e083728b0006cc8036080008908000fb02a1f9003c081fd77000660800808010bb021650801e18b074010c080013908008ef00db25000808003a1014f2480340a4a9c03b60801727020d288018151538003c535c30002208048790006fc803c080164503e7cc8006081fda5000af880a82aa518004e87d1c4006e080327500a5a0801e0d47ec006c080189b00100c801008000e3080010f00fbc5018608099530044a081fa0f995c002a13feb8009408020330022b08012560c64001e047cd0001a08018670a348c805408002830dcd3c80460800dd306421880140802681011d80806a0b123400120801e8f000b28802a080017f0e63dc802608513170002488010076de8005636253400ea075fe8023408008a552bee0830008438650000a08028080020904a1f08008080614b01348080280800043047eb0802a98a7740002,
  0x76a42c00121f586000180837b730000b0807801de400024080715d0002f880b403ba1000940802db500451880b631b2e4029208006fd01a988802401c71000141c017801360800a7f0257dc8030c2361c005604e4100096080103d004f348018080199703ba34802e080bfad0002888018038e98000679f164002a08000ef093be880300808e510014e8808603dd8c0102082f5c900075880ae0e1f1c03ca080044928fff8806808175e5000098802206f96c0006043608001e080089f2f679c800ccadf64001212dcb0023c173978020a04a69c003a08007cd07143080300803299000630802a08004bd013434801208000e3137988807408000c108007bb0190d1005a7ec6dc001c019f5c0024083f671000084800eaba4200070cd8540002412bda8009808015c100e3c880160844f150003cc81ac08d844014208315410000c08140,
  0x2b1e40000c0804325003c28804625e1bc003e080074f010ee080280800f954dfeb0800c08005c901cfc880360814b490000fc801a9e8e58003607bb440004472d1c002039aff400cc033154013608005990bc820819a02f9bc044208000a708000b51a7469004a0821c47000a24801c0ce964000e0802c410089c0803c03a948000a370164005a08035ef005d0080240801d69041118802a080151f000c8480d201ca400084080353b0049688198034368000208581f300005c80362fe6780096080511700031480420876080018080c9370058a8801e080064701b71c801002ace4004e08001510285c0810208000c103690c804e273360000e01d554008808003f1007a3480200a297c005e08140db0008b880c60800fd100b3dc8062080018d46188880484a7d1800600824f8500111882ca08000d306d514809449a5d4012c507e04000c08005e70057548014,
  0x2f0e50008c080026589f7c8800c08055fd00136080340363180020080029508002f50122390018629ba803de0806b050047d4813c080f83500117c8006397f38002a1eebbc004e87ab180096080d82b00021c804a0e4f58001c0dd16000bc0809f61002008800a01c5fc008040ed6400c0080006721706480820fb6d000620819903000214802808000c503de84802c0c2d4c0060080031318c1b480be28d7d8011c02a590001208000c10e46c48090b2aa0400760800061154080803008026ef0808e08002c6f0140070080289f07a1b480061b9f90001806a8000018080002b16f590805c08010930845f880a0bf2ae804081b89b803260833ffb000394804608040db05a990803e080066591e4348022080028d0ad1f0801e0813a5700261c8014080570b0013b480121c7d8800282708b800120461f400360c31380114082e1ff0001e08170,
  0x6c0d400052080854f00c99c80f208114eb00026882d0080013d012b48847a022c7c00228ac7e00018080122b010350803c0801ebb00a968801808005650038e8800873bec800ac0350a00008080001d08004690f7851002a3fa70c001601e390003008002d7011bb080c608c2bc001e08022a3000708806c0801021003690803c080288100274880180807edf0013988008080092b057418801608003d7011fc48006345960001a126304004c060c8400020801c4f02eab081b6080517901f05480be344658003008003f5273bb88072657684000c092544000e27be70002808001df012360805442e388006c0807cd50014a0801802ba1000060800d85024504803c0801bbf002e2c804408075b900200c8010084149500009c80960803e29050da882a8080cc590005988058042e88035c581660002408021950981b88016084d03b00003c8002081106b0017388028080083f0207a88024,
  0x801d7b0020a481e60801a050a2e3080ea8abc6c00b2069d98020c01ed400076d1502c000208009a307205080280813d57003000830c171978001e602ea40108080151115f3cc805ac48ac80066023b2c00142b85a4003c0814f210002e48034080474b01044c801a0803f3b05b46080828496fc00e008007cd00e1ac80060806ff5006070800425900800200847c6f0000e880360803481001ae480ba080061111c57881daab44a4038860d74c016a08017e11b791080c601c85c004c0396cc00360806bbd007140803208023e3007324805a0802923004a6881600802af100055880800b22b8000a0800f0d0017dc80260801f51027e98800408988000180803d9d0006f0802008067510005508064265ae8001e080c81d00828c80300a095c00240199a4000608003ad7b54a8801e08001990ebf1480140800a7b24106c80123d429000340805d3d0017e88014,
  0x80439301da088054080006508005d1026721000c0b1b2b3000008801e080d0c10009f4803a0800139064c9880740800d21096070802ec2c844001e0800b8d0038e88068080076d009e388084122500027039622003967357ac00e8080477d00f204800e0800d3d0015e8806608018b30015f48016380670004408002ef68913880040801bd90e3e80803c0802a6b04dda88056022394002208078e5000918802c0800c77035240802401dae8002e08006c50b30c48002456ce8028c0a5600003808002d70066d0801c0bf418000c080003d0981c08044080032b02027880048210d0007a0318f4002e0547e000180804061000630809220cc5400702696f4025402b14400820802c57000a80806008337db00024080600800269018600803c083c52f000348806208198170018648048612c2c000ab27fa0006209d4ec00480944e4005eab10b0007408005d523eb288066,
  0x800b3f078bac80901285ec003e0312b8002202dd440036080010102d138800e08000fb080071f012c05002e0800065429060801e0800869019224807a0800be9042e50810cd54c080312080091d00cc0c811619d4380114080029501fe20804c27b9b8005008017e9049898815c0807dad006190815008030b901bb308084086da53000028805408005c90773208006049a0c000c08002692b462c803a3df608000c08009f720b7d080320805e8b000b9c800ad98b58006606027c004408005d5d2b27c800a2ce5300008080020bc4c700800a08040bd010af480fc098a40f00000c854c08019fd0041f48108080503f0003e481b608151550005a0801e06444c000219baa0009609695a300002c803408013492c085c806e08010c1006c5080400800b930ef670802c5d779800300800905002a58802a1b14d4004c01b00c003808006490dc4e480184dab9c001e080727701399080660800dc9025abc804e,
  0xb024c001608004bd01cb008050080dc490003e080360598c4020e080017508003590229f9013201b6fc01b2027a30019608cf42500003c805c59c68c034eb7fc70000a1dc7b4002a08002d701bfa8806e05ecf400b4080065500c8148016080036d1276c880142b9550000a086382f00009c8024080025f0c8b8c802a08000c1059e208018081b0250001b0803608000e3662004800208005cb0044c08016082ae4b000084801e08716e90000d8802003f748008208000ad14e26c8068080050b01e8bc80ba080002f08004d508ffb101c80e27c005320771b40096088e0610000f0807a08031990004cc802812a68c00600e844c003604aac000d2c723b40002c94a980046cb7354004a169e3800b80800dc902914880240801f91018540801e077fdc0002080009d016d008046c439d400080800f4304768c80240f3b2c0054099c3400481c31e40040,
  0x9ec97004202965b0003e08002dd7a608480660d2da80048027028000609013c00540800b29868fb4800a08596f9000090800e08178ed00088c80cc08000a708000bf02c9e500060972500054023b4800300803401001a68805208002a101bffc803808196f70003bc803c080062b024a24800421e6f4006c080055d25a01c802602d7f0002408014cb002888802848022800c250f674003c080197900217c8052080004908000654e6499005408017cb15aa1080800801da7001330804202dc7c01f6080c1cd0003c082a2080103d065ffc803c08739bb00002c803a08751970000308008080098509c680805205dc6c00b6085751b0000b0802e0865cfb00021c8186080003508003b9104a790140085c7b9000028807808004c700d5e880341473300096428dcc00c808003c70129c4804e8e1a98009401f89000062040e4005a127830000808006bb049d608034080067f33c85880144726f00012,
  0x802a4f03273c80c8a73e54002e08000b31927808066080071311699482122df37004aa42e9d401660801b37003e108008080004f1c10608028082d6c10002d0802c4156280036080026b036b84802808013bb005cdc801a02f7f800040807ef10036c0801a0807c4900365c801001d8440036080001731e00080424ef3cc0030080015d01f3a480b4080033500ed3c809c137b5c00f6080906d00c9908014099278000a6ca6ec002a082b0c700060080020804cfd000de480280f13d4010483e32400886500f4002608047c3000ad8803c01e9d000b4086a9cf000038809a0800e950011648240d29d14020a045060000c8a5da8001a05fdf400160800c5b19a02880203e41e8000c080055d00295080463caecc006e1c8ff8001e0808ce9011b1c80be01a910000e0f3974001824a804006643ce28001c0806c350052208078,
  0x80015110a0b083a208016931277fc803a082068002608018b922e6ec80160806faf00108080800800eef01748080120805c4d001024802e08006fd273c00806c57bf28002410f5600024080ce51008238805608013c30e26e4800408008dd00582c800608007f703cca8807808030e505df48801e080edf500012c801e08000e508caf08014196e28007014f26800b032a358007c123930008a0c2754002c05b724002ed148b8005c1500b0058808032cf00058081aa0219ac00600cc254003c04171c000c0befc4001608004e100a7108078043d400026080510701cfc48186080024b08006fb006fc9004608000b5088b9c8030080032b23ace4801208004250079c880065e6194000e083a4c50000b080d6080031d0800745007765000c0826f0f000c9c8018080352d000ccc803e0807ced0184c0808402d14800ca036ec40062080b6db0001a080600988d53000020801008699b9000180808a,
  0x8006f118705c80120802bcd002310801a080119b195b6c80165fded0002c087f90100006880120800edb008d7480a204fc10004c0801c3d13d058800208024cb002674805a080052900e020811a66fa4c020408018c7000e248016034f980026080a44d0006048096033a4000160802a6d0371c48006275568002a08008050f8f34803206ce30003a08010910e16e480065850f0005a08001f7046b84806c080082907d7cc81700e8c4c014a08cfc950000508180c0de70008a1025740010045d8c00240802dd302ad4480064d19a8000c20e9b000d4081be6900008880103ca48800120825fbd0008c4802408005f3002694803002f94c00a20801b59009b58800e08086b3000fd4807201cda800ac08000a708000c501908100c802dbf000ee0800599015c24803c08050e3000dbc80300800a81781fa4801830aa4c0006080001108000612a8a01016aa8ef240096080371b00e2008228,
  0x808acd0009248026080177b00aa98813c0802fcf0011a0818c1150f800720808df700126c808c8428040108161074002a08023290039f88046027e3400200801229001744800a0800955002d48802a106f8c00e00818a5d001da48244080c27b0002ac8098803af401200303640196714e70003608002c508247c800204c5e000b408a55c900002880220800bf52cf01c8018cfa6bc008408002231a7f8480260777700064095298004a0815cb900028c824a08015170084c08042080059f6191348050080150b0017e4834804ba24003a08000a308000c10195d900120809bf900297c800803c304000608bfb97000088801008011fb0a69c882123c526c001c0805e750014c4803c07e80400142831fc002a1b5dc8008e080010d00e9f4800c06012c001e1916b80068080013d00c86880188d203800fa080f583000594826c08003710045d482b0087b46100003c80cc,
  0x80ad53008c2880a4043dc001d41c346801ce051dcc002408018130111d4800409657d500000c803c08096a100027c80240942b4027814446400e2032c28006808b32800240800287080064100e72101aa29297c003a080024b14b78880c608209cf000ec4801208033470121f8803e0802a9d01bbd48040020994008a03625802f032e9a8005a0949c40006080025902f288801c0857d330000c0801403d708002e0802c770043a4805408272c500015c80240801a6b001b3c8060080035900a97480c808003730a10a4805808016e501ca94801a7bb7880024080079f00415080520800935001dac802002099c001c0802605004a7c8012080075503fed080bcaca90800fc08035dd0029e082440800a99003f4880cc047e80039e080015144e18480520800e4b00d32080c008005930f47a0801a04072c00280803ae100738c8020080079d01a54c800608005cb5f3a50801008002872100908006,
  0x800e09025400810e1b9304014a01f55000ca0e5014004208004a90add18803e0882f40240ca48cc01bc031bd4009646080800780e49b80028080101f11d5b8800608000c7080011b1371b5001e12d6b0002008016bd07f7b0801e01e6f40052100003baa2050812c2d6f78007e05f1e4006008003c703219c80060267f000360809f2300609c801e0830f790007c880740800151015f408244080006d08000a70564790036080038b00824480180800529a6338c807a080ed410003e880b25c076c000208019510cb5c0810608012d106e4fc833e08004d5504658801c080040f033900801e08692cf00003c802687f1e8004897d7b8007808007eb05a758801e08004550f508c800c0c97b4003c080010f07fc94801224cdb80022080011b6948b48036080b66f000228815608d3d7500003c8008087498300004c801008d63010000248072081213f000498800c080008b11aa808002083d97b00047c803a,
  0x52330c000408024670295d4801808004bd0055bc804a08003f118c3d0805a1c594c005a4b0bd8002802c748001e05c55c00d225ea080032082df8b00091c803408051e300033c803808137e30001f4804608008239896d0800808168d9000100802a08013bb0016e4801c01ae5c00685e9334001009dd7c00aa0d29d0000a01f1ac002408002bd135744807e0814491002b9880087fc1680036080007188c414807808015c521c4b4803c080013300c6f4819808007cd015d4c8082c3d5c0008405404800b408015b5193d10832c039548015a08001990cf4a481560ed7f8000c080003d51eb8080540199f8005c08000bf016c60800a0802f0b02fae4803e08001c100c3b0800c21e398007c0800595056e808024dac478001e0808207015024802c08000a7068b4c805408007db0f265480a60e5f5000b606fc340022080001d08af00802c0626180054,
  0x858dad000174801a5345e000240800d4f0029a8804e6f5f9c00960807d770128f080660bca140028080019900afbc802401babc000e98b130007808000ad02eca080040810b5f00286880380800599b259288004080254b115c208036080b4c700252c809c03fb7c0176080114750c81080b20818ead001734802a08006b9007fc8803c0800e270ba96082dc68a6180222699894005abde25000120800c950041c4802c028ff4000c19f57c005a466f8800b408000470c1600800a08040f9058a94802608004a30052a0807e0802c9f00310c80f408007cf3f072c807e0c66c0001ab2e064000a04f8180092080042505af8c80040810d350003b48042080014b5e7478800859ccf800360800b5d027b2c80f6080363b0093a081425b1f94000208000a3080031d01a439004204232c001e4cfc780006081893d0002ec801c02601c0390255e94032602b8b80096,
  0x800c6d071598805408024a107e240801a074dc401240800329012834802a08004c7003d50804a09d844000a0bc9b800480d996800180800e5d06e44880a8283cf8005c08005ab04e100802409fa8800040d0d1000360888d93000054833e080078b0025e880ea02e30c01a2080009d47289081400589300040075c90001a08008a525a1d481ba0316380012080022301505480721b5700000e4bbfb400040ce6ac006c7ef0cc006608001390675d880146ec93000e88b9140008608027530319f481600802231002d3c80089a04bc000a08024fb0019b0800e0801871000c148030088d7ff0000dc801642ac3800300800e0907483880320a215c1000014802a3da57000e808039bb00984080c2262c9c06a0080092526d5dc80740428240034069c240006080004f08001070626a100b0649ac0001c52ee58004208002510626348018,
  0xaf820001e01d9d400b20813b6b000cc0800c08012790193988002080094f2321b4801008a3d7500006c800608001c11e49f8800801a0980052067adc003835b63c001c080359b003c9c807a04a858007c0e5cb0003008000ef0345f0807a109b74003008049df00f54480168082f0005408349af0002b880020813a1700094c803c0802abb00116c805216f4e8006c0801d41002c108104344e28020a080120d00286c802ec6eef800720801e25044514800c0800cfb007c5c801e081187f0010808054023e0800240800fa302499080c6085a53f0001d480a21bda400018171690006e080038b09dc0c810688d448008c0686f0000a080069d042b1c80200805dc7001bec80581a796c004a23a178013008000b501af2880e60804c0f00109481c8080006112950c82fe08003a904a4c080bc080125f0032a88018081d071000328802a7a2954002205d000000c,
  0x412d30001208193e10001b4802a080467b00f188806008002091ca7c88004091263d000030800842d5400064b9ed2800420807ced00045c802a08009891919a08008080103d002270809c01a7080012035e4c005a080047f00ac00806a0a2a6c900000c8020080576d00094c80a8080006b02c4a48640ad72ac00140801ba703337c80543b487400340800b8d0096548008080013700ed74805808bfc8d00003c8014080028100b89c8094036e4c0048080327500137480c8041f8c00300391cc00541929940118679b9c002aad63b800240259e000300801a510f2880808c02291800360800419005a0480121fa88800280a1388000850aef800066678dc003608008ad0103008004080028108003770157c900960a824c001a2efcb800a01586e80068080042500ac488106080819b00c7bc815c08071950020c480d4080299b03e2b482d008000e90800125048d4d034e,
  0x219cc002c08023e3054f04802e08d318003808004c10048f8805e0803c53001e0c804e0804e0503a380807ac04a8c0018054b8400340814a170000b4800e080096b0586e88010080103f413a488020080042700f08881780f538801f408002391b53608006080063d0041fc801c08ccf4005a080293f004de8808403f4e002660818527001c1c802e080116f019ff881dc08e1c0005a08027d103d0f481c0080010707a25c803807bd9c001004b6cc00081882b4002208021c1000d68812008489df000258809608000fb0131dc81bc068a84001e6e4c780030080015b00bb9880080800b8d005438807208039ef009bec803c2ea6a40028080346300143480440800dc707a254801c0547a4007a080504500d058801e080259d000fa482bc08008bd385df4823a080006730a95080246455e80032130c94016c0826fe90000e483c6045a80000204720c00226d89480014,
  0x4ec59c003c5a97840040080134f004a7c803820ba3c001e0800ce5003130802408005090039588046080033b00740480120802afb0360488084080021d476df0810808042dd00b760800e0801da5006a84808e080074500a578804e08000530378e480e0083575300016c813e080011b035a708030080eb6100013080040cca9800b4080161500c180801e0889e91000084855208007d300fc6080180811c170002108024299f8800a40c42e000245e80e8001c080033d0d0920803e01cc4c00421a5220005e9ca6140056289cb80094146d300056b1f2cc001c0d470c007a031928010c1c8060017c15e498001e0840140060b6dfac0034080dcc70030fc814a0a45b0000e080bcff00014c800a70bb40001a080085900d73c80400a4e11f00000c8024894e64003608079b7005e0886323619c40012080475d00e270803c204808002e,
  0xf0270006608019c700c7ec80661bade800ba08011c30021cc80aa0d49f00024082166b00033880900800e5908232882040354e001980801543088a3081606a75b0009c0809241001e78823a2090040138080689f00042c812066ea540002398b10000608001b708003b303db4d002a02e090003007d5300010080952d000bd08044080078d00bdb8801001cc08003c05bb90007a85ddec000404e3b4008602ff38001e1f3c840042092f08007206615400f4071604004208114350026b8804209047b30000248008081b82f000254801e08006410682e8806c080074f002170800a0800cf110c0d480680867f3700011c80401cfe54000e08077f300187080d824152001da080091d07dd9484a8080f99d0005ac80cc0dfd34002037102c00d60808eb1007368801a01a4dc00521153800078080141b0059708030080426104dfd0800e,
  0x870418021a0804327000f54802a7f3e00002c029318008808281800180a6098005408007b5045cc0814010eac000062d3bfc034c04ba740062ca33e800460804a5d009f248206080019173c0c0808808023e3006c9080248882b8000c8cdab0004446a5280028080c27d000ac88020192d88003c0806629004ac0802e0800a610e3afc807a0845b77000190802a1d7814004e08000df08008410118010028bb3230005c080944b00044882b801a9f802da08378bf0006b4800608021850e44388024b2cc80003608004c709a29c81580e4f2c00400805d790015e4807a080254309dcd08060080010f154550809008006df041830801008025190d4a3080680803d9d05cf20801c0802353034a28802608013870037b480220801a21003a0880d865b878001408001df7e068080540800c95002cf880220822045000b3480a202d0f00002080745d01a084802a082a9350005f88004,
  0x802275006264808091a8fc0030080020b26eb7c8060703edc034204d4080034a09a10000c080da09000228801e1ac634009e0800515038720800c080064d002a98803a03b0c4005062938c005a0424000028081e05b0000f080020801709116d5c80820801a87015228804238c87400180806b93000bdc8008082956700015482fa0801aff03b570805802bd4000500cb02000040801d3900df08803206c65c00a608010f100e53880022b8dcc007008006cd0068048074080468b0084bc805e080671300e460805a080307d00e7e4807408002c582399481660801337007cc880de080021d7f998c80f2021f58000c080075700e3c0801e080078d37703c800a080009d08001b7037711002402fe68005c0803db50028d08316080ed2f0025d4800201fdc000220800a39004e9c8024c1ddcc001402175400100807ea701334480320801241016a0880b808122f90016c8802c0801b83007240809c,
  0x81c9310000c080200802a73007880801e1eff1c0022126c00001e06c39c00b619ef38002208074a70002dc80140801f51006164801c08017bf007e848030080114702484c821e06f95800a622adfc02be09c270007a087c5130000748372082caef0003c8803c0ab200002208004c70035f480020800089080009d028ac900360198ec008208267670001c8800891ebf8001c0564000012611db4000c082364d00012c8048080051100dc2c80500c12c6d000004804209db94500001081b00800b4704795081980801c45000f80800408003371fcfc8801e0805f09019be48032055b880076080092504e78c800e0800f172c08708072ba95ec00820812db70001988036080150b044b5c806654471000181f5d800018080443f03b2b08048080f595000fc0805a0800b2d10dd0c801882f9bc0122080033b1d3cc88268090156d0000188240080857b0151f8802c13be90001e080a0610040ac801c,
  0x8008dd500ebc8098080030100614c80360391b800a60e952c008a09f408001e08019151f2d5c806008003cb028464814a51b718069e3aa57c0010089925d0000248018352cd4005608026ef002900809602f1440036567f88002e1b3504001a080028708002cf02a659009c04e52000362b2964000abe70a0002c080a7b10001588006489a3c004c08017a501e99c802c080dac9000904802808004690a502480560807a5f007c1080280802bf3002580803c080013d034b4880480801ec7002088810e0803379084c0c818e0800d69001f408016135234001a08020630013a08414129718026a08213fd0006048052080283d05c040802a03d4ac001e07b9f0003c3df938000e0873f25000074800a08007c917b1b8803e080032900ae4c807608006cd0544e0801a080fbe9000e5c818408001a3194a84800c080c3b500042c801824bfac002c4f643c001e4f8fb80064,
  0x800191015b7c8006080071353da8080ba02d8340048098675700000c801e080008343884080068b18bc002a08004270108608008082dbcb000070801002415000a408207590013188084051220001c08020ff010c388086080043f018f34819802f8b400840807a5900191c803409ce1c0050073e1400060801fa5008cf080282bf9800018080095900aef0804e0572ac003015893400fc08af6c00b63f8890007c080e77f0009488002062a5c002808002b328e2f48030080016708001c901233d004a08140990015b081f615cf3c054e08004fd035e78801c0397b0000208060df000a6c8006660c20008408000bf08001190180890016080029525113c805c190ffc00be0a35d800740342b00048080c59b001600801638dc9c00a85d27cc000618343800b0124978009608002f51c96dc803c055f9c0022b575b000200247700016,
  0x7ff4c4014a69c330015c08103270012a88056763ab400700801591168f3c800c19b3cc010e99e74800f202366c01c63bcf880056332a4c00100800083020b5c80022285180012096fdc00cc080402b020e34800608313270007d080360813d830019e4804208002570800265007a8100120279dc00181a12d400060346a0004608147410004d48168081cf150002c482e80b7114001a892840000c2a7b28006405f0a0003248bf8400a016e7d400120800665b460d88054043f5000140806efb0005a8805a0802e5b00490480426ece300052080013900c60c801e0801f5105ebf08014604618007008004b101e7c8815c0492f0017608004554bc0f481f808000890415f48072028610047a08534b3000134801838018c001606e5200014024758001208145450008a480340803ffd00045c80560801849022100803a,
  0x80001d08001854af56900fe066e0c0018081740100059c803008013490c6944828e5506f00036080030103a7e48004064f2c001e080064928ab808048080038f0b73f080360576b40032080051100646081180800c6100381080b608f23c003c582ba4007c02928c00e60800ed504b238804608026ef01035c803655935000060bbe6c004e08043390005b8806c0800cb500be5080805cf89002868f004c02cc033914004614e560003c0805c1d007c388002081f2bf0014fc809c083044f00013480480800b57007db480660801c1300de708012086c779000064801e035930028c0257b800061e34d4002c0b0ef40010080e7e9002a848072080206502811081140c385800960801af300b12480200c15ac0058080003b08000f105052d00500800115072eec801e7e3b30002408016450090e88006205c4c007297805800184d8b5800460801b650bc52c818c,
  0x18fe480034081eac70002108044123ce80018080543501896880420800a7502411c801c0801639009bac800e08220a500008080340914b2d000018800808003cb018f2880340d206000d20801949022c8c80180805fe30002648024a63cec00080803a6d0020ec8028082c8f70000e481fa08003e51a3a508018034a00000a080032b016f14801a0456b8005e043d1c00ba08e088d00001880f0021738006e081f8ad00070c807208001396b5a18806a1449e401261516f8006e080c5a1003c4c82920802eb7025698800808068990008a8802ea50444000603e850001e060dec005a0805419002ee0800e059cec001e0809043005bd88006084fbc01d4080813b00ef1481f80338bc02b208000130800223b6380100ba04f1ec00226ea91800300803085045fd8800c7b0030001e080ea710005f480240824ef900008480060d5540001293c6cc000c0836f890007d48096,
  0x802033034f54801c657b4c003e08047b10075c8804c0833a67000180803c0d0038006008000fb01645880a80800d0f020c58807e45d3ec000608b34410000308042082019700099c80a808025190f81cc80560520900010045330007828c26000f00800059080020b178681002001f3400060080044908005e7007b8100220802a550085a4801e08001a3009900872c080008b08002f5027be902a001c188002cbb9f10002e0801079003444800808003551eea7c800c2c89f40016031aa0002008064f900bba0808808000b308001c9016531000c080c55100097880060801c3d07f4648014162b4400180805dfd01daa48016092cac100001880440607a000340805c87003a68801e080a64b0004a480860ef5d00006a9c69c007e0801af3001018800402e320003808002aba26bb080ea08e318b000034800407e00c000e0800e2f07f9a88052080e01d001b5481d60802f810024e885ce2fe11c008008078830005e4802a,
  0x857dab000030800608001990e133c80b60800ef9022e98805e080e1710003e4801414e19c002208cd1f5000030805a0834c93000324802c08062dd0004f4804c0800e8f0048fc80e608009eb015080821608001f3097c6c804c560fac001e080ac5b000180808408004cd02c718815c0800223094ec08074080061100b0f880300800eb10cec18807e0800abd001774800c212474001c07818c002408009ad00264c801a23749002da08001df08003a102c0c5010202ddf800aa084f140046080002912b95880241f15b00012180834006e08051b90097308010080275300c9f0800c028ed8009804b3c8004c03b3100098080a9d90028a080347b5628013801f4e800603a1e9800aac2fc5400360a1638300000880400f199800aa080016f08004550271cd00f63d8d18003009d3425000008808a080028302059484fe08003d10081b8803cbc2160002233b7b400b6080014b00b4108012,
  0x80008901aed4801822c6ec0006080049d4722a8802a080300d00b0f4823006ad24004e033bd8002a3e687c00161a4288002627804400184776ac0018081799f0000d480d82374e401cc08001cf00e58c82e808002dd0f345c8020038be4006c0802aeb0096ac80040806023000e34806208001d313ea708018358f6000120808f830001b4804e0800c3164a1e08022054e0400080527e4003a08019cf066a088030a42de8000208040870018ec80341bd02c0050080e9b90008148148080011506d614808c0800f31003f348064085239900003c800eabd2a000420a47a4027a9188e8001809a938000c080006508000ef0d61a100622ecaa4000c081ad4900161c8162080001d21cb808096080af9900014c80721de8b0000401e558004408a3c3d0000a0843013ea8000060c8e5c00240862b2d00015c80380804b65001d9c800409c3fc0012,
  0x8044db00ae6c804808005cb007434801a08002b3017c78802231512c0056080632f00269880303fd8b8000408000c10321f08044020ff8005408031610016008030134920035e0f513c00fe080003d1620f88448037cc8000e249d04004029423400a808010a5000e4c803202519800040e0a00002608001e700f3ec8046080817f000468803c0817a7d0002108006080adc30001d4801812150c002023f45c006a019aa0008418a2d8003c0800d21037fe0800808001990115d0803c01ff180036080025f0612dc804208006c50cfc3880221012d40008080151f0017ec804e08d3e670000288066082647f00065c80dc2e9d1c0344b6712402aa080011915ef28806805aae8006c08200ef000070804c219a98000e8746f4001c68298c0012080009d080013d0c9d210048c587d0003c08119a50007f88048080adf30009a8800808df41d000028803a,
  0x8004551ade708026aa517400784b41cc004011124c004408004c74a74b48028d9470c001e08004d5022ec083f20be7bc007c7ddc0c01620800a6145c120813204d7540122080595700f788802e08000c5100734800e08009ef01e68080581379d0008c085b7c9000068801c0800b2900ac808008080061100c650809c082e4ad000188803c080033d3ca6c0809a39a26c002c74f44c003c0804e7900373480160801849001c50805a080146f0057fc8006080023353f250802608017090019c48084111c1400b40da53401ea0807bb30003c081680800a2103b1f08036086874000e0627580042080768b00043482ce08098cf00094881c8040c980042080004703a04480140801fa500133c80121992e8002408315890001a080244a55c800c6080050301b484807e080282107adb080222f453400980800b6f00aad480880800f4d00d3a4806c0800ce5001a4c804a080025f0e7b60800a,
  0x80098500b42c802e064b9003ea0850ae500015c800202f8a8001242d39c006c0814e8700049c800c3df21c005233cea000081d5e5002a63ad02c02bc080006741823c80900800b150744e480a80818653001cbc80203e1f640018061754002e08000651f6230804e08020a1017fdc802a12f4e000240839949000078800e080bcf3001cb480ba08002a100c2d88126081753300010c802833daf4004a198de800340803ad5000690801802550000240813ea10008e882241d25700024dab3180036085a7f100014c80700804c990003fc8048080076d055c8c803cb1393c01f408011f5068e24846608067510015608018023a3000503ae9d0005a0824c4f0000bc805266eda800a854e148001208005f300c60c8030080020b00aca48038080058100cf6480220ee350003e08b1d3d000064801808014e700528480040813ddd0000cc803e08044fb0085c08118,
  0x80032b17bbcc8080080038b0074cc810e139a48004e18fba400460fbb5000021d482c00160b5e600008049250002808150650003c081749e82d8000c10c74000560803ffd00053c801c0800ab5017f4c8018080233500216c800c080015103d2cc804208001fd1e7170803008002ab037e3080c205a98c012a08004c7005e3880f0080017508002570b18290050569b1800548db8300036639cac019c080335f002454804e136a70001e0845d5b00015c805c080d71100206c81fc1ba5fc00ec080475d00fd94812608000c1080010d0194210160170520000e02a1dc0004080253d00e34c802a080009708000fb0255a9000c581430030e258844002e7b0b88000e08013670022b48028138924004ad4c788000408028ed0050708024544938005408024790a0c20803806e210003642ace4001608002654588988180098f41900001880200801aff004e988126,
  0x80076102e998802a0800f5b0280148036080025f6d7b98801808001d33ca248800c080111500294080020be2ec00280800907006d1480060dfce0000c02b728004408142db0001c0802a081a0a700008c80d209b84805460801ead03ffd4803002e00c0006080564d0167f0801c1b232800240800af3083df080cc680b980044080ac3900ae10801c087c031000138801a6f3d8400a810d5ac000a0698a00030b5d10000f0080018d00b9a080124c2ce4002008179e1000fdc8066080035913bad0801008107150043b0803c0e257801460819f270002848012080025101350880460801f97164f1c800c074154003c05958c00540d881c00140802cb700618480542729fc008e080138100d2a8808c08023c905cea0838e086ea4d00005480b41aa294011c0813f2b0000d481c20336e0000c08128d5003fe8810c088a26b000030803e080166900ac948066d85d08000a,
  0x5f48880008080017508006ad016059000408004c75af900800e0802987000bb4800644f738005a0802e9d00137c83480dd70405b804316c0022202260005c08208c90004a8800645572c008408092470022cc8046080c3bf00046880084d2cb80004019a10006008000d3031a10801208023b10135b4800e54dc90003408054610101e88014080026900e4a0802e080cc4d0012848014080eb9d00602c804008005e71141a48090be9dc4000c2630f4000817f9a4001603adb800482198b8001e08002812f7c3c806247abf80052285b3401bec7586803d8106c5802a607603401981aaafc002e1665300038081215d00014080580805bc9019950800c08005a70029b8801e080156b0e4084802a0217f8004e080170924093c80205b77d4001c080002532d8f4806c080093500d7948002080097707aff8803a080045509b28c8006024d980018,
  0x465b2000420800b1104e944805808042230028bc80020218180070373f3800420800b8d0089dc8024c9d92c00181ab7dc000608016f9001bc080ae6f1aac005a081f13b000f30807409aa480004086b71d0000c0802454aed800560257ec00ea0835a71000128806c0b26a0010259b12c00e40800ec304c744814e080002985be8880b41378500002123a0c000a90faf8002408435a90000f0800e08030b902790480240580ac0046081f4ed000780803e0800cfb007e34814a080480b00f470837008001670196b080a2080187702bcbc80540800185012f24800208016250078a0802204fdc4000801eebc00280970440294080059305c73c80ce671818001e0800b89066824803422a04c00184bddc400daadfe90003a080006b080010f02bd7d003c080129712b7cc8048081995500077480200800e6b003e24800a0805a7f0004e08092090d3870000148052,
  0x802ae30060cc803e176c50000a0894d4d00009c806202ad280016086fdc00087b1dbc001e080006730c8c080540809931001268802208006fd00243c802a080005308000970a050100020801a2f0159bc80e40801fff00125c800a049020000c080010101ec788084080044f78f600801e0b835c004e05695800140801381002f0080120899db1000064801c4a1e64005a08002c5011310804815bb20001408003cb0a43f8800a17f5d40036b98de80006080016f3a587c803e08000c50a33d080120800cf700553c8040089c04009008033ad02043c807e080006b02ecb0c05608195ef0008848040080032900ce6481286dbdfc006418f09c02a2416b8803060801d5303eee48130080043f193a1c82309b7694001207e298000408077f900e0708012080450504f5b4800608000114e57c08020080013302f080804601a25c002c08002f505a0a480041546bc00180f144c0002,
  0x4a504004216065800120800ffd2b5e8c801254d3a0008e080c07d007d34802608018550e01c8803c0800b5719a3c08084080038f08003fd00f4b900243af490001608003ad01bc9c801e08031610055c8803c08017bf005eb0819273799400b6080e893000400800a8a083400326475e80006084beb90001cc807839385c037e0c7c30019e091d240046080007108001bb0225a90048239e98006c08007ed025f20803e74386c0004080181d012dbc80240815623000834800e080065b0ca3188102a01044007e081c1ef0003288078c78188002a0800bf54cc0ac8046080563f000348802a08001150596f48012c67f50007208001fd0e0a3c8026081c9870017008034046a5800242b89f0008408031a90077e881202260c80086c7d09c004c0800751013074803208000b597e500877408022091141e8801e08010f1000ff48046080038b01a5b080145145980010080c005001ae8807e,
  0x800595005c5880140d5700003c7f1278003c08003979b7e90800a080298f004ca4800e080234501e3a0801808030bf00d9f080e2085257f00015c80080868c9b00005c80302ca2cc00b208003a1062f8880a40347f001000800133023310820418f3d80038041a2800ac2c2b0002dc0855d8018e080025f0fac24801c03341400300800445006d14801a258560003a02a75c001a08211030007d880b408013df06d9f0802808253f3000300803e09a049700001481420802593068a0080423a00a40014080045d0041d480540807a15000c64800a08cf43f00004880080801c4f000a7880120800175a859cc803c080075100f56c8018080274d0008a4807e0800329080037101bac1000408000d30d9728802a080215f005ff4801a0800e590064f0800aa881e4000e0800ac110a600801201ceac00c04d5c0402380800ec33eab948204086f1c00720804d0500030082dc02e72801aa080430704428c8044,
  0x95541c0006095a90002a082104001804782c003c32a0fc002c1c448c003c08b2ac00ac081394f000b7c80020d57e8036c083835300011081f886bc40001209a63c00f06c95bc00a80800a970aba6c807204d01800763d7124001e0835a730001e0800c0800095080035b089449008408002a505fac081140848ce5000078800c05ee000006080f3050025ec802a08006790583e0805c0b57f77000008803a0807295000294800e2e883800a608f55c006c2592cc00062248380068522658007208089b90016fc80580824f55000744819808009ef001e548072dbe3d0008033923000580802b4b000600819208024dd004b3c8138080a6b5002b148098087b8f500009481a43dcdd401480258fc014a08004c15f18d0805008028d90005b08012080051b08960c801e076610005e0800821421ca4804a0801c8d00458080660800623002c248046,
  0xa027000060805fe300107c8084057ac4002e08005d183da8080fc0800a390514c88086081171d000d648136080008302f430836c080ac8b000ac8804401ded00018080069d041680803c106ce800242014400024c15cf8000a080059301a1fc801a0da570003a08e75bf000024835408000e9196284806c0800e710e1f84802c0ee6840012a2f1c00036171df4003699e1080010082c8ab0000a8800e01f2a4000c071b4c001c164a84002a0801f7b001ab880900800cb9002f888008087df0300009880120e063c00041ac064003208023530045e8807c0820d2b000210801e080fe690001d4801e0801229001c3880d40821e290007d0843216ea3401980805fe700e32c80423033c800a20a1c840016063258009c0800a9300ae90805459c148004402e04000040802fd101c0088024202830001e0e72ac00441fcf6400b8,
  0x80d4150006b48072080002b4a5c8080300800773002ee080860801ac91f12f4810c0800d2d00125480b002f32400700800ce3012a5c818e544ba001f8084284100011080580811527003c0080180802c5702fc70802480dd38004e080007f08003d7066e650110611b9c0406080017b2c0c40802c08024a1001d688022a20e34001a080037102fbf08042080116f0018c4801c84e28c0042021bd0001208024d704fd34800808020fb0030ac800c0802eeb00559c801c08143cb000384807208004455093e8801e41cde4002c0815df700010c806039add4005408011e7087844806425b33c01322e81e000b0962bc0004e08010510086e4832e09358800fc080035b0b5fb083d2080184d01959c806c01af7c004405f23c00160800233007da0803e080016102c5dc801208002f5006400802a1a227c000c08027b9031ec48004a0a61c001e08000a70d30b080140aecf80024080028d0106a08078,
  0x8006a348f148800408000670fc1b0805a0800d131db95c8044091e940010080a6d5007e9c802a08002dd465000805a214bfc0194080124704ddd48012081c8e900040081780800d1f5ebcf0817c08430970000888106081e2d10000b480260287c00022080092f002a9c8014b2cc0c002408013c30044ec801608004a9027f6081e8080006b0800125a2f61100dc606d3800cc080018d04dc40803008014a1050be08086080f8050046c4803a93bee000600800be10031e080680800a396dc570808405f7c800be08424d30001748030053424005a08000670294a8805a08006070026f480d208005cb002d60800808040a90081b080de8ae80400663c2978008a0854dc70001fc80060815061000e6880880382f802c00cfe3800704cbeb800320800f4d0028dc805205ccd0007e0503dc006e49dac80046080947b00024c802c04ee9c001202c8d0000c0817c17000628804e0815c730008d4801c,
  0x83d9210004a880240f1c900084080040f007d788142050ea4006249a480016808017e104baf0812a08028bb00131482be08014d5002ee0807208026f503e60481f208001eb1232b8806c0801949004740805a080020b051324802a08013f3145d8880380803d3301b218805e08001af027a2c807e080606b00a530800e0809b770021648006080010f039bd8801e2ad4e40034080003d0c885c8086080ef450033f880cc080017f058760800c0800f0b008098803c0ae5b000360804c9900456480f6030098016076885800803a4cd8000a0807ef7015fcc80480837495000054806e1b88b8031c32fc4001825f87fc00240810e1d000b2c8046080793f0108d8803c08001c9369b1080180800029dc23c0800659be2400de080ad81000408803866d8b800420381c4003c8de2cc0004924ad400ea16b8d0000808010a313b820828c04f90800ce0804fd9001864810608023c50050a08014,
  0x667c88005808035c301fc38801208009a903dd4c803e39a65800160800c6d00897c801879821c002a01d80800320802c090269bc803a0800f0d0714c0812270b94c00dc08003fb016fa480e60805da3002618825c0f48c0004410335800169d72ec002a34b3a80014080c047000c10801808003c701156080280801bd10aad30802a1c17cc000e17866000120808dcb00964480880989e0900000c800e080263501163082f40a68cdb000008807008025130831a8800c08031ed012e70801eab73bc0110082b8830000d4815056b79c001c080b6b10057fc808414ca6c00a80801b4704ddcc805a08012b9022230804808072670010e080a4030388000408052bb000450805002e9100010080049d003b70810ea5764400d8089d00900003c80fe081b80300018880a6046b54001e70b0c000020804561003bbc801c629cc400025cf38000a0080d1870009c08014,
  0x1d514026401aeec009c0766ec003608010a3001c6880062ae9dc00500b854c00480809e810003dc8024080640900066480720814e8b0002908012101f6c003c08000ef0115948058081daa3000084803203fa60011870347000b6285dac002806875400481e62f400ce5ed0480010081292f0004f88056080c655001144804e0824e0001e1930dc003608002e36a2e6880060806ef3019b4c80ea080561702dd7884b0080048100d9e8801208007e100ba7c8046080001d0800029167e990044080029300e90080780fb7d000040985c8004e0c8c94000c8bf11c0002c179f0003a0801ef7000bac80660f20700018063a2000200808f3f00032080d66459e400e0019964007008001b105ed94801408010e700fe9c81f60b844000300800f590032a0800208020e30013e48016080e417000810804e080006102c904801e0803f670009788020,
  0x800161054af88018080739f006c18801e080377501c86c801808141a30007a4806208021a104b1b8800405b23000625259ec003007fd3c0028080057701a784801e0804919004560802a020ebc000c08014b703e22c801408000e56f009481620802e97086378800429ca0000b608029a10023bc8072cab05000280802627006d208024080008bd18f98808008290cf0002d8800a08003a1058b6c803c428c9400205fdadc001c0d1214022e150108023a0fc77400f208018b9000da0802e0802a6d000fe4800602a528002c041ae0000c081b9eb0000c88066080015d00e82480de08001af383f008042104fb4000403374400720804e1900f1b080320ee0f4000a08002b3080035f005da9002419f29000300802173000c9080b4047328004803afc800d8036d08001408010732252e080c0138fa000ba1c8eec000c19e43401f60800a67056e9881c2,
  0x8957610000308008080e7f1000160805a0863a9300005c806608119e9000d608058b71590009e02f06c000416a99400060802f0901e9608086080172322d34480d6080c7d50002b880b408006550204c080b63444dc007c080b14d000a2c807e080009508001df0e1961003e08001eb9693a480123bc5400084027c3800940804db1004a1082280802e790096c082c40805aef00877880a20804fa90028bc802608009fd02a2d8806c08006bb013c70804c0ce2080026112054003008003b3007ae4801c08001b705307c803e08043f1001018804808001c101a0a880821130340002080175d276ec0821c082258b000298801e080771b00cb8c80300803ff1005f5480346a15a40056021548005e080cb35008cc48006b4fc30004e08004ebc98184823c08034970028dc80125383e8040c4154400036080074b0a025480841b0e04005a109c08000208024790006ac80760800e57015b58800c08007f700b0d0800c,
  0x1a0fdc0056152ae8000a02646c002c020eac01140803f7904004c807c081473d0000e480b00802c930330f4823e080013918612080600806d0d002b2080440822bbf000328800c080047f00c080808e1fd16c00560801d7b019828801808008cb171a58808a1067ec00365331c800220434dc0042553440004419cef800342126700146080202702eacc81020800d3f114bc0803c080144d2e30b8807808086d700e1f88304080738100717080120318cc0018087b7df00015c8048082959900017480420802a130a78c880540800de500ad40802603191c001672610800a406e08000180478d000f00814287000110802e080c6dd0007ec80363ca0f800d40800e8700bf0080280805f9500093080bc73f3780316213e7c009208006ad0239f8800c08003e50086b080180a2b600006080570502ac4c802208008e1068550800e08261e30000bc809a080035f016e008048,
  0x8002811439bc802a080eb090004a8800608010af002dac8010766794004e08002ef0800755008f110014028da8004e272f540036056380007c080013d049ed88050094058032405506000ba05ef94043e08017b9001d90801203b9a4000608006d30d65808022084263700009c803c06ea9c01142dafd400362bfad0002a0853e1f00035480140800a930016c48010080183b000f3c80625acc50000a032394004240ae38009c4eed00001e080008308000e30ff6cd0096080a26b000438802a08230750000848062032c8000460814f4500369c80a2080006708003ad0898b100304af970005455efa8003c0dc170001ecf864c005404b7ec002c0827ae10000f4805a08002ab0378408208080180700225081200804dd700087082820322a40008230014000443f2fc001a4c9460008a14245c0016080092b022560803201cbec0004,
  0x80028d00fef48014080038f00a64c804e21c3e800a0089478300007880361ecbf40008bfa04400161acc40002408034f1007ff8807a5e50ac0066080024b0d65588076090e887000024803c04d58c00240d289400720813fb700058880c8158698000abbccec001456d9c4001009527400605119d4016e2d5fa000540a42f80038080015b297278801e05e22c000c0801edd0e87848048243274004e0802dc7005368801e0888e010000d48030080155f00800c81de0800e6b0055b081aa0800277007e2482d608011f500771080020800c0b0ae584800608009256100a080522d684c0032056248002a08068ef00056c804842446c00a60802e330026e880f008008db012e58800e05b354003608020770008008016552594004464433c000c8960fc002a080044306b060802e0800061080006b2fb4ad000608094c3006f78800808003730040e8804e,
  0x80032b04cecc8002080f4ed000d7080de7eb53c003008040f70085ac808a02bcc0000608277210004cc80b8082f3390000cc80c20800da300d2408006084940b00034c8066083fafd0001b8807016873800441aea000040080098500d380804408007cf0490788030024158001208166db000ae480249bc1a400302cfa14002a080051502b9e880e43e68f0003a0935af300003c804e08000c508000df03de6100320800b290d0a3c803601f0d000be0800c6d007884800c0800edb0016d48014080005914c944803a080a379006d208032080d49300092c806c080095500484480180894c400d2081ba070010708414069a880016080a98500189c83544ff914002a62784000080b6dd0000a08002bd05fa8480080801127001fcc800a080336703d338803208095b100071c805208089110001b080380800cb30236808010080b0e90007e0804a1bef74001099d23c004408064ab0008bc804c08098150025d48090,
  0xdaf00052e080396b00223480180800ceb01823c8004080022d2f3de4803c080441702052c80420226b0000e034b14001208002cf7c9750802208004c7080068500540d00b408435400246ad6640018080008905d93c809e7fb5b000d80808261002b60811e6f180c00a408897af00010c8066080007108003a103f611003404fde80024080260f02b920807808000650d6d70800e080086900794c80303deadc007c080325d0069cc81d6d7e2d00366080d591004edc80120486a0000a174b0400c0080013d02811c80121c0ff8000608035a1000714805c14ea74005216770000140800685017dc8801c0801837006720802608004a303c8bc813808a534700006480460806d25002b98800c0cb9400048084090015e080023b8c87fc80c408344e300038480c60801aa7019f20800e08e804b00004480820800d4f0033c080c008000ef0228c0814a0a9ddc012c0809841000f24825803c24c0018,
  0x2d5d30003c08004cf0134b8803802d4a800160800ab5023064800e0313a00040080006d1678e080ae196074005c1084cc005a08063c10150f8801c080251910aa6080620804d0f00274c80669ee730008a85f5d4029208000b50bf3b8802004224801cc1000089196e008212c62884011a09370ff00003881ce17507c00041b8a9c0032080026b05be2080720800175018cec8006065c90001602711400180800c950031bc804a08018b30016c0800a0b9c640032081509b000fb88016080038b00cc9c80200800419006afc800a092166d00001880562b70ec004c6c58ec005423da2c00b407f734000c030da4002a080061f004ba8801202be6c00a40212840222080aea7007cd88004080240b000b1080600800119367b30805ca4e528012a0801a17006504800869a364008e0b1738002a0801541001e0c811a08046df0081f08068,
  0xa73a7400189284540064080005377c994802c09985c012ab9aac8017408014710c94e08282095764b00000c82400800ad983520c803c080006d0800083c5a595005008005650b5aa480723f8ba0003c0804135010378800a99b724003208033a1000df0804202eb44004603ab6000260445f400660aca08003608e87400400e4a2c01820802395129308802808ef680032080a58500903480304159940024081d13b00019c80600802abb00295c80180b1164000c080758b00035c803024161c0066038888000ac1005c00ae08014d5012a0880080305d8000607e6d40018080309100181480762608e0010409342e700002881de08072a3003a1483980809b4500e9b48088081544300176480cca54b54005408072cb00c48c80480800761001e6c8032080254f012f38804c08022e503c2d08002084e6a9000074802a04c588008a885ba4000a,
  0x9271c0003a0804e790065f480ea08306b30005e882ca08000ad1c178480480800bb900495c823c3fc95c010c0807fcd00623481ac083934f0001c480f60801a03008c8080400bc100003e080015b25ae04800a2f58f0001e02916c00180a950c0012080067f014ca0802601a46400040832d9b00015c801a0800191024d888052026fdc005656882800360801ec5036c14805a03876800c00868f770000388030825268002a089b9c00be081da8f00049881648c7c1000f4080f94f00526882e8080061100439880b4080074503519082cc0808af500096880100c46f80020080151f361b98802440ce7000043fcd0800081d7518000c0e77a0005a080028100eecc802a9558980024080022d2686308096080264b0040c4800408000a70788f48014b85e74004208004cd004330807008000e50800419032a9100480800d212e14c0804294ea4400200806bbf0037e48048,
  0x80002f05440c80460803b45005550800202854c01ec03fd8400d8329d9400183aab9400040800f4700129c80060800773002ac0804258875c015208000e9135a78811e08012370380ac80b008089db00060480360827d97000dd080221de464001e080198115e61080660515f40026080033500701880f4080fc37000ab080b41683a80032080051b00fdc4806a080e48f00081080380800f0702e48080e41123480058080007114e308819403b9e000100a0140000c08005770d9de88008083c8150001b8801c080362300af20805a08016db274b3c800c085c0890000b480268be3e801a4080769f00340083a8177a1000ea890b240060080d181000cc480107dbbe4003c080006125353c800208005ab0146808070417d20004e0800089c5e944802a080e5930001b0807e578eec0032080df55000f50802208104290008f4800808003710c5e84800a033d08000212a5ec0012,
  0x85698f000168800c08007cf008490806008010a502a6f0805c4a1c0800280802063023028800c08084ef00d9b081be024b74001e0801181000e4880642ac1b00176080064d01111c808208011e72211008002080730d00325c8024080002b0565f48022080051700d5308024080040f0093a8803008028f70036a8800e0f93d40096027f8002624b6ce400120800727033e288020080dde70019d8815c0801c2d084b20830c08015c5000d4880041a26800032179fd4000a08027b90363d880a808002ef12acf8800802e01800180802c3900966882100809e3b000b3880880800aa9530568801e0cafa400180800251304e0c802a65f3b8004208043af00ae2480181c51a400080800059080010f075065004808097d300070c803605d028018021b1e801b664ea4c000a0bf658006608079c900027c804208002c51df3b8803c080148d001380802474fad8004e021bf40030c690e40050,
  0x5c6b20005a0809ebf0034148060080406d0027848024080009d0a6c5c8002080a1ed002060801008355330002408066080341b000c6c804e080018d18c948803c08043f10433e0800608001b141d744801e03dc68004e7a2884002a02c11800c8081649300033883300800251023578800a08000ad015aa4802c276f44001c4e0ef4000c02a45c00186ec64c0024150594000608013690840a88066080020907d184804e0239100008761500002e0a96ff500000c80fe0802e250076b88156925a2c0012023888009c374c60001002b980007a01b13c000a8fd52800120801b7f0738fc803608170e900037880360804be5000a5c80060518d0001e081eeff000084800608293800302cbdb8003c01d0700090087150d000030814c0b1b22f000008804608003f108005cb00582d0074080e3270001cc81d80a70e7700000c816a0800065943e2082d0247600004c,
  0x80352d0375a083222a53ac01aa08ad98000c11cd30000c02bba80050080024b00af88801c267b4000aa08018f5025274802a08034690029c8807e1c0364003c080e6e30001ac81060800305859f08804404d45000221df55c006e0565f0002a08181810005fc802808010c91eb58c8072080059f00f4088312080cc910011c48014082ba6f0009648012080582d021ba8801208002c513207c80de0808ff9000688826802abb800e00ae728012a080f01700021c802a0800cb301cfe0803ec7b19c0060080076d003f3480161f5ca8001a0803f7d00546480240e62dc004e0800bfb5d2060800a08308c300005480300800b232ed84480200806817001aec812c539564022e0349180046d325ac00800806bbd007c348004241344000c0f5994002c0803457024db480d808055b700164c80f67cfdf8017a080199300637c82220800a756bdb608012682dfc002e,
  0x1fb554050a08003cb2c9ba0804c081db7f000438801453e120000c0d4318002e345ce4005a0801625000d088014c303500016080052f1316f4800c0801145004974801e080715901395080421206840018080235300fb94800c09a131d00000c80860808c7b00c09880180800b0301b2a8800a0800c070444cc804e0803857019fc8804e08006530a518c80ae080011903a1a0807e2ad0ec00023ddf6000340faab800260b6ecc02a0cbb03c019808007b502c54c800a08269ed0004388018029d78002402553000660fdf1401160800ce5052b9881b0083af99000268800a080808f0024fc8050080011505365c805802ec5c00bc0804cf300181481ec0808a4100b8c4800a062070005408006d903c948801e2c6574012808009850910dc8064081481300102c80680800d8d266a5c809008001df646e2c800c0800617057cec8046080004926f7008026081082f0006d4800a08001eb08002dd00c2a10020,
  0x9e32bc0018082d3dd00024c801a0807bc700021880e408002871aa3808010200520005408022ed00898881920806065002cf4809e080010d27fd1881ec07958001720801bef11aaa48012085eea9000048801e04e57c005009b76f900001c810e36bd8003fc295cb8000a080ed6b0057848002089050001c08030a3000dc88012584b5c003201da1000521339ec0062080013d08003a10131c900120800d030a3cf480220e8b60006c08c5fdd0000788072081e2f500165c8030080a5d300162c803c080004708001cf110fad0042080875b00394880ba080013d3ac23c800638ae2800c00a3b48008009044800dc0800ed100483080fc0d0a580134080010100fb908106357ccc000608141070001388036080133703369c8002080096b2846688004080b4350099608092080047f36f05c80600670fc00120804fb7000a48802817fb08005a8e04ac00020767f0009a080028308002ab0283a50014,
  0x800a570e2e2480600800d850087b480620d55f0000c07122800181480a802ce0802f8303f834804411c2f4002a271510003008005990889f080220803335002d2480500801cf9001d2c800408021f1005acc803e080ba5f000488800a06714c004a08dba67000020802401a068001e202a9c0028081ed310016bc8032090f82b0000288186080683f00026c800a08000a308000a7106699000c08001af0bec508030140730000e0807e91000994802e02dac80036080229f001d94802408b65cd00003c801e08001c106ce5880503e5738008e01d7b4003209cb78014a07e32c057a1da3c00218080006d0cad50800a08156830008ac802a080012500f3d8803208011810241f4806a08a318f0000308002080183700f2bc800c2e667c004c08020ab0d7cac807e03e640002408054fd009768801e08449f9000294804a3ddc98002408003737176e080180809c2f00dc10803c0564e80046,
  0x4b4f801e20806c9b014cbc80180804bad0007fc805898271c005a08002b34c92c080780800b3f06b790801e16116c001a0d2920000a5dd50c002a0800017245658800c08163070025e0804e1bd8fc000e1e49d800ba0812e69000884801208003f10098b0811808005950460e080ea0800bcb0c531c80ba08006550c3c4881e005e66801ec4e6600007a03dba400120803f8b001658802a0800419473044805a08098150095e0809408000e508001610750a900080801655001538802a041cbc00367e3f98007208000972247ec804c0dcd1c02d609b640004808000f1080023b09ba3100200800097080010f0856710006084e1f900017c80183c41240054061a2c008e06b0d0000e1129b4001808d408700005c80160800c5b005d488026165f3400100832d670001bc801e15327000240800239080062b00886902ac080281b03795082940813d93000a38802c03c3d0002a72dbd40004,
  0x800c0b01e04080460b4da4006208010c10018b081f26f1d0c0018080c20500043c801c08005999f54fc806c0801181001c448042020fb800605ca19800c00630a8003008013d5001f6881c409b000100002080e80804e85000e7083a208006fb54ac148030080019909f39c803801f24400660741d0001c0802e5b08782880a20801a8720f09480860613a8007c082950001a0d983400d67dffd00032081d4490000a48084080580d01561c80180803e4105ac64802ecb0688017601b33400d80803d2d00053c80be03b1000116a75a5c0024081cd6f000be4812c08007b50052b4812a0801e2f00d56080800d9760001c0845b390003d8800e0800f6b00b4a4834e2afeb0001008004d50253b0803c08fbaaf000018801a0801e3d180b14800410e774001e03f960002408001e7d165c8804a01d48c005e08039230005e88042082eb4100035480ce0800f070036388148,
  0x8000b3080014b0c68e1039608006531186ac805a080035f0259008024080059316ba8880040800511021c90807a08006bb74552c80460a7c10002c033988008808001a3009fd880120811ba5000d2c805601f3a80042080f08f0027ec800c08058d500ff04811a9ac898001205b79c003408029f3000d748012084825d00019880428fc8bc007e32c7a800129fa17c00082aad3c00460800d130ca4b8809001c3c800320800821298b1c8018b31e3c000c055654001608c94000060800293026ab480cc0340a40012080083340981881ee0bf7f4023a01e14803280801945000a6880980804555006148801e08013af28abb480362b4f00001e08047bf0010b4801008a0dc3000054806c6f365400060812ef500024080240800abd281e68801e5e5ec40054d07f94001460c9f4005406cb6c002802c61c00da080172309fec080ac084eb5d0001f88014,
  0x8019ed0f98dc802470325400060807a7d003ee880b42eab200018080269f0014d080f00800a9f0b2170800c080a021000168802aa04a0c0078080178d006c248006081c71b001a8880240800aed002d608062080276b004c1c807e0803491000520800a080c5ef00348c801a4c8938001c0800c6d05f520807460960801360f66b4000c2273c4001e083b593000078801819198800380801a1121aef880ac0800f530213c083da1457ec005248f288001e08011ab0016bc8048080307d0027b48062084cde3000118803a084a2c002aa1fa90003c058bd8004e080001f0c58d4804a08024190026088006080023bce98e4807006e0dc022808000ad0c55a4801208032f90026e880620840cc90003ec802413245400060c5f30008408002dd0540f8804c13d730006e262f94006608006790705f8806c0891f8b0000d08034080002f128b08802c080046901ab7080220805fcf01cd4c80b6,
  0xbd3571000004808a08006ad06d448800a080098597bb3480e66733d800646b913000180f7860006e73d02c016c0806899000594805008068e1000a6c802a033d8800183e79c8004e0800f43106934800602fc20007e080c4d3005e848022daac60034e11622c03f208007794b05e0804e080025702014c8046081d33b0000a8801e421f5c004e08000a70a3b608002080aa39000a04800c08003050a8064800608004b10293d880480829dcb0001d8803a08041b7000bf48008035e3400520804ad5042cc08048030f90004408051b900084880120864b7900022481ba080411500c03081b6080e7f1001ddc802c08ce0400940916e9f00003c804a46cd30009c131d98001e0800b2d001cac804813118c002e081e03b00021081d60269b403a808004270047b4807808002dd0800737005c5d0012080118301f3a080300816439001f40802852b7500002037cc4000c0801c9915770c801c,
  0x800d0302215880060806449013434804e08022b7006cf08066cb028c000808013ed015f1c80160803497019c08805a032514001e0f8c2800fc08016e5002ca080f216973c01bc182d34025c0a884c009e08023c9007f30803c08156950028288016080051522d5d4807a0835880010080243d0019c8800e069a1c003c23b2dc003c08000c507013c801c0802f8100284480a20807b1700bf708018080801d002220801a0801b2304fbd4800408013af0078e480540800d2b04e99c827e1ba94000660800da3005a0480104be3c4004808013f90350ac803e080b7d10054b880160c0f3c00060800329018c90807a086419900016480dc081c49500045c823a080122b000db0836c080033d05965880242fded0000e491d74004c080753b00027c801a0804c0f004448807809068d10000288048d7fb780070080029500a21880060800a5709467480263c5ad0001e071d8c004808016f9000adc800c,
  0x8005270302a8800c080023305c4e0804002d8a000e40800dcd08728883f008051e3026ef8801e085d7c003e08000e3060140801e1abe34003c0801517001b6480340800ab569cccc80260800cb3960f0880660a7624008a08021c1000fe880e8038c58015c08045d90012f08008087aa000ae0ca05b7000004800a17c4f0001a1db58c000c0d8d840042d7eee0002a01e49c0046080015b01c5c0803208059750004c480700809e9500062480f20804c670005a880820800bcb0102e4801aa0bd6000ac14f568015e0808a4f002ee4800a046db8001a07ed6400d2089fa4f000020816c0805f3b0006a8826c3379100046081caff00063c80200764ec0030087cfdb0000ac80484c32c4002e080028d0062e8802608028ed00280c81ec080111509dabc808a081cc970013a0800608499b100011c809403a014000c082bc09000a44804e08048ef002598806c0803afd005be08054,
  0x5649b4000c0800cb5010cd480fc0802b3f000b34810208012df0343c880e60801bc501a32484740828ead000104807801c9e400f008e44ff000064800c08001f30073f4802e080006d04b4e0800608096e500368480181e00240078909edc0024038b8c004e64c770003008000f10e10f0808a02f19c004203f4680006083841f0000b4805c08ee8c00481853b4003c0805cbf015f4c803008000f18676f4805808007ed02bfd48020080a6d5002bcc806c08003f1058f848066287428043663eebc022808000c72a9c6c800849c03c004608007c90618008072080636d00284480cc63df2c000e3c006800300801ab11a6738807003b3b800ce27389c001e08050a1002b1080a243a4a40028080061708a78c8008080ac630071e4801806565c002a0800eb91bd408808225c17c00507665ac007c0eccc40038080624b0008148024040aec004e,
  0x1af230007203accc002a0e24d800d82fb68800dc2c4ed0009e176104010e08c1d0b00003882a429241003024124d40040080010d08002650201cd000e761710000c099328001008004ff08006530039a90012080041b067bcc805c080914f010234808208000250902b8800c0800f950036008020031e400046080118d03c0fc801e0837aad0002288054080b6e300201082000802d070a57d081c20804c550003d4801c080064100c3e4802c03008c003a081e4a3000258800c074a30003208038530056d480121a19b800040800a93008fa08054080061f39439880140807d9f000970805a080010101a95481ae080467f0045c0814a08004a30288e4800e094ad5100001080160f069c001e080472902ef388026080582b02b9fc80100800dfd02f4fc80200804cf100042480de089af4f000040811403416800608fbe8800100800cc70129a880480802f6f02f89880500800f25014cc8802a0800b5100aa9c8004,
  0x23658007439d450005203f17404aa08002f90cb41881200809e2d000dc8802008001a3010678809c02e90000400800a637c2780806208007e10033148006080018d054170801608009238790248026082588b0002488006200000b30835cc02408004e1017ad4800408012d1001fd4802c21ccdc00b408054eb00086c803c0821b17000fd480601fd9b400240800ac1004e5c802ad68b080076080003d1cdf7cc01e080013d07dbe0800e0800097161bac8040035ae40060a6ad6c006c0800f070377c48204280404073a0800463006910800c08085f900b428802808011a11314d880180536580012d247c400121111b000620801c1300188c804c08034ff0067bc805608012310042b880220956c400062c1618000807a888000c02f5d0003604a414002e079ba800443406400048055c30003c0800377b17b2880ca08000a7080024b04d34d00fc849624000e,
  0x2b9d540022028e900030080076106ced0802c052dd800885675e8002c703b70002213b4d4005c1e3df40016075708004e0800133080015d014d0d00840803e6300e3dc804e021d6800c2044a64019608005fb67270881ee08152a50005a4800a2420b80006d3bd8c00d4b9618c00522d489000a8080005902b560801e0809fc7001074801a221bf0002a6f23a401a2659da802e8968aa8016a083e1470001ac80120815e590013f0800a08000350eef748008064564006c08064f10248b48060086041f0000d4801e84f688002217250c001406bbcc005a080047f00d8e8801008007d3015e588092080e25700067c800a86e3e0000e0888cbd00001c80282c7ec4001e175c68013a3e101c001628000071fe7f8802c1004800012155ddc00300811a3b00274c8064080002b09bf64810e08012530025f880c0,
  0x82298b000080801808089cf0014b0806c080181d000f28800c0802287042020803a08098dd000564804a0800c7301c55880240a5910009a0802573002a5480f8276c8c008401f6c4000a0295b0003211360c003608009f7008800807c08000f10b0cb880120800b7b0ba234804e08029050a2b58805a17139c00201b2f7400342d4dac001208003b901b73880c61196040072080008b01bd98807e08000efd77a14805008051490050a4805e080020b05700080146531f8027c080016f00a9a080ca18603c00121f46e8001a11008c0046a3d9b800243247e0002a092f9403c20802b6d09fae880b80800c3100913881b801e4a8001804fc88001647460c008c0801105000efc801c08756c7000054800c08b5fa3000084800e080035f0081688010081d8a90005e881520814687002884801c06651c000e034f90006003da9002d01888f0004e,
  0x8035c3001054817e08021130024c080480808a77005c7080381fcfc0000a0811e730041dc81940801a4d0011b4841e08008e9001ed88002086276d0000dc8058578784000e11fed800a801db28002805926800720800293080036d01c65d006852a5fc001608000fb086628805ab6c40c0008080092305474c80e80800a3d2c0f4c809808003c701613c81fe0802f4b0072088064080a283001c5080241487e8000e081f37b000284807008073df00039c8042080018d08001cd00d36900480800c073d44188024c030900020080a6c10064f0805e0801615006f2480183574d4004a08015f72d8dd0800c083c18700008880460802c39000b4c801a074c48010c08003970086a0834a0ac9f40004080166d001a3480260805d17003008800a083ec1d0000cc802402c4cc000e6559c000300811c77001d608054080611b0043488010080028300f7f8837a0800bb90bd57482b6aa9d7800181be178007208006fb09bcdc8092,
  0x1d6418000c150ff000328917e401ae0801273068cd0851008002950062708098347e60008209a6b4500000c802459ad5c0006080348b018108801e080033d03de84804208000c50416b8800e0800d6964fd14801e022810001e68388400220905dfd00003080200800653bb6610800a03717c00800800a13001834803619f0700012087c86d00008c801e041b90020208000652148e480380804dc902ca4c803a02b1b8004808001b100f1688032080006b060824816c081c17500017480800a93dc016e66ef8001ce080835d00094c80e42adb340132021838005808002a10113e8800c01a370001a0800175080041b00f53d003a129b58008608022ed000cdc8048bc201c00120a639a100000880160800c9d009d148036078330001808003f509f84080248cd708002a3d0e3c006c0804ac502eefc8024197574003021228c00ce02b2680066,
  0x8000976a3e708034080649f0003a8803c0803901003ff080144d94b803cc08005cfc54110865a0547cc001c08054910014c480202c34a400482f71340078080513502bd4480760807c37000258800c0800cbb2bb0c080060831f7b0001ec801e0801a511ca748800208000950c88fc800c080378d001c64803406ab3c00060800107080037702d1690008283238002802a4c8000c397bf0005c08005b39dabb8802808008cb00ea18801a0800185037804802885d19c014a083ddcb000210800e1b724c062a03b92000c00426a0006401d3e800060802e25006ffc804236e9e800120fd524000608008232e5ca88060080403f002c28802408005156a3a1081a4022f3800320813bbf000794801e0800ae7081ad880483042b80066d8e3bc002408001a304f89480520800a9f052c20802a080a5a3002f34805a08000ef080041903f199003006f5280038aa8f1800180801583007c488028,
  0x8029e300206480620819283000128804202663c0018080124700e26c802e090925f00001880241b77a0001e02214c00ae08012af3b85d880a4085c400012080438d001b1c804608005659b3f7080780805ca70085208002080128f002354807008016db078c548050087a2a90000d480100800281009c548062080136d0c4988805a393b44005408090e900122c808408009eb006f4c802e08002c5c51e58811a080029500668484680c91bc026a0ca02000380eb6d000540803173001328800c08001fd006ef08054088b1030000b88004722ac0002c3e6608001e137f0c0060254a8c00902ef28c00ac0cc0b400080802b4b059d2c800a2ef290000c10be880044080110500d79080120803259005b54805a5c11d8006c2ef280003610abb4002a080d96d0001c0801008004d54d3be0800888b77000162c89a400260478b80052080030502d30c8032,
  0x8000e90af74080080806187000950803a08112f90004ec804831b2340002353f4801122f4dbc00a20800119080062f00dd41004e08426070000548038080151700ea64814e85087802dc0800a210907e0804e02bf740014082bef50000ec80240815bed00011c80dc096b5d100000c804402514400e80803dc10018cc81163b4998021a080152b03adf4803208006f17d7580801604e2f4000c08020a11125cc8008080941300059c80120269f8003c0802c59010bd0800a0c1e6c00300801d5d0007a480320a7e78000c734920004e11ff3c01505739a4004c08002930087b48090075f9c018608000ef015d208054080470f030468808c08096cb00dba081cc30ef88011008000ef05a6b8837019b01800ea080a0db00eb5c80080809b9f0022b4800c081a22d000934800608008f91511c0805e4e0a4400680e4a6c00160883d9d000078805012630800cc08047e102dfb0800a,
  0xfbef00028080402b0122a0800c08ac8010000a8802a080244d041afc800e0814f4d002e28800a0800373009ad4804208007cf06d2c080ba0802a2f003a5c811a135d38006e05bdb40046308f10000608021dd03f60c800c080129700120c800e080f503000770805e08124130002c480060800bfb00e6e8806e077e5400285e05e400620d5248019c080e7e9000180815807cdb0008e08200dd0001a48036443e380024080009d04ce0080620864a2900003480240801f3918ba4c80d2080028302d6b0807608822af00009c802a01c470004e067ca400960ad8f800660833ddf0002f4805a0811c03000ee881ca0802db302eed4816e080010f08001c1018299002a47e2bc003407f4ac001e0cb820009e15cb74005814c4fc005a0800925001bc0800c081321f0009d880ea657744001e13c3980060072858006808527ad0000b88024080201105bf40801e0806ff50072c48022,
  0x8000e5080033704cf2d004eab6a6800020804679000c94803a13ad90002a300000396dda480a208011450020e8802440ff50001a9870f4001c080afcf0035dc81380c1adc00786de47400060a6248005a02763c009014667c00b401d43c010e173100002c0818683000c388022085ec8d0000cc801e080625300ac98802008009250055b880600c6188001c081ccdb00009080364ad6e400380900dc0114081075d003a0480ba0aa8e801ae0800469008c6482b4080018d345484804e0800515025d78805832080800185859780078219b8800ce080019908008db00ae050154080008961995c801e15505800140a4e60000608024df024cdc805e0800e8f04da48800e080079d004edc801c6e59ec00ae1ed3080272080004908000530441c5000a0800c95001590800c04ecd800487ad1c800680d5e180132080a3e7003d9c82b8080017f054f4c805a,
  0x8099c7000e14806c08011a50089e4807608c48eb0000488014d0ed6004ce080134502fc548042081066d0023c08012080097703b0fc800c083b1c700040c807eaaae38005208002cf00870c80200bc6d4001008008db382a3480da036310004001f5f0006c08001190642a880b60809a7f00023c801608008a5057660803224021400b804d51400ba0800de50bf1d880e404a1300192081295b00075c802c2c440c0060080f38b00220c8058080004f08003a104a61d002608022e500093880220994ec0080068b04002a01de00001004362000200a382000300802c23001040800c2be2c8005a2b27fc001608003d70933488012c20fac00620807bf1001d6080520800b9914a6fc80aa09fe43f000008801c0c9db002de5eaec4010266a15001980807b37001f40830c08013bb08dfb880367a28040012080095f00abc8800a0803a15060b34800809fff610000148028,
  0x8006530e3988802c083a50b000040800c08003c70041d8801c6a2f30000c0800a7f004b18807401b8f0008e051ef4002a0801d23001800807851bf1000e40464b8009e04cf54021459715c00920801c3d00224080720800f4f00151c802a0800407009bf8805a08071c9001a0c805ea207c80146080144d0c409c800a051288001e2dfaa4002c02cd4c0004077bd4008040022c00ca140b08039007561800080800ffb135fb8808e02c3dc000e0800905002f6080240a97a800ea0800d690148b4804008001df021294801e29b6080038080a41d0020d88042080592102e3fc805a1233e000060250940004082426f0010bc803cacf1c401c20801a350062d08008121f400060042280005a03314c000c08188750000dc802a08009a3003260801608003fd00df8c8072080028101d2b0804808001cf015540806209b39d900001c8018,
  0x3d6a000101edb00007a080011b0354bc801e080014b0e5d30801c0802903033b88807e080019907c41c813a08073df00069885fe08003b9c89bd481b80ca861f0000048066817f7000060800067615c74803a0517b0002c08013671bd2e8800c0830f8f000100802208089110103a48024080271700147c80d80805a290067d4803c03fad4006e0827c170007d08004090b58001e4af8a40078080baaf0002c480bc0801b252029e4800a0801db300093080120803a5b000fb480266239c0003c233128006a21db24002c0f8abc001e01c4e000100865b9300024087a408000c1080013305c7d90066080919900093c80260800277d8aea08028080258d03a4d080bc0801d4b002ae8800608011c3002c2c80120820fef001378800c080094d06ad908064084868b0000a880120e9cac00501debdc0010085ee5b00006c804a04271000120800a3d21a78c804008005510036e4806e0804e5300bbf0802e0800dd30078b4804e,
  0x80071f022970803c1a7f9800164c6554002a024fa8000e084d6fb00005c80160800b3f00753080143bfe480046029784002c0560ec0010080062b9c91a48012034f200014af772800280416e8004a02102c010e09cdb3d000008802868ac7800427a9c04002c5c3fec005a0800ce5003f8880945cd2d0002a0800679064eb4807408077ef000e5c80d209651a500001081566143ec0082080015d04dee080182b6cb000800800125017ad080660801393086dc486ca08098e30009f080300800b29001950806608002f900a314804203702000480815e470011d080020800515060a3c801e08062270009708016d5a9d4003808008c304dc748076080043f02a6a8800e08000e90800209164c45001e02a250001e3ae9c4004c0a551b500000c8002080062f266588809a933cb40026169cb8001c0800359259fe0800215643c001008019b50058ec800e,
  0x2b096c025c080b0fb0001ec801e0802d070059408114d814b805b4,
]

theorem S0 : RSFrame.seg 52065001000000 52065001997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004541450105551150411445415550400451451005451554551440410511004415440510540154411455514451441451450501451410551451155451054455451505511450055445415551055451455015451450451405511550554014415014541451451411415450504541450051551154411455451451554555045010051441550055155551001455440110551444415451504450510515441451451111454451454551151411411515451054054451015451555551451411550450555445410451054511455410551511511055551451551450451015551000415444150551410555415455551555555455515551455515455554551555555555555551554555455555555545555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065000991808 0x0 D0 7649 = true := by decide +kernel

theorem F : RSFrame.finOK 52065001000000 52065002000000 52065001997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004541450105551150411445415550400451451005451554551440410511004415440510540154411455514451441451450501451410551451155451054455451505511450055445415551055451455015451450451405511550554014415014541451451411415450504541450051551154411455451451554555045010051441550055155551001455440110551444415451504450510515441451451111454451454551151411411515451054054451015451555551451411550450555445410451054511455410551511511055551451551450451015551000415444150551410555415455551555555455515551455515455554551555555555555551554555455555555545555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065001 * 1000000 ≤ n → n < 52065002 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065001000000 52065000991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065001 <= b) (hhi : b < 52065002) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065001 52065002 RSData.cov b hb hlo hhi
