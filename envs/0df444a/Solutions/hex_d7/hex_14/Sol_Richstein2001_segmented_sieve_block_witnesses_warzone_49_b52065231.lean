-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065231
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:10.93954+00:00
-- url     : https://prove2.me/submissions/58842c9a-66f8-45a7-8a10-aaf89dbbf468

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065231. Every even n in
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
  0x4512b000220800ad900f7ec8086080952d00f020800c08044f9001288806a080031305b4648048096eac006c0806c2b010644805408009ef041e2c80383d2f34003408151db000174806e0808f990109d0800a05540400264d9f9000a808037f1030140804208008cb005d1c80420abb08008212bc7c00780b66ac002a0c1830000c080336b05d37880ec0800065201e8081ec1ce838057603b344010e08085a3000460804608004cd0084e4801ea4c388000c0803a4b000540803e082e2710000ac805e01d568002c0834ecd000610804c080019100b80880320398cc00280afdf4001e4a7318000c080325d022a1080083b1680000a08004d50377c4806001a7540068afcfc4001e080387d002360801008006411b5b808012080085d2f91cc8026c69350003678766c0022042d20000c291648001845e538003ccd89601614,
  0x68424c00240800e950019ec8072099090009e3c42a4002ac34360004604b11400840801e6d080244800e080794b00049080240800fd10035388006080b7d30004c4803001aa640042020cc8001e284e7c001805c39c002e080195b00f8d080080800a310e01208076083e58b0005dc803c0806283002a6c81da080019115cb2884e80814263002878808a03f18401e40805b6702115c80fc0835b3700027c80180800a9f01a58c800e0220b8004208035c3000934805a08000530800067067ba1400a1a1b940014ca7824003c9d6cc4000408019db033894800225db600012081143d004fb480120fffc80082085c2930001a4800c080f7bb0062f4805c087a0f500004c804e17d598010014ebd8072808003fd040628801e039b5c001e080025f10a3608054080134f000fb880280841ce70000d8806c297b70003e0852c9f00007c8012065470006608c723700001c805a,
  0xb934001500800dab01f7a083600800551206e20816e08002f503e334803e080c763004d088016080a88f0023c480144e5704002408006850096d4805e0800035080005916cad10066151c8c002c1279f4000ab6ecc8004a080180700244c801e023548001e0803d37007234802804a79c016a08040db000698807802c0780018080b2c70022b8839a0806443009984804e0ab0d8003c080008901d8e0800c1000035642af880900c9c7801200f13980140162118008208000ef01f8fc8020081bd01000d7c807c080109101ead4800201d1c800f00802b310223588058080353b0257e8805c0835a970000a0801e01acfc000406894c00120211980020080028301b518801e08029750005e4803608029650122b0802408052c300294880ba0800aed0058ac834c08149050003e483060803b2d02925080028f53f4003c08323ff000154800a0800ceb00d3e080120801979006c3c802408124090004d4806c,
  0xa4520c005c08069b50115ac80300f0b14003aa134480030098568000c02d000004e084abf7000084802c044f4400ac0bc1fc0042480f30000c080004304a418816e082eb31000ad483ba6e01d8048e90e8c40052084bddb00007880080253d8003c337d80001008062e901f2608018026cd0000602c2d4001469e74400306aa4ac007608012d1282210808c08005b30053988022083b13b00066c801a081d60b000460800c0a7cf8003c0802af1006f1080420839e6500064c802408038c900142480060811d650031d88030022e28000c02c240001808017d5015cd08040090d50000e06878c0028042a4400560806377005f688024080061f25f550803c0803eef000638822208031c7004e5c80640697440012658758002008423800662b02bc00b204ada8000211275c00d008000e508003b902952d011a,
  0xa995ed0000088154080107300c0c080300801d5d02c6a080440804be3001768802201d8a400740800469097c6c808208000c518de4880ce080125f020eb4814a080bd3500053882bc082791f000600800e08005db01c4a48042c066a0000622e37c000a08018c1034440810e01dfc4003648265800ec0f8a20011208003d108003f10067150018adb46400424b883800360800757baf54c806e04094000280707d0008c0801a21071d28802a03d7fc00be080004908001af14a34900a20801b250826bc8066080189d0018a880b0083cf3b00048881d49a2a1003301000035522e30810e74452c00100801f1b01dcf4803e02ea0800760a7e2c006c03918c002a080000d0800067388ec100f208083d500bbdc807608016970078f080621d85a4006a080586d0095b880087655a8009408019fd01de20806609b57400420bc3d0000214f44c00b408290650000648046028398002a,
  0x8015d7007540800c08032b3002ed8801e0196fc00540822145000bec86109bc724001208000e5015f00805608035ef00ed3481f208000a708001b706d031005a8d82b40048068cbc0012031ef8003a0e2284000c049434004258de980054080007104f4d0803e16e7dc014e08068ed012ac880064bc7a4002608022870022a080162bdb2c00240914c4005008029e901151c801608009c700cba0806208001b103113c801c0473340050081b4e7000e548088021bdc000608cdb2300007880e0033e480274080006b080051504494105669577040004080001d07997480500802fa500196c802e715a10001a019dd400d00a8ddd300000c800208004b1c83d68802a0800175055594809c05643400340884dab00003c8032081124f0049c08016b5dcc4001e0800f67001c38801a080050316d11c802208013af0572a0804805c3d0000e052754006608078fb00039880c0,
  0x800653048a9480ca8d3fc000f6080029300e97c82a20820d6b00083080960802eb100d40c802e080050b08007450036490038080142100cec880240266b000344eedd800260803db50009748034157614003cd7550c0026080084106563081e008005d5027f108016080770500024c801e080018d17371880da24304c00b2021a50004a080081500cbec802a18941800043d80c00020080006708004d509c401001608016ed0011ac806e4549e8006408000a3036db080326ac5ec00b408969c00d00801efd0cce3483d804f464015c5524ec0026080041900ea10803a03c7ec000e0e4c80002a0800089035eac80640c0294001e08008272947c8803c080075700f7b0836e02c87c002855194c001413d6a4003c080c10900119c80060800257014048805ac2e5bc0022642ae0002608005cf7bea94801225eeb0000a080007f02e14c80060d8b100008,
  0x175da8000604a4bc0096080067f131c908010171d5000242b49b8005410f1a000060800d8b003ad480a81a613c00200baacc007626d1c800f20801e8f00355c820a08018e50012e08028080a8c700add0805a11865c004208d408007a08052a5012fac808e080002b0ae8e880560aa1c4010e0810a83000b008018021670002e080010f0b3e2c80420815ad9001f5080300803af3001410800608060ad001aac808c080041b004334800a14aa080060080121d0036188072080078d2f0c7c802a05622000620801d7d03bf54800a28ed68004808005990641b8803c0800209016080806c0800b7b0041e881d0080253d0079d880300805d55017bd880400b35c8005408001fd37bd808002203e2400460800e570f5910802008047390005908006080594500181480220801c8b18f960801e08046250087cc80f6082f4530000a88066080141b007ddc802a0f7278005608274c700014c800c,
  0x2a8d0006eaeda5402b2080028714149082ec1cac8800bc080061726e300834008004270a098080b015c76000166ad84400200801951000c4c802e0800bc36ee2788024047490001e080470f013d64806208292990001f08016080134f000b948024049d7c0050084510900008c8022087f17700004880180800aa9054f78802c8d7210002408035b700d0888016080006b08000a7c0e25d004a121f5801002dbec8016a214c640148080033b2229b480c6080d811000648802403c9f000141856d800be4457f400262a9d0000640808153000a68805c0c938002bc080061f04dda8801208008e90c07d480ce520e28002208017b925e12c803ea8ee8800068540e40030788bb400a608003a10091b0800e19c414009a0800d3f09258080140800335050af88084080310301759080a608004190138e4817c08019990023b483240801f97009644801002385c003e,
  0x808021000dd8801808006a1154048803c13ec20002e080172700965480981c834c001608250390007c88014316540008808026c3005d30803ebbe82400040b067c00080816e07000184800608030a9001750808420c308005408009350043a0802432246800344862d00008080023308005510125210012089afc10000448084081068d001f04804e08002817a2fa8802859ba88002a082cd8300012c8002069970003a6ecbd401b214b34806cc0801105013fc0800a7a8374004e0804ec101f170802a08040f902d4d48006080008308003770991b100120800a1322bc24800e0d4b10001c2f54b8000e48124c004e065600001c08007e112fa98801e08124b5000564805008e89f7000014800cd233bc007008072a30014ac80420808fef0004b0803008be0a90000308002080783500ec548106080011592eb008044086a67f0001b8803008260990000888040316788003208091610001fc8052,
  0x8001391c99f4801607dc400006049a7c00362ac73800b09018b8004865c22802da368184000253cce000fc0800d1f06527881780801db70009d8806808002331aa668803009d50fd000008849c08005d50431d080d428daf8002208020fb00e46c80060ef418003c0287a0001226427c0030080052f00837c80181977e40056080089f83978080520910ec013404ccac002208004c7041c10804451ccf8009c08000619ab890800c08263470001b8803a08007d300c81c80600805c4d00249c802c09230c0084180000b77fd1c81200803517000aac801008c9715000024801405f75c00580801b6b0601748032c20fc8009407e9000168080035f1612508144080028d1155d880565e144c052618d950008c080276d001c88807008001e700d188805008003d746ef38803c08001150240e0803458d718000808004cd131f7880040803f5f005160802c,
  0x4c4c401560b946000c60806859007884813206c510008008049030039108030080c12b000550800cd7c948001e02725c002808036d1003cfc80080548e40094080485b01f3a4801a1ffe400036080049d01d3cc80661f0748000a08001eb015054800208004fd003ad0802a020fec003a0804423000a388014080395b000680809c0801f9d01b248801e1ed49c0006042b0000120812db50035a4801202f828001e080028105936c801c0804429008094803c3f14dc00140903b4d000044802a74df10007228cebc0010a8b5ec0086080162503f7c0801e12ae2c0072080337f003560803c3a9b0801141f9180033a01b2c401bc08001f7018e1c802c0ca3aa9000004800c0808ee7000b54801208002f5005b008072092ca61000044807e080727f0003e0802e58c1c4009e1ccce800160815dd900069c801a0292e80004502f20001a,
  0x801d230d6584800608005ab1f1730808a36b724005c02630c005808d381900005483c80800f59308dc483662ac628000a0804847012264804850ee6c007a08079cd00812080640801c73013278801e08039fb001344803c3b1bdc001884582c007e0801f7500d6c88090080092f01f6c88024080016f38f7308054082b2890000a8807408089ef0002c080b41ac828001209f82c002807fe3c0014084a0a7000074803a08007d30043f8802c080fadf001f10802259511c007a01ecf80036268754007212963800ac094a700096080035b02b3a4806e0800ec31acf48805e0800883005b448024080028312960c8062080094d0551c080100802f83000ae0805408178510000d8801808008a50028f8800c1b6c90006038685000c8144e2000dc0801085000e888342352dc400ea080022d0ca6508018083be9f000060803259cf8400242f4bec000a08ac25f000060814a,
  0x800151bed0ac80a408aec6700004480540876c510001ac802e023670004406ac880028080394d0004c8800203b884000a0802c8100a020801889bfb000020813199001bbc80360ab8c0004e08004550800593007a75000a07a4f0005a180b04003e08007f706c1a0803a10f8b4000613fda0005a08000d30132fc80b4562bfc00540800853001b0c8006bd6150003c075a3800cc080152b016500802a02aa2c00960800257025c8081580a2e4ff0000108718080023b042c60801208000430b89ec801a080085900a088801604fc2c0020090085900001c8048081557d002e4c80420800dfd005d988090c59b88003c22873000581fa58000ce08198cb00097c802a08000c18e5670804611f3dc002a080078b24efd080060802c090591cc802c08012cd00f82c802834c2840032080457d0009e8802a08001b7022624801202d520008e0199bc0030048d440024,
  0x8001cf0133c8801a317764002208088850043b08056619c1c0012082a70f000800801c25f0f800260676cc001601aa90000210001a50e7b8480de08005a72338708042080ff710009ec805e0827f59000ed080740d24d8003408000c14dbb0080b0080045525a2a0801815b5f00006080056532dca48054460bd400166b5950021608004e104c0d480aa0804bd900077080a602222401b815c90401e4a218e4002408328c001408002b300cb74807c052c8c01b2080139f0031c080c00a054000061495c40076019f9801260801ea100921c804204eca800021513b40012115bd0001608005156dd6ac8020316d5400340b265c01fa036cb801e00801723001b0880340802a8b02c8e080d40805a17001c18813c1db1400008031df0005e08008f55d804c8380087cf310000ac807e0502d8001e2d20cc0010,
  0x80040f1911288048100538000a2c9e5c00ba036150000804e8000004382cf8007a4ed3e4001208023dd00ffe0805253435400361ac310007808c160023a081a9f9000bac825a08257db0005c880400800fa7041ef880060802753003804800e042ad00010080079f0a02308008145ca0003c02e3a8005203c654018008003c71e7674803008004c10123e48092088ac97000040803408023bf00a0c8802c080007108000f102398100040800a850070c8835411d87000440f981800180801c550045688006329294000cc0c7540018080ac15000a0480fa08001af0152d0801e01e0240012080202d09eb508002044c5c001830844c001802dac4003008027770022c4806c080107900401c80060bdf28001e080052703691c8096125e600054080059f14be38840c08001f31495e082220807aed00030c8012080aec50030788032694dfc0046,
  0x8024170016d0800a06f48c0066083b6bf000450808008000bf863f3080b8080243d002340819a2c9c740024995d7c004e056a0800640224a0001e069b9400380805387000f7c80403d3df4005a080004708004bd0cc001028402085800d00da688000c0805aef013a408024029f88005a0800509064b84806e13b008003c07f9d001540848eab0000488018080020908003a9035da9006208025ab0b67c4800a08005d5122dc08014080024b059b288058080007117d5e8802a080370302f72480200d777c00ac0800151047ebc809256fc4801fe0b0a7c00fa0842c71000078802c25d5100010080150b0c2d30801209e684100000c801a080bd8f001498801008028c10039a88104080b66f000eb0840e06a6340006053bb80022080312100333c801e08011a102740880480800071020f588054081b425000b1080320a888400640800b99056bd4807245d980001e08007eb02cbec800e,
  0x29f04002a03c21000f808003b3080059f008a21004e0803029026c24801e8615080052080006b23cd3c80024c9c600076210a5c003c596fdc000e080397d0003e0801c08030b9002988802a2468f4032a4b33c0018e36b0a4010e080995300d97881740334600054080108500261880100800d8700301880e6a9f25c0022080a81d000a38807208001d324033c80200814db30010c4805a08014b700f7f0800a72614400360801693006c30801885074000600800b2d0e5c8080840800089080016103220900900800925020b08806e80c47c001203b578001208014d52b5fd480a207df9000b2148fd40234080c575006fe481ee0c7888019c0800059069ff081ca20529400ba2bf9d800106485e80078ac32a8004a080352d01ad2c800608009ad089198801e080275f0006f4800c08003e5004444801008002814e06848036080028704c18880b008002592cfd888084,
  0x52964000c71cbcc009004c4bc001c08037f700101480140d7594004c04548c0024080003b20ed7c804e080028300ddd080020807d3300082c80580a8bac00200559fc0102061ec801c808015492aed0881ba0809f2f00047480cc385fd4007255e4f800840adf7000b44d4c4800a8056f2802640800151080026b01905101b60832297000264800ea89bd8002408000431c2d4080040800883010a58807a92833c003c257f3c00240832701000154805852f9d4000e3d2ba8007610c7dc000e0800493718490800608000b51e44fc801e080125f0fb158808408014e73627e080120816a2300026c803c088553500008c80460806dc3015f188102100004731695c827608011470020e8816408004c12d2980817808012b9002670809008003d714ad5081dc0802303000e3880360202b40024080637f01c17480180800e6b248d7c80420803ec30018b080e8227880004e,
  0x800d1341deb8803221760c003c18b27c0060084726d00047c80900800527035e6482940801a2301591c811886bd64026c0802ba303ee1c802208012df0dee5880120515f4008a1dbd1000020824997000104801808bd14001c080077302f43c800c51528c00ba15a518012208077e900bedc823a13948000a80800d010024b080169fce640032080069d5bcde0804e080b435000314802e080055d00544880060800071557634800e08575fb000080801008001a31152608048071c1000145bef98006a08000ef0290648006080035b0800853004cf9003610af1c00f6080170f082a1080180804b070039c080660801d0900f8ac807a08001e7940d8080b4080290300140880947d37f0012c0806c91008e08838608000f108004c1037995001604116000781f94d002a808125cb00062080a00200a000b002f08001e016e7c000282d2850000808063710035e0800a1987bc0014,
  0x80184902c1f0807208000ef0e23bc803c04b6e40018bf082c00020800853013f60801c0800c9102a88880480af488001808008330068e8805408003730048c08068330cb0001c080118d01afb880260810753000134800462d6fc000203f86000be9c38340038839924002811e284000e0256280028093d680008134618003403b640009008002f5173820800e08021950023bc808e08f97c9000018802408006070041a0801808015430270908056080010108002ab07966d01180800ed102cb14855e08002f914f62880543fd0b000422d11ac0032080fc6500068880060a0840f000014804602fdf0009e08bd0c0114026fb401d40804ce700038c80168313a8002c0840c610002e0803c537a88002e4dcebc00b45a132c0024080281f00e7cc800c080021d10842c804208003b300e40080206f2d40006c09dac8000a096ef4001e,
  0x80074b147618805a09780e100000c804208009eb8438708020398bd000120860b3b00006480b4080251300e894812008027d1000f0480720833abb0000e0870eaa00a4009c06769400240646cc00220812a85000240804e0f042c0024080038f4bd26c800679daf00006080868700173480320800f0d04b820803a0804b0b01bf9c800c086946d00003c806208002a584d490804c0801a21001d288024074a9000960800a970132548050080307902c1dc802a02bcd000a808005ad12bec0805201ce5400420800cf101f9688020060dd800580feb6800180800e8f002178803c0800067d9fb0080b00800d690032e0820a794fb401b6081da05000da0831820d230000a0816b4005a084d1e9000168804e080067f02331c804a0801fbb04799880100800923002a18802a29fd9c004879b18c001e8ba6e8000c08008230539a080324fdf2c003a0802e1f0154988012435684005a,
  0x39830800420801369002bfc81f2080003d0d0000825e0803e1d00214c8528080a8c10039dc800a05f76000187d8950000c080094d045678801e035e44004ea617c000061f398c0006a3aef8006208019b50027a48066080a9bb00d4a880ac0802a2f0663c08006084711f00009c802408001b70b8a0480180800409d219bc8032c80918001606f144006c0806e8900a1c48020080294700ee348016080759700bf28801a0c805c004808574bb000064815c080675b01eb0c802e080048100c0f0801801e36000500806f8f006ec082140deaf80200080226300b55882320823add00057c810808af2e300005480605a13d400381be0cc0094080801d000864803804aa04006c95b22c003408ad63f00009c80540802eb10054cc80840500dc0002025088004e082dba700094c800c0bc2cc003a0bcac0002c08f82800580801183001638813408042070045108004,
  0x802f5707eba8804e0aa594002849379400020801dd702d6688004471ba000a4080f02f004418806a01995c004a080244d026bd08034093eb800326351dc001804d1f4001208aa3b7000070803019da70005e69addc004e0800d2b029d788014214c90001c0a84f80002080357b00b25480b408023c505d014808e08012b5008310832a08f724027008007b50fbb2c8384081b3e900024c800c01bb3400322c4e08001808128a1003628802e08005d501917c8044080082903ba2c802402602c004c32b194003e0800e35057638800a3d74fc0008080002b080004912ea9500de086fdc3000068809c080025705d7d080664b4ed4000a1f0b300012082c96300009c801e1dd6f0002a0820a29000b04805005b414003c79ca0c00041e687c00e0060c7c004604149000200800241020210805808011c3001ec0809c080110505b5d88050,
  0x8001fd02ec5c804a01a82801d40814c230030b081aa08011fb12f7ac81da257b180168080184900413882d00803c1f00bc7880460801537019584801e0801d8910791080ce03739c005e04bf18003c080900700c600803008049df02dd20800c08013690026b8801a01de7c0010059f7c001e01a3b8003c0800161080061700f48100062153040030091d7c0078080585b01158c8048083139d0001a480b409177b500003c80aa080146f0395a8803408039250007b0803008029c30593d0800e10da9400ee3af968005c08000f1014b60805861bc3001a6245e34019806517c001633d18800380805e73016fa88474086f4a9000050804e132cbc00226534f000480800b7b03c84080300800c5f240a2080b4080060d3272b8803208045ef003ea48024080062317c7748040080617900321c804e08006bb2445f0803e57bccc005815e76c00c86fa66c01060804bf1000d688008,
  0x800b5d06f6e88388080470f008e68814c080bedb0028f08016080e87500014480020801bbf00124080424a278400181eae040006072b00002a748dcc00a2083955100005880105845f800020800581008aec80fa9cb1f00066100016704050c805008020b904ba0480060800233707f3880180800161080059300dda9002e080078b007f44800c08804d90000e480320600b0000c08018ad023288805808018a70240d881020809ba1001c5c806290f340000408002ab00fc4880120800a31008ebc800c041634019a14b7f800dc081546d0006f083bc019bc801ec0cc4c000a0047b80004a08048cd04495c81a2ac1208000622809c000e07748000162d9e6400325a88d0001208086e9000cdc801208004430042b880460691a4000c3ea3e4003e085b93f000248800a04d94c00720808c1d0036f0801a0804e3d0370cc804c080138b28323c803608001a30130088006,
  0x7af9500016080044307a9f480140c934c0004080219703dadc80e002dd7c0004221844005c56dc140072080051581e230802e0800c731a3a3c803853e97c015608071e1002998809c23c6600052666ffc003608027e303cf30805408026650112f8802ca28f3000240800805004c8880040801727000fc080ba03b25c00a2080139329092881440807133002a0080ce197f4403340800515004efc81209cfa5c000c14c2ec00484713e4008a080008908000c109420100081d10700088154c2000600805e7500db6080620d8afc000608220db0000d0801e01e094005a08005d104df60816e08054df00060480125460e0000c0803995013f88806c08164a7001e108072364d74002a11d9e80064a38e7000720808f590096e48032a2ec08002208012af009f3c802a7b399000bc08053f5000358805a04e36400520800133010bc08014,
  0x8043a5003398800408012b3035a30803068e11000207151f0004208001f700edd480fa080187f05d6a880a27434fc005408005c9068b74806c08034f103e1e4801a0800445082340802e024b4c00085e2c1400d271447000dc080350900fbe880420e51c400480d70dc016aae847000c0080040703fd70834e06d48401d410a74400220619c8004e019d3400aa08035810189e88036080b8390043cc80220db7380078264c48000252d9ec001c084bd730001448056080160f013b7080880b38800078081966f0002d080628f83b400c0080257302a01c802808011a5021a5c802a0b5de8003003595800180801a89000888806c0c7a4000fc08028d501285880f008ce7f100004880080212d800281a6ec8001e1e581400140800e8f00743c804c08028f704db74812802b76c059e17ad8000260800c6d0407cc8012,
  0x263e80030080319f00f91880800397d8005248933c025408007c301137480fc0acd14021407ebdc001a047a5800220801a870054cc801208002b34e2280808c06678801240800dfd0020a0801230f69c0026065dd003e8080087126dd20804808377b30000f0801408009f702e888800408000835ddce0803c0802e7900058880140832d970000808064059b380036080010747934c801e0800175807f30811a080112d0102fc80080800f7f5390d48018391d9c000a08058270002b880120833f41000294808c080040f0083a48040080658f0041f4802c1e4c940072cd29b0002a080017508002bd02624d00100dc1f40212081912d00197884cc0800241080034700ca21002c0222e800160a749c002408004a900f0b4800c080ba55007b54804e0866a0001e08001c100ce0480cc03a56c00540800dff00b73c82660762e80024080e48f002b30800c0ba83800180800d2b05f9788018,
  0x8003cb003c308044c0879801ea27ef4c02f60860bd70000c880222ae54400300801faf00144c809e07b868001257724c000c0927693000014806408001fd4d59a4805a0dcd700018080043f056100804a077534002a08016f704d198801e08cfb40022080b9dd002c2880d211705400c2617350005226bd94013a08047c301248880280824995000198806c080015d10e210823a44fc94000232810800f4dbc390007a2666140066087901f0000b081aa0800de70021a4831008018550b86ec813476e634001e083a6610000c8805860241800020801021001504802808a268500003c803651acc80006080048b0206348050044674001808015430be16c804e0801ec70f70108016060d14001e08254990005588042083c6fb00003c809e4059c8002a08016e5009ed480040854a0f0001d48006081294300258080123db114009c020b8c001e,
  0x8618c0012553b68002a12172c027a080042d0216f0800e022b44049e08009f51286a8801232a6c4003608070f9004558800a01ccd4003c0b1744003808006ad0381a4800408003ad18be8c804439ac24000415146400500800bf500e974807c23d75c001a0475280058071cb8001201cb9c004a9e47a00004524a4800063a788c017a4e1db800201401580010080028100aed8802a9821ac010e02ecf800d40802d4d00566082165b4e3c029a08008f5a961808006204964005e080210d0091688024080312d010b30805408185890009788024080045d007f8080e0087a687000040812c0800115256e3880580801bbf01c968807a0b362c003a10e15000240800a210044b8802076df180070972c18008c0435b0002e080006d09084c807e080004908000950c3c4900300800647122bc880440ea2900040,
  0x80038f14afb88046080ac37009a8c800608347630000f08062326abc000c0a0f64010c0574ec002408002416e7d5c8072080059300675080320804e8b00685c807808002d7121c9c801e0803a2b002cc080420807b3b016cdc804001c92c000210b6e800041f3110001e0c0a5c004208001bb44511082e208003fb07427483ea2c8c380176080043f01b67c806c0ca3840012c89bf0006c2d88e800100800b1500190880080837c8002ed115ac003e08010f3524590800a03a94400361aa0f000180800bcb0098a0806003b820008608006b900478c800607dbe8000a07e2f400a8083d4ed000054813e4e6a3800022709f4001e04df18003408001cf008a00802601be9c001605fda80006083ef6500012c809e080016f01b8c08066a65f2c038235b17000180435c00048080159b0442b08018d915800002,
  0x44d6100048080015b080035b0427a100640801b23032ad880a8c4f398000c5d7950002408007eb056388801837450800180268f80002080c385005a14801c0d8b34001808100b7002124815e3aa0e00010080eb81005340807434b1e8000a08006fb1c3f5c801808269a100009c802a080229f0137408350047920003408000fb19a3e880186f9fd8010a46fba4001608e52290000488026248ccc00ac0801087004bfc80320801229033bc08280080024100da4082100d8720012c08023290c5238802c081c8c1001ab0800a08003f5153f8480120ef92800140c4c9000060804025002f0c8072080038b1b4ca0802a080250703e0cc8004215ea400380802cb7000c8c805404039c00061700e003880800397005a3080501e28900064080f847000588806017bd8800381feb68008e0a3e8400e4038f04004408024d904993c8024022dfc001e,
  0x475f08006008010c900796880901efe280044080059f00481081fc080263b013a88802a5b07f4003044be0c007203528000aa0800cb5088b7480940fcdbc00267f10480022080161900152480060801ead020418805a058fd4007808ec41d00003c802a080023907239081f4080060d0038a881966a82dc02180802b31099e84801e5186b0000609c9b6d000014805208014b100d4408050080059933182080160803dcf05f814800e0e2258002a08004b101723c808e080832d001cc883a45fe5a00022087bbf9000024804208002cf079fc8800608001a320c394802a08002590411a8806211e1bc0018b8c1240022bf4fc0000c0800b9b27dc38802c05b39000060802969000c448070080715d01c164803236e680010208187c300010482ee0800ad903b1a082465d022c001c08013190411cc800208001eb017578801008001510ed1f88032080130d135b5c8022080380b0032108050,
  0x7e5a400660801f670092c8801c796e900096080003b03d8248002080080f0de460802e08001250935dc80020801b3b0026c080340800aed00646880300e48b8002a552234001a08023a704b530803623f3a4006c080013909b6548076080040f00414080680802b7b001b10806a080082315b9ac802a0e38c8005008005d1007dc882161a67dc039608211a50001f0800a080160703c414800c08289070003b48030104f04003c03d41c005a33fb2800c808010a5002a9881ec08001cf00ddf080b8108cc0000cbb7e98004e08076db000264800c92f00400540b51f40092019f78000a04e2dc002a08013d9000e40800c080006503ddb88038079a18000a08001f3080026501467d004434892c001e0395e000283d05f0007208006f1008c1c807e1de7d0000e3d2e2c0028193a0400020801efd121840800a08735cb0000cc804a0800d2d0011488010,
  0x30750002c08000bf08000f151fda906d001f758002c2668c0000ab32d64003e08040f90016f0800a0808041000a2c8026080a0b7000350803c0b47b8000c08017cb000ec08028080003d2091f08068081979b00202080c0073460004008010bb0029a0801802ff70001a08026c9033cbc8028080b7c1002d6c809c08001912230bc80020801ad700e5f0801612057c004e4589e800081aea78002a080f5fb000584802a0819fab00061080121ca794000a0e1798001a080036d007cdc80040662640014081d177000d4c802e0802f0b012bb880b0080045dc108f880285c059800128bd25c000808013af001acc8004080015d055e5480bc08024df0031dc80487377ac00f007f8d406460a03980002a51d6c003a080b93b000d2080020738a4000a026f880020080786d0007d8806408497450000c0808c08d2d9100005880f0080a8c70004a880a00800427bf11c8801a,
  0x37c44004a08046a9002900801215035c00060801795002a10807808029e300cd6080d80ad7b004b43bbd88003c77661002fc701c3800300809749002288802a080b819001cdc801608000fbc87f4880260c8d44001c080b07d000f3c81f20800c2f002cd0805402f298000c080404300b2b0801a08006d9892fc4800a080317305ae8880140800f17077560807c0802e0106ac388072080141b01233c804a6fe65000063d9f24002e9bb818005008002810ac5b8804c0800529011850803e04a384003017866c04c20804bf1000a708016088d46300003c800208001074de9408136b471c400b6081a7e5000ce881020b602c002408006a300b1f480c4080082701896c809c0801a11007f44810e43b840000808001a300a250802a6bb714003a08004c7004de88002082c8ab00067c80700b28b4006c1f6bfc00660802851028fe080240213d8001a01d41c006a,
  0x491c40186109aa002a00802f4b032520800202e76c001e080042d6399e080040492a800a423c510019802756000a2080e3c9000fc4802408188c500077c8066077218000408003050063c080300e3be0006208013bb016454817e080166d000ae0804e03332400080800a93036a94800675bf08003a08020c50177e4805a08008510126c0805c118678004e01c8dc007602a300003008021b50119a0801e080050304763480420800a6f015060802c083268d00056881a808000c701ba68822208000b30800455059ff500200801693261614846008009252fced4819a0800053080009d5e72c10022080123705b41c80264cac900028ac75200002087c52b00002c801027306c00140985947000014800a04a88000904030e00012080016f00ec1c801201a74800202b3cb8007eaa4d0c00ae08008530378808024b29d48001094a3e800260839d4001c,
  0x16b280000c080406d033058804c0802f0501a4f0801e0800137656544800c0432e4001a08001e7080025f041339007208016c30023ec801c0809133000654803607efc000300359a0003008013d501d100802a08009eb003414805a028158002a12002400060800955001e7880121b22140074080d4dd002a6481d407976c004202ae6003ea129cec005808040a3014ed4803e080008908001cd03d7210072a598ec0010021534000cc1ebc4001e0809c230005e880301fa4780030d60a5800b408004a9040fe0801e082f87f0009fc8066080002508005db07ca89004805f058004873051800380c56980256080d04f0017c4802cb8304c008e0b8278001ab9b1bc004608005cb1c9008804e18000112fb17c806803bd34002a08006bb0083f88054386e0000880f23d0006002229000080803bd10004a0800c08f8707000028802a15bd040184,
  0x80013908001bb024c3d0086188890001e082bee30004cc80523bfa30006808018d102f3c080340802fe70019c883f0082b6b100046883fc7cbc0000321af38c0052086acdb0000788032040f4c004ec27d18000416ff50002a088621b00014480381e29cc0036068e40003c081ec3d0005f8807602f34c001208000a702f5f8806e033d4c0048080727700548c80340203f4003811b1ec0054247dec00240868d65000064800a080f87100069080f8080067f18ca008022091ecc0012080950900acf880180800107077748802c01d9f000060afdec003010715c021c09271c006604ade0001e412cf4001e0800b99008dc8848c1ed210027c080e351000e188010619ab800020804327000fec80340400d4007208005294f9e7880182f21b80024030f3000480862e000ae08004810266648024c3ec04003e,
  0x8076b701799080481fb620001e0800095040934805eab9228005a0814b5b00147c80060880b6900007880840800115080018d1079a1000c0800823121f98804a2db3cc000c0802abb00079480220803bad000a988024083c7310000f080f8080de0b0006208022082d32b00057c825408015250022e480060afc2800d008001b70b2308807804fea8007e0b8b9c00200806e8900107c803a081d3db000108803266eb24001003e7cc001458c3e4038e0328e000300804bb300378080980907297000010800a0a2c51900000c80a80f20ac01e8060964000a08024f700868880de0800e7165a09c809c0800a6f0079bc802008001cf115454801c085b5400360a8a50000808009ef001d6080660801597001714803aa370a0003208008230038a4803a080009d039f18800630da1c0036395190005ca7e6a8001608005030a0d4c801a0ec52800161cb90c00320808f1d0003988076,
  0x806857014c4c80b64ae8d00010080020b022470809e74955400340801a87178464804e0801597049dd080064edbcc001a26f2f0005808007130ff9c080560915dc50000348064a387ec00065f6f40007208067ab0019a4802c080d65d0043b480700800dc927ff24803c080040f00704480180b004c00721b01c8001a0803307001f9c8090080146b099e8c81300fa2cc03c2080108501652081d2080092f0770c48048081b4f70001d4807e080480b01fad08032080183700252480100e64fc001a022588003408050290025b0806e0a0984007e272788004601d07c00420800125080037705b81900600800cb30285788032080aa810024f480700801a5100180c800c0815da900051c80720802b3d02026880b40a584000320807fed0098a4800c09ef1b7000014807201b3e0001e084e2400c6080771d006ef8805808056830008e881e208002c5007334861e0803653014a68800403b3a00038,
  0xe6874015075e73c0164080078b21f26c8058080bfd5009c2480020817d2f0004e88064080001f0d7160806808019cf026f908036080157f0012c480160900681000048809208002397df35c806c0b37dc004c0808d5f00035480060fafc8002006afe800de0800e5908723c83d008976010000b480180814791000aec8026225980001c34a9b8009e7558ac00400837e5f000054809e08001b705627080dc0808f53002418803c08000951a23e08050080296507dc80800c0807295000218807808073e5007928803c02510000340801bf700d0c88090048408005a080443b0003b4800e0273c8000c040810006408029bf001a58801a0d8f04003a08099530016e08126114ec4016a1b7400003ab49c3c0042080006d138ac880b63fe6fc03ae088dc00100080019125b9c0809801ba3000220800d690dc20c8038080c181009844804e01ad4000180804adb00a4f0800a,
  0x800dd316e5688022080024b02f7e4814a08005652a9060813a41ea8c011423bef4030a05fc70003008644870000f0805c080279d008fa880be0800463026f64802608575b1000230801e08005ab0268f4801c08399af00054c801e080022d00c2a0800c08625ab00007880a80808b93003d98801a05c20c005e47adc8010a08133bb0028e4812608261e30009c88072080a0d90001e4801e0800f0d000f88800c080a4750003b0800408098050001c8803c08005c900d7708014080027708002a10082a9004c1517d00054080594500094880366d3a4c0042080f3050040c880606b056800f60800cb94d987480da04e418033404ca1000980be1e0007c0802a2f00b1488036da0d9c003808b389f00001c800a709de800181a7cd8003c0801159101f1081f80814e8b00036080080eb550001e080a9df0003ac806608048cd00e3d88012080049d245054800c2db0d4001208009710034a8801e0807b4f0052e48034,
  0x287b08006eda317c05b0080f077000b7c80020838de90002488034080454104833080720802a55002a5480020801b910a8fe8804608039bb00281480960800f5b08d450827e093afc002823a39c0182083bae300040080121d2924003c08049e10006d4807003fe340014080ae050004048004080fee9000ef480360800649024a08806211ff6c003608259c9000098802408001c108001f30aba9100580801f850b2ec08006080010f015e4c80a40863ef500007c8010080017f011e7484c202698800960a3dac01504babfc00a2c34308002655c8a40004110a540038080e86900253c8072401210000634a66c0024081f8a30005848022080058f0042d88024080c1cd0016b0804a6516a4007808058df027bbc80481169e400c015d9f4003408000ad08000e306e73d00d23e4e70004a0804c1b000e6c805408160a9000aac804808008231584f480f4a3f55400aaa643780048,
  0x43e84000860808d4100068c81ae08015650177a880d80800ed10764b8804e08014b7006f8480501cdaec000a0800ceb0917e8803808077d50014a880100800dbd00c6d880ae080ae4d0022d4800602892000140c13e800360801763002254800a0806f17002598800e9c88ac00a20800cbb0027f88018079c5801f6086be150001a4800213a18801fc080005302db4082a03be680000808000a308002390bfd11001c081efc1000498801408008cb044330800c37d8b80198028c7801140808095009b60816e0800eb101f93c805e08004c70222a8801808025f908cf588024062790004e0f3954002a07d5200012027e7c003203f8d8001208000e309482c80460f4a88000e0801c27073eac80060855f51000140804008019db1fcec0804203366c000233ad68006a339f54012e080184d233e588070080037103325880060800283092a9c80144d9da4001027885c001e,
  0x80f06b000fe4806c0800b65001a04817c08004ff008b2481180801db70b61848086046b100012cb9e6c000a08eab80006080788b00096c801e081aa11002070802a0802f0b012da4865c0800d130d1a7c80820800655173700801a0926cc001e01f79000061e157c0018090aac0064082b06d00006c8026081854d001dc0807e01a41c004c0800e4b005acc80303607bc003c08264f1000114801201bb70002a08033f100179480320a49180046080032b0275ac817c0801a0511066c801e08001990ecc788028054198002a085ed8900009c80260803ea100569880ba0232b40034080017b7ec4bc80021167b8024c08003c7009b5083a018ab90000c08174230017e8801808044fb001938802c0801591021ef0802e448c4400420801c8100d890801490d7d800120bc868f000004802e080585b01dd18801207686c0002086997f00004080760800685002b8c81040802f750020548106,
  0x80016f024f18802c080003b08006cd04ad71000601bea40028c5538c00aa0800043080015d06ba810084cdca98018c0a2e2000a6082fd4300039c8056817bf80016899c4c004e0c8be00008073450005a96f7f40072083d5a1000068809408002e300b1308036080084105c5d480920800ce3001cc080540806485005ab881d40249100238080aced002580829c085258300003880484e40a8003a01a154002c43cba40034021d4400720804021003420800208e173d000014803c03127c001624db180096080024b017f948038093d09500001c8028080795d0018b4808684fb00007008032b30089a0800e0802b69001604809a08d9b77000030802408001b78d79c880020345bc00dc0800a9700945c800c0800b2d0527dc804808026270006b4801229880000504667600012082736d000424804e7124e0004c080e3770002b8801a0801f85071714803408214a9000c848168,
  0x83235d000064808408065f3002104802a08000830800137031e890096080240500089c80a6080d3550050a081680800e21028b90833e080bfb9000884811226fcd000f603f5ac0068c7db4c001e080adcb000368804e0ca024000644ad70006a0800595003abc8006112dd00120080028d3beb30806809d5200060028ae001420d3fa400321bbf480004080015b03db90801e01a8140072080033b50eb90801a080ed3d00019c800608000e3183a3080220800a13003dd48086081b1450002c0802e10328400901f1484003853ddf4012c082bded00011c82160deeb000de0835e1b00062c83160800067837d6880e0081a81b00008880240492a0000a080042756e35c800c0d78a400060dc728009008002f5080030501de6901500800239007ab88096035de4005a080008908e1588020080997d0002a8800c08038a7000a30803045ecf0001c5ff868000e12c0a4003a,
  0x131544001e08004ff6eca90802c5a5698000608001cf01a97480640898bc0092aa3de0000c04ed580006084a8c900004480485463d400160801c4f0283808006039e34000e0834901000808803c08009ad06616080e2080fdc900165c801808000ad015e1c8012082640b0007f8805c08228650000b0804608152b700066c80c60800fb5051018800e037aa4001eb96ba0003c027fc800360800ae70135d480ae080085901846081140809a0f000458805e080013d01c6d4800cc7b57c07d609de68000a0435e4002a08700cd0001508056080065513138c800408050ed01bb94800c043b3c00060842880012171fb40002047f90006602d494001c616d7c004e080002b070f50803802c840007c02a7c800060802303001a64800828ec14000c025244004204c090005e08053ef00489c80242cf31c004e0dccb0003e,
  0x80441704a914801c64728c00081a40640036080246b00b2a0809c08010030058e8808208022670423248104094ef2d00001480cc2a157400941234d400380801c13017d14805e1d013000620814f3b00017c80400801069043cbc804208007ed0107e8800ed9db240082039b2800ba023c94006808ea2f300002c806c0816d350016f4857618c7c000049525d8001808019ab002bf8804a869f4400280800c5b001b2480120de300003c0d7b68002041d4480052080155f01580480fe0805413005c18805408002dd004d0080c008002e7035380800608000c5080035b042fa5000408069e50002c48024080646700af8c807208088670018c080c602882400560818cdf000178800a0926c4004a0458e0001608000a308000c7089ab5007e0800071032a7880120800a57016cd48042080130d00261080440875b83000098804c0840c3d00039080ae2fcbec060608009d9084ca880d8080013d0218b88036,
  0x207b44008208002ef09ef108056080465d00d25c80820800a7b001b00801a0800a571af3ec805208b45800061fee34002a2968c80018080015b042528800e2a4264002205aa98000c0802c7702d8a0800e08072d9001534808e4d07d8048208690ef000184824c274c0400100ee7c4003608986150000c0809c08ae1bd0000a8802086d878000a08000bf056a54800c60981c000c80d0b4005082e5bc0060084c25900006480180800067080010f095d2d000a7a4660000608000a75cac24801e2f19a800801afa580040083d3610000a8801208020e7002bd4804802eb3c009e1e3368004808004490040e8812c08190630007408300982c40003664523c000403eb440018082c983000ad4804287ce8800188ada5803ae023afc0006080fed7000f0080500e0ce00040086b1cd000060800608000e908002ab045205003c0904bd300003c80a4,
  0x6dbb9800180803d0301692880580817a35000708805c081f675000b30813608005650226ec81c4056d1c033a034f0800080803ee102a80880a00802db30381488038a93f7800366de44c000c0809b930019b4801e049958003c08006b9002e908030030710001608005ab0116348012078f6000061b7ecc0044ab511400280800b5d0f077481c8226224004a08000ad07a70880a0054018018c08019c70138c0849e080265303ff848012137820014008001fd080041b00976100c00804fa500082080161c8b34001a080ab4d000f808034080139116b7c8803c080015d0e6fa08026147ac4002e309e5800320d418c000a0800bb702c280801408008f502d748800608001e70a670c802a0830d97000058801c510540002a4dd5f40062080a6bb0011f882fa08135e500097c8034080f0cb0010ec80ec0831faf00006481861121c8019e0cb28c10000048018080023301d2fc81a4,
  0x801afb0944a0808408009890083b8801e0807759000a8c8012063f780042080166d0028bc8008084644003a08002a5111ed0800272712c001608054fd005f40802408073570115f880fc080068500a38080141b935800ca12e94c012861a0e40864d8f85c000608836b900002080180806ff1006190805a080a033003974802e01b360000605c36400120801709015c908018034b00002625414400483a2b84001c0800a1f16c1dc80a80800ad9cc906c803c294c0c00360ae9180032080be6f00a7fc8094027dbc0014082663b00017c8064ce4474001e0483000012081b64f0000cc80060d5ab000180800239914be081140801945005478800e0335fc00400adba4002417a1bc009608053f5016848808c55e610001008043b500039080420861f5500003c82a007848c001e0cd530004408065530079b8801601a094001a,
  0x50fa000362390dc003c12e70c00360801723000ab0801a560abc002408024f7076354805a08013df0128e080460800bb702a60c806e080018512482882c8083dec7000048850a080cf4006c20b1c4005a0802c23011148801e02c934000e0800f5b385190801051a95000500822d6b0013108040a532700038123e000012056354010808095b9001f2480123e6bd8006631f99c005804a2a40002051b98006408009d90017a0801a0807aed00bbf4804c080227307f7ac8006d1ab2800aa4411dc003c5b582400040800e3b0041ac8024080001f1fc7dc81760800bb91b0b8085fa0829ba900016c816e080037711b75080480808d5f000a60801e0865cef00003480b2059880000208005cf015e44800a0800f43081e588044be852000167a9ed4000c82b15c0078080de6d00015c805403decc0056080051b008768805457ff500028,
  0x80c8810055c8807ab2defc002a138ca00010080049d00ec40808408f580d000018800637ebf40072080004708004fd05e609005a0804de1010c2c80d808131ed0002ac808c08010910020148040080260f03345c800834e98c00360800a391e175080b808001d30085e0804808000f11b963081da4b8ea401d00c7938f00000482627e25f80018081385f003708803c02d270000201cb5c005a080420500146880960803e57009b6c802802a1140008085e08100007c805a27e4e8000c34d800001c080bd9d002cb88030057648001217fe8c00900800ab500dbb480240800d0f18bcf480540815f0b000e6480481a39f402fc660e8400c00800199080041b009d6d00301302bc005e54b01000560800c31060b54809c091bbc009c045e0c005e0800313007d58803026ad98006606b4e4004e029250007804f980001a08002e70573048004027c3c0012,
  0x1c074000b608017c901886c805e94a74800b44bd1d000c838012002400808bbb007120800a0800a6118a0ec80540806db70017f480124305c0000c0801b6b0020b8800802fc68004802520801a805b7b8001808001af9c8c5880566c760c02140800a390c042c80ae1f96980042080461300099c80200842f7d00031c808832e32c006e0737c800604fd518001e037e940004a0a874002499e24400da0d0388001c080025757d7d08020050d50006a08000e308001e702e0ed01e2084e8390000c880340800293106ef0808403b6b800e0080026b0072f8825e0b702c00b408143d7000284801e08004eb04ac98801004ed68003002e30800140261a0003408312e900007880620454b4003c08020ed001fc48034080b2130017ac80bc5b1f2401560800b99001a9080ac2d7a88008a080c59f000924803e08145e7001aa880d0,
  0x80042700963c80aa0805957013c4081b00803637003320817e08007c3197a24803008004b13f6e64808a04713000080801c331df320801601f374003208034f102369080f00502300046022d1c023c1989ac00060802e6f0903e0800c080015d080023307fb99007008017f501735880440807baf00352080b2080187f1ad954803840d3e4001c0801aab11c10c8080080065b02f224800a080038b4e96c0815805bd30003a0310a4002601ecd000160800a9906920480022ae420004c0800611c39678810408091bb000c80800c0a10780012300aac00ac0800097080019104bf6d0264080f35b0000fc80140804555000854802e68e7a000780b0130016a03b53c00ba067ad8027004d578000a1893b400960801ad7026928802a08007b509ea3c80128b2030000602d2f4001a08017ff001570806c081390d0000f88012579e14000411060400b009caf40076,
  0x23adf0007208011c30e41f480465345a000d208005e7003eac801e08007e1015c0080240802d9d06b208803c0801337165fc08072080903b0001d4806008006c50430a48060080004f20ae04808063a48c007c05c064002a08019a307335080680802e5b002b408244083899f0003a8808c0812931000d6080541902c80172186594003807571c000434da6c003c2c361c00800805125000424805a080098f0027b082be0bdbcc012c0801df517b6ac80581f86b40054080ad5f0017c4810a080025f048c10800a0a12d400080c4e94002e0eaf90007808006fb0060c0803006ada000060800ae7016c5c807408117df000224809a080183b0030a8802409fb7003f208108c70010dc801208000e504df68800a08025f703f66c8002080042d03df70803a080002f12f0e4800608bec8d000030800c0800c950071e8805008019b10025588022080156b00573c800608000f11b6e58805008414d7000118800a,
  0x1c12fc002802388c00060800d8d02aee8801e1ab1640008081fc7b0015ec802e0800347006780801a1c5b8c0054cec0a401b002103400160ce3b8000808002dd336b488028065b080048058f6800440a4ce00028081360700195081b60dddfc017c19bbb4005407649c003a0801999024db082de080485500137c809a08001b7080082900b46101d60801b310f82848042080063d4f1b708010075d5000188432a00056080205f0a369c8034c6f9fc00080804d2900404c803408285d3000984802601db78005808ad0fb0000a88084080a65d000e1080c0158bb0010a081320b002704801e08003b901480080f408135a900019880f22dfa9c007e0800287080035501f1a903900ad2be5000008803c080e4cd001060801c060d3800c80800977030958802a0ad92c0046080d021005bf88006081ad19000abc800c0800cbb06c96c80660fed18005620d4940006,
  0x89dfc900002080240b349800160236ac008408003f506095480860678980118080055d19c938803ed9d8fc00a001a07c003c0801115015fcc80c818e62401bad1b530001a0801f0101c3dc84804a3ddc003c080266500292c80a80802e2d00aebc81c619d8c8008a08001a502a774800808013693ca444801608000610800095143e09000872abb80016085cbcd0001a48066043290005a02478c00140809e510003f480160800251021f788072b53dac006e1b54c8011e080243d02402480ec0803aeb00071c80040da67c024008318190003fc80140813a2d00305c808208015bb01158080860800e5d06beac803a0801c8d000c0083683c9c50001e08174d3001d2c8088062214000e0839c9b0003b8806008007e1581b2880be9bb734008a081caa5000588808408121b10000f080120dc7ac004a081fca3001558804298a67c00180c4f84004e080831b000d4881f2,
  0x39a34800e887b1d8001e5ffcac00420fe26800080801327016948800a082ab1d0001bc801a01ffc00024105e78004002d40800328b7bc400a60801d87167f888138080028d00c498847008000651bf8d880c41c4eb0006e080226701595c8004d2504c0020080161b12dedc807608004cd0055208090850bc0004408001f71c397880960803e110003d4801208000d3080025f117f6900160800c8300459c8036080085105f070802605893c01180e0ae4018e080c3710001b88016814a7c0032926b78001008000bf16b108804803f228000c0800115070f20806608b74d300002480261eea5800de080018d0148e4832e0800f43004170801eda97cc01b0344cac005c0228c400dc7aec7400327969c00030080051500a96080160802cb7000594800609881e5000018801867c338000c2dd3200014080327b0109d880cc080008b08002770526a10060,
  0x153264004404b5ec0006273dc0001608004d51e1f2c802a0240c000620829b6900058c801e549ac000be0800d8d023a3c8036080004f036f78808002c788005214f16c005a081531d0003008024b95ed8024e0803f370124e4816c087ccf700015c8030675ec4006e0fec4800100800ef908b818806609d1ac00f2c3ab98002e0f5c0400fe52412000ee0800043080004909b94d002a090270005615047c000a08003d10049b0802a080510700d58480ea08000ad064c98822e080413505a7ec8008080031d027b14801e19ece000183818300054d0dfd8005a08030df00167c801608007b5006b588192695bbc008a11ffd000da081458d00045483d6a4b41000c208099ad006ee4800435610c007e0800191017478801a0800fd90240f480183054dc0064080075501f4ac822aa3bb1800181359b8002a10997c004e,
  0x307c8c003608a8d0003803d6a00018550b70006604cd44007e08000490962f8801808036ad000f6880400cfe58003204e08c000c080cff100107c801e0cb5c001c00f75c00158b31790021c088c3510000388030080008b08000e52eb1e900040811be70005108062080205102647480a20800761002f18804208004c7802334803408998ed00006c80a20800a39007db882e40810efb0006b08064420558006e080434f001d8c808208180cb000798803008170db000108801e16debc001e08002d700fed0805608010e70323ec80160968e8003e442b94006a4ee62800021a70ac00120ea82000240d70380060182f18010cbd0c0000c20802d71006a2481f008033b90005c480f0a0fd4c012c0804ded00033c803e0800a7b004ad8802a080023308ee1c84380800e1d0a5434804e0589a80028677e38002c08000a734df20801e082af5b0000c48028,
  0x16d2a0002a022574001608001330640208030035e8000f008093950001e0801e04eda400480c1e8400a208053e9001bf0803c0801fff000b288018340ba8000e080f0bf00043480760800dff008520806e080090700350c81540809f9100c06c829c08000710f96c4814e1f7e9801e202bb7c001c0f1e84000635e680002c0381280142249dec006e1e588800580800dc903ee088044ccf470000c082d69d000748800a08059db01e66c807a08008c30031d0804e080099b01d38c80fc0bbc7c002e0fca8000120198240032027958002a080101f05d304802a08006d30040f0802e15b4e400f2080649f00037081cc09427802d0662178008c0809e8f0044c08016081ba3900152480025df950006c0823f0b0005d881a22800003b10fbcc2940801777012354800e0801021006a10807c0807de9004248801401e3b0000436d6380006,
  0xe0420009023a040003c3812980022068ebc002a1628d00050080012502071080e40831e530004a880dc080229f000b7082e40801343053c48815408860ad000060800e080071300901c8052080416b000de08056019d0c001808152f300047c8042080052705bb80807808002e3009650800a1e89940018080016f0ef3ac80080801583015d54801c080118106686480d40410e4000c082a9970000d4804c08006fd010cd4804e080499700c9f0809c15f2b800ba0800ae50d203c818e08003130173d8804608021af0b715c802a08000d308000fb506ec9000c056df0001208003cb01fc5c800e0808b93002f9080a008003f51fe63080060801f0103b8bc804a08067850008b081c008006170439b0840408a5a630000c881808b428800c60f6aac00420801df5001348800c01fb8000341635a8004e08692a10000b48054036fcc00080802273002fd4802a1b5f900076070554001a09ee700078,
  0x800da301377c808a081e817000e708042067ddc00426ea348006c85725005b4080205f0affe88022286014001208001010102c0800205c8f4002a08009f70a7c6880ea0802fd104c9c4800c0268cc00cc0805c89000aac803c937c34002201a328000c08005ad0519f080aa095bf63000014810c056cc4007a08000b501dab0814262744400020801b4f0008c88010080748d001158802c0365300018080363b001a808034080150b01420880a2105bac027e08017a5090718805e25746c042c08002650580a48020027f5c001008059990026348032080002f064a00800a080077300891c8032080e983000ed8803049e0880024059de0001001d4c000680df37000100800b6f003b10806208030d100d954804208acd8d0000888018137bd8002408073ab0049f080040526f8004855e1c8001420ae90002801ef00002c080038f0114088024,
  0x80ef450056fc801e08008510107a8806a08001fd28a064802c080af7500055c800a02c32800780792a8001e081979b0014c480060735000012080156b000b1c80362fa270003e080899500f07c806a080002b0800125bb63e1004434a21800702dd548002c0493a0004c08000c10674588014081aa5300172081602b91a002d8080007f01c070852808000ad0a406080160809b5100062480020800eb9199f70803a0806fcb000414803208210eb001408800a02319c001294e1200012080657100039c801a0b552800a6081fed1000654802612ee10004611c43c008445098400200833fad000404802a10a8e8000a08011a700e51480d808006f73cf30c808c04897c0054267f44006a08730ed0000f080a824f96001a61b8104005451425c003c0d4924000a0801fd30658e0805a0800c2500b4e4806e080191b00d0d0805a08032b30097648010080050901ec6c803c,
  0xfb490018c044d48010809c25800f2080055d00329c80c40800b2900828c800e46a4a00022080195b02894480b6579130003c1287980172679a94009008045ef0028ec812c08060bf0004d480ec080068500871480fa11a03000720808d9b00599480380801b7f0aaa8c809609709000662dbd5c00422ea80000420829fab00052c800608006fd01fa90801206f22c002e081a53d000390809e0db2140082080410b045cf080aa0800fd33c9814801c085b77d00003c801221f900007408005990040488006080087100265c802a96b5d8005808007610354a8814c10ec50035a379ed401742ff7a4000c8c47ac001e465080005a08107ef000b2480040805b190007ec804812627c001e0800445018d08802608027e3009bd48046080240b00246080ae277b2400240994945000024804208161800422d7bfc002a24f5a000b6,
  0x9d3d7700000882fe080061700e754800e143ff0001c0810e1d000738801e08b512d00002480261647700004080341b000858805408001a301ba20803208739430000d48034034a1c010e08033cb0005288054083690500027080125d4554003c08028d90012e4806c080125f07461c83320801c55015698800c082a5f90006e0803008027d10038808006260b54007e7ae1f800fc0852ba3000080835a02957c000408045130058a480540822ef50001ec803e080015b1d5f60803a080152b04b62480480b4d5c000c0804cfd00225c8048428e2c00140c9794007608019791b49e08030b25480005456db8801d4af17900044080307d004da880340c18c000320d615c002408004e100d09c807001b594000e0825961000b48802206ab0c000c080191b0c795c806c0804b310007d4805a068fd000321f8884001608051d300186080a4026fd801200399880064,
  0x804ecd00e950803c399358006c0803cbf011420801e1460d4001008010b10bafe4802a080001d78af5080540801fb5002ad88042079374006e080009d08f138801e08000c7081484807863fcf40094a41bdc002cbd04f4002a0831e4100041880a8080014b08002b30356990078088563100003880480aa7d15000008803601e8cc005a08013bb22718880043c513000500800f53004b1081660802d71054ccc81a408002e7040b3c8116080460300215080221c6fbc009608003591ab0e0821216030c02284ce2a4004c2854ec004808010c908561480440c4f7c00044512fc003c050b1400300216e4003c08007cf0382bc807e0801aa7002568801a28414c003c270bec0012137ca8006c0800407047900804008018551d4180803808006f76ccb908034080490300ffd8803ecc814c004608000df0161a080b408000710408188018957fa800a403644001ec,
  0x1ae88c00ac080021d0f41dc80968f8e0002b2080315d02529c806808056230016b482b60802bbd0331e0802cd85708002a45b51c000608cefff0000288030029588005a05740c001e05c1c800100290e8001808005270ce9e881d60800cb92f7f44800ca9987c00160ef0e80042c78024002007ef7c00540806fd70159d4802208006a10079f88002259d9c00480cbc9c00ba080060d00a0608024080260500b3f8806002c49800180802f090053f880be0a6f8c000e0800199016370805a89125c000454d434002a03f78000720896e6300002480b0081e5bd00103c8058080025701f2e4821e44f7b00004b8a83800320ac85c00400806139008f1c805a08001e70227708032074e94006c08000490c6124807c080135d00528c803602073001560803d2d00a6a481b60d4988029a0800337065c7c808a0206100020,
  0x92c92c002808001c91717bc80a40b149c01187b8034021877947c00e2080fc6d0055c8815e6a21c4012c08002c53a44a480640883ec0002080cb59000b98804808017f5000c98808a0800067080041b0503bd020abd4060001008121f70030c0802a08023d50373bc8062363aa8005e146214004eda8230005a06f6cc000c0f6da4000e02900800640800493255660807208004c11ac3ac805a05be1800069d8dbc04e8024ae40022080044502c1a880320c83540052080045d0072608018079b90009e0cb50270000048076447e88004a080d39700833c80460805441001ea8800e3f8e94000614ddc000060800ad900233c8034080016708001910a01ad000608008ad00204080660cc02400ae0d3d58033c0800761188d608014095e88001ca673400012085748d00005480600aabec000e0801b8301dfc0800608029650057ac8018,
  0x800dff0e2fc0806006760001380805bf3020b7080ae08029f30005d480360801e8f00fb0881e00802e2500279882080818abb00226880560730cc000601b440009a0402fc0006080004f07f80080480d1f700080089710000a03da7c000e0640c000e408026d503ef9882109a0df8001c9817e000183f7710000208001bb008474801808011f5164894818a2f7ac80006080f4c3003c2480f601cdd002b2080031d7d3c0482ea0800f95597d88801665847c0002080048b004eb8800402fdc000420807d8f01515c80262826b0002e2e9f2c001e2fcf580006368f6400aa0822b11000158802e080179f0013ec80e4080464303072c802a0800841001e00803c0800ab501dcb88008a6ece80054082513f0003d08030a19e100016121104000808005bf00bfcc8052080016f1aca90808408002d703da888032047b540040ace63c0038,
  0x100002b327c90810824d8c0016208978190000cc802a0800a974a7198803808051170045388036080392500052c8010032a3c000c2998bc001a0800ad9006b20801608003b9004704801208024b50cc8108020080094d002e9080480508400030c506200012088fa5f0000f48018080115900455c807e08003d1cc97d0802a06cf5c002a08005b3004dc887b029b8c8004e08020650427e4800401d9dc001e0811ba50000d8803e0802eb10260cc801c0825079000f0c803208057070187108034023538000e080df5b000584802a3bd4b800580948780084080032b0800755005a010030080262702a9608048080038b02cf108014080002b0654c8808408010a5029da0800a3857640038080005948f1b4802a0cf0f8001c08001fd77df9080368be86400e40800b5d08d504809608959cb0000f0819aac26dc000a152d18005a08139f10007bc81f2081a97b001bf0803c2990880024080004f2e93508008,
  0x800185080029500b269018e370d5c00461e3750005413471802a893ba5800be082c67100005480180801369008b8c803208150fd00236880180801525001538801e804d84001e080075106d2a0801e080a5df000ca4801c080017f080025700e7cd00543f17c401a008001250105a4855e4a9a88004c080013300c5d0800e1c94ec000a01b24000180800713002f10800246067c0076030960001e08024c503360c801e0e1f48003cd65db000ae09e68f900000c80f208421cd000070803c01aff800400d576800e026f16800108087b8006608088ed00198c805c0800517016f3c8076080038f405678803e0930ec003404c9a4003c08007b50b2b0c8050084f1270003c48018070f3c0034082788300012c800c039f54002644093006c40803b23004cf880328b0dfc001c080006b08000df03591d006608000c50d4f40802608087a1004a9c80e47ea7e4002e,
  0x70d3c001808014590d96c480120ec908008a0800a6f008674810210cba0037208286b100026c80161fe810000208000e54970cc8022077958002a08022f702f09480360804bb30031988006080352d03ac8c80660504f0002a0800a930064bc804205002800780800047420e28802a0a1623900000c802a08017e9000c0080060801f4904f7f4802a0291600006080a2bb00023480029457f00018080032b0121a0809c0837cab0002a880040800119098ca080a8526470005a12633c00120824f650002588062047804007c08023e3000984802a100001150cda880060d8edc0018b39de4001208dc643000018804e083e7730004ec801e080102b012930804e0264b4006801a804000a088bcb7000030800c066ac800121a130c003e072238007608017f300caa4800616bd8000140562a8000a0e8ac400fc08096a10006548026080119b2123008004,
  0x8012cd23b968809608023f30006b4802c50d11c02d6080039700e6a8c24a08038ff05c63480303254040032080094f1041808054024ed800ee02187c008a08001d3153378800e081b677001f6c80164525200032080262700587c8012bbfbb8000608c5a9d00002c805a0b2ea5d000008800408000b308001b71254f10030080050b026bb0804a0801a2d0012dc802e08007c9003c0080905ff5e00030080003d123a80804408000a3028ac88070bf31180030080004908002650986e9008a08009ef1ef90c8098080040f0f682480160801f7b000a688096bed904009261031800de08032350025948174080b9d10002cc81e608003ad00ec08801e02540c05f40cb28400520804c0d002c4080060800b150ff4ec800e08005290fce48806a4b1eb4001208001e7278fa0800c0800c5b03bad88018080035f1fc9388018254868003c038fd0001ecf13bc000c08016072c6c1c803c2a12b4005a03c6900032,
  0x66600000c0c3b5800060802d6502268c80720809f53000a988018080013721fca88018080ebb7000288805c088486f000020830c081e3cd0001a88072b245f40016080031363cb58802a06cfb4004808005e703bb2c801408008bf002b248004080188f00d374802a240630001e08008ad01b24c80369b326800180800035ac9c08803c08000a302fa008020080004908003d10d5d41004824f53000103b35b000a408000ef00fd18824c08016a9000af084126e753402360862de90002208004080094300901880483937980036080af8b000324800c080303b0a49348002080006708a880801e0aa2fc00705207f400300c647400800c5c2400286ace6c00303923dc002a08000c5054600803292de0c00460800d0100da708048080064d00a080802a2067e4000e03d910007e08023530070b483102a0dbc0020080010700e89480403941f40062918bf00034,
  0x8044a500042480040dc07400561a4b68001e080c4c9003afc800c083ce4d00007480120801acf12a84080400b814000300800a130016e080b0080006508004cf024f81000408038050077b8806c080037104416080844a374800200804031002758803a21e8ec001e0490c800020816b95001c4c80a6080008315b9b88068080014b018b1880a61d388c01ec092ebc01b80800859021d9480280937c270000248020089843500001c80ae080094d02cbb8800c080045d003e308040080496d00045080448ffed800460535a4002608581ff00019080c00800065d137d0800a09f62d700000c804845d0a401ca088ae5100006882c408168d10014f08028c56e80006c08004b1138498801a080089f00da74802e034b48000c0800a93006f00804e114edc006e08000ad0179f8804e10000f101454c82d60801ac901f4c08210081a903000a608058088590002a0803d3f000b1c80920800bcb0013b880360801aab19b8448046,
  0x8016af04f02080240f0ca80008022b68001808005f302fb88808ecab2c400320800a93003f88803c080067900ce60804608065e302541c804208002a100b4f080a8080696b0018c0803e52e5a40174080451300c8fc833093b4dc034c08081af001164805a08000c70879f0802610005171e305c80040819097001494803c080c09b00500480120800c1129e5c0808a414f24002a7fdb08000c921840000801c6300030080013d08002dd0433f1000a080014b059e5c802608010af0022708010080147102e9b0807808245c300036080080807a570007f080580803d1900366080200800829016960804c0801c2d0168a8802428a580000e0800fef01682c8022080028d0674a0809603bd0c000c652be4000e080125f09eb40801008308ad000060815090e70001260800fe90672e4805008002570141bc801235ce9000340318d8006046318801524259240316044148034808154090003d8803e,
  0x1e0a8000c0800c6d002b2080684165100010080eb850000f080540310f800ae772cec000631152000300803437004f8080380dc97000be03d53c000208008c361fdf08066020974000c1067e4005808004bd043074802408002931764b4802c0800335513964802e08000531ff800801a04abfc004e0d795002e6081027d00054c80ce7ae65800de1c553c000a080024100b328801e0813099001d7c801a080071372da688004080335f021d80807a08136f100016c802e08586cf0000f0817a08008e9003f9c804827180c006c58b66c000c07e054014c9a5d3400420800dc70b9c208034080f9710006188026460dcc004c0810c8d0001bc81d608055fd00e938802e080009d080045503e36500a20800727002bc8821e262db4001c0a851c001408001f704492c806069844c017209e538004a35452c008809c99c000c080fb2d00468c8036,
  0xa4d7c001008143c900033c80840294b4003008008ad1026cc801a0820a950006c8800a080151700d11c80122b4820006e080028755f45480a626ad0800b6080042502402c806601df800070100000b08000c757dda1003c080056508af18801e03eb74000808012b900190c800c0800cf1001684804c08001c904e96c8050080009733ab44813608016930212a0811a0ef16c001e3c1f50003e39251c00122861f0001e080017503fb148064080075702f514843a094ce8001208b0bbd00001c80d0080160f070314806202afb0006a08006df00ff5480a40cfd4c00042a0a8c004e080cb3b0089d0801408015050015b880d2037eec00c02dfdf400b40806fcd0107ec806405ba9400a852a1fc000c080010d00fef480980800397041534802e080137b3a8ea080c2080055d5faa0c80040800b471e3dd480cc08015490ecfc4801a0807d9f00087883a20326fc020408008270b456c8022,
  0x3a1c6c008408011a500321481e008001cd021b24801e080006108000b51884e101020801979009b4480c008002dd0b37a4800a08011a14c96688030080e6e9000cd880fe30a724003a066468004447e79000340800d690878e880148b466000040800c410017888006080006d172dac807a069698002808008530110888030080ace10035e880200800ed1006e98811e02cc1c02ae209dd0009a081903d00084c82be0815daf00276080c2692e1c0006081471900055080649bb518002a080f42b0067148044070e7c0148129f9c000e0a808000580800107a1a09080200f7e70002a2453cc00f6026cf000169bb53c0020080976f00482c801c080039700411c80120800269019398800e16292c00180800773089b048070080015b00c51c803041c52c000e03e02000ac4ba818001a080033501a39c80460800cc700dea8847c081761d0001f083483e0fc00036,
  0x807dfb00d7f4800822aa2c017208039dd0008408078049f500030080004306081080780800347167100801208014bd03291c8212081237f003758806608005031290448030080354100f0c480900800871006b8480524ebf28004a8855d4004809a664001e0800d4f00db38801604c3a40060243c3c0006080042709ba9080620893cc01600800aed00150c8032492c38001e14329c00f684bf2000660801069001634813e080299b011dc8801c08533a10000608002080e94b001d7480225a6438006c06bf400134081ca3b00011880dc08024c50097e0829c08004eb003388800a29eb9c007208001f37dd27081100b1eb0013e08005bf10b91480582ae25c005c11a43c00060801c130036a080900805297028cc080fa03c7ec004e081fa470004b0803002e5f000d40800ffd031f8882502e7aa8003202d43400ca080051110a49080368c1d8c0140,
  0x801ec50a2418801620b26c00d40ec56c0010080119b0c8c1c80c005514c01b8029fb4006c084010b00008c801e0803761000410804e0226ac0046059b9800380806e150094d88088081fdad0008e88440af85d800cc13d230004c0656b80018080775f000228800801a10800e408000a3362030800a08000890c4e0c808c08736af00002c800409a79400140800e9b03e624808a080217d0015e080520804ee90034a4804e08000c7080016f024361008a08100e100087c80480801741001dc480145049d401cc04e264014c08008db001ab48106080e14300010881460808189014f1480a20801b8311a6b88328113208002a0f699c0066071bc80006079644007804ccd4000c08003b37d38748008081c97f00015480ae0803661001868804603abcc002c080028103aeec8036080c82700030880300dc618001606e88c003208092870005488030080044f0062488022,
  0x1cc3401c608004a31b65a080860800a3d0ca3ac81b49a119c03ae080245f0011d0800e0800269304474801801d7bc003408007c908d234808017608400168cca30003c0b9c5800200824e33000b98800a04631400a2125a6000360804f6702e86c80ce080555b0003288024119770008a08169d3000634800c0800c6d0e9e1c800a08013df016ad080b40807bb30085988084080101f0562e08080080bde3008de080b402645800160802141002ab4801208005ab0151f880aa042a0400661a2348002a087134d00002c865801b354002008045e30022c48004080348b019fbc804236d3c8003c0801fb506dec08030080025f13f260803e344aa400040801d2101b90c801e0800a3d004320801e0803f5f00512480080944ca100001c8034098dfc004a08000ad6fd0188018027e78003c080c005003e90801037af70001a08003e5004ab48042080017f06a2e88018081227b0005d88060,
  0x800dc95ec49480300769140008080253100d17480640804bcb01962c800267e61000100800833123b7080600f34500018390840006006de00001e08000470e4edc808008046a9007dfc803c083fbc300007c807808004c100334c801c08015250c3bf4802a030f9000d2080019908700c80141e1ce40082080017b036000818e08000a70189d48292a79640001e0308dc00064c04e80024080085f3f5d908044080017f08003d70158690064165f600086080808d000304801c08000711ba4f481e213f46800c0080077900ef1880dc0862d65000060815808047fb02d3d08042080014b01150c803608009c700b20080061017ac006c0806bdb0012ec8030080072700fd0c80465a0a50001408161f90002a8801608010a3013a64802408027190a30448014080ac370003a4800408058d500953480c00631a4003c0877ad900006c800608000f143dbe080a2101964019a030e7800ca080084104eb7c8014,
  0x84cd7b0001a48012028950003e08bf5a5000014801651d63800780808759000558800601a19c0048081141f00182480360cc990004401e50800e2024d2c002c080119b000e6c8034080022d0334d4804a080098900289080dc080062f0026288552080127d0038f4810208002b301695080f60800199068244803603bc88005a2ff0c400020801d21001ae0800c107d980012a6a414000a08003cb00771080780800abd035ca0808608029030019cc80d20b89100006561f1c005a08008f957cb50804e07d6bc0028080661d00084c800c1cc4c4003e0b791000520442ec008001addc00e49b8da40070080030105d02480305c2434000802333c008e0817b91001158804a0800b5729cdac802808164750000fc800ea9a27802200803d7300094880c854194800a24873cc019e01ee7802760803af3067244807805f5940010,
  0x68df58001c0336600054080091d0239b8800c080028d09e0a0808c0b59d800220b8d7c00720804a8100c7e080064a763c06d20804adb03d2f0803608006ad00b6dc80142d3fa400060800139080026901aed1001802fe6000a20801fbb0030d4804ea41c4000060807c070013348018091b62d00004c804208013f3063680808a1ef23c010011ee24000e0801345345d70807008000b301fbf080564cc7b40004080009708000fb05f905000e03d660007c58b4c80044137360003402f77800841c8e700036098eec00ec311c8c0126080bd71001420804c305328059c08005cb2d3a70800a08053ef001914801e46b90000200800a63594ec0803c38b6d800281fe1f8000c08006b9096ea0806008007bb0041a0803608009859a9c448006024a680086080009d08004c704b875007608013810039f08032082c0c00520800a61003b288032139cc40088,
  0x928434003608002b3009900800809ed10003c080011b03fc888106019f74001a0f42b800404c93c80134080563f0121f081782035e004284211b0015a037ca4002405eadc0018321f0c000c080036d041eec801408f444002208d62f5000060802401c278004e080006b1a9ae480aa0800e6b1a4fb8800c08008f54ee530801e341e6c0018022294003a08001c9611c108050882fd00118471f60013808000c5080013d03b251001a0800c89071674808446f5bc0052489f30003808009e3007c60800a04ed2c001408156050006a4801804177c00c4082f2450004ec815e11adf0033c04adc80004090405700003080f208001c105539c80e408003fd0060948070080dcf90016a4805a0800011119eb080601bfd5000020804d6500d18c801c080478300e48480200800b3f0d8e9c802a080116909956080720802ea502fda4808e0800b1516b66082e4,
  0x80029500695c80400802dc5034af48006080008308000ad07203100360826bb700057c800808005fb018de480f405cd24005a080b9d1000828804eb4446402f6062110000437756800060d13940048080037704ffd4800c0806f7d0034a4801a08037a905852081363d93d400440801d410224bc8006072020004e081432900047c803c1bd63c00703fabcc005604ee8000900800ffd00c3e0804e08018b3000f9481ce01ecb802c40804bdd03f2e08028121410000601b72c000c0807ca300396c80020b05711000008800a080350900654c803016443c002a080005908000c702df61002a08004ff31a16c803608375890004e080f20803ca700418c83f60827019000c10808a0805c0902b6fc808e08006ad04b2a08030ae48c000d8080013901cd70801e0800425d2a7f4800c07290c000259b9e8007e03be7c000c83f7d40012080007f08000d302290100220b757c005a0428e8004e,
  0xc9b160003808051b900875081f803c94004181e1ad0004e080759100c954808c30a0fc00040802a0100372c80260802acd004a18804c081baaf0009f08018080007161e240802a0800cf100b37c8026080d2fd000220802a080012500fdc480120236c80010019d5802f408532000260861bb900007c8078052b94003c0ab604002e22dbb0000c08004cf02bdb8801e0802ed3009f248012080131900dd88805c0a1860003c1543e80016082c4710007ec802008aa50100001c850e0800097037c20c0500268c000041f9ba8007801c578010a0800ddb03cfbc800a01bde0003894ea9000820817e7f0000fc804a01e8f8002205c8a4003e019dc8004e0806b870146fc801635805000060801d71002454800e080222b00489880241fcca0004608013eb0dffd4805a08003f5041be08002052d5c00580801d6911a59480d408169f100106483e4,
  0xa6aab800900800fa102d788809608002bd053bb4800a0800241007308801a2d5ce4001e0800aed1597a8800a080010704106480aa079f400366082d24500017c81a27979100038ce6cc0007295ebac01b408006cd162c2481fa08005bf0b3d8080ca5eb1d4003e0800265080037702a291001008027b9005190801208021a1000dec802a0800b6f85cde880181bf7f8001408839f9000080805a0920eb100002c804c14d3cc00080319dc0006020fc80030028f58004e080a4cb003d548058b5db5c0162028098027c0953d3d00003081aa0422f4003208005fb0207988024080247d0174d0804e39904c01241c299c00a206ee9800141edae0001208000a30a990c80120c291800062c71dc00881e79a40044a10e24001e1c7cd802b2080e8a90002cc805e024348005a08521350000cc8024086442f0000e48066c643500018,
  0x81231900021c80301b0b4c02ca080c7a500022882cc069250002801cda000240f9ca8000866d088001e18457c00b403ef2400784761440058daab4c005010c37c003408059ff0006fc8050075eec01320808119001318800a0804e8b00312c800c0803383000d5c803e080aceb00a390800a0804c0f0013d4800608001610800251041c110002080045500ae74800406abcc000e08010873c67b8800a1e0aec005601ddc8005801c7b80012080071f0069b480320801741005ff0824c08003ad0083a8854664396400100230f40012080ff5b0049f8801e0a758c000cbcfcf4002442eeec006c080016704083c801803b97c01a609bdb11000008808808001fd0172c8801208006c528acc4802cc7dfd4005808025cf05319c801e080055d66cd808048080034703789080260274340004080b647000ccc8014080246b007b74801808012cd21b7ac8066,
  0x806c2b000670800c09383b3000028800c9cb500005808000b50690f08002bb9c7c005a2d39e8009c0802d710072a0803407bb88020001ec28015c37a8c001840f40c8001e0801871002d9c80060801e250058b0808a16d1e400d808028d50007d4835601aa80001603a86c000608003e502cf88800208007d3023aec80660804f7b003488810c9b3ee0001a08001370106b480040ac9ec0008080098906ba1c8046080023b006c48800e08000ef9764b4805a024c68004e08129c70031fc811a0804613003a2880a608032ed000ec4804808a10d7000024808c0325cc006c080018d01cc3c804608006b9c68130805408011fb00121880145fac4001e40802a55010ea880d4470d1001382198200064020658000c1cbf000024172668006201ed7c00c40cbe5c00620800b8900657880100806d7300a218805008009e309e528800403b8e00012,
  0x836da50000808066080282102fbfc805e0800e5701e55880ea2d3b04003c0803983000534805003149c00280801e0706710480322b3be8003c0889f7700002080340a0de8000c5cece0003c1697880048080e1bf005598807810576800ba08000490363e4801e080023900a578807a09727c00a0c7bc8400061a035800063580d400360804f630309008066080028329796c80441d5b0400b84ab23c030e08026cb040c60809a5361fc00c00800c6d00a3d4801208002093d7208802c01cd300034c9db1800300800dc7561ee8804440ff60005e094164031206f5400108081a281000150805611c27c00480800ac102162c800c6abc5c0024236e3c00120ae1900018081429f001940801008025730b4c6080202121e0003a10d0f4006e8c91d0001e0c76c4b00000480180801f9903622480480fac540072,
  0xa71240086100004f95d90880ca0800cb90699cc808a0810c87000330815e080a39f002d4481c80800f6b02a76c816e080151f09c30881aa080014b08005ab01a7ad002804afc400cc24c20400061ab8000018080a331000ed080a4166898008e4976f4003e0804f49022250811e080cc4300015c807a084b0c5000140803669e14c00100800427048e0480020800281023cb08052a6f7f4000608003010052808018080bf39000150801408018b322f6e880f46b0dc0005c0800c7300c9b8817e180002b09a8b4818e042e50000c2dacd800120800fa30188e4804608001cd027b28800c080170900a29080660808ce90018b48036963be8023c0800469176ba083720832be700081480420807f3900236880bea5a224001869c57c0050c5d28400640378e4003e08076210011d8804cbdd71000bc22eaa8004c089ebc30000c08018393ab0000e0779b400b20800a570033908008,
  0x80544001e0f65a000f60928bdb00000c823a02bbc0017c163498017266ef34002a08013910ec130802c210b78001e20e27c00220801f49033e88816a01e1f400a2080011905bf608124741e5800e40af7700012080955f00021c805a4d2998006808ca580036080930b00ccdc80101901940008080d5c70005a480125f688800660820fa50000ec800c08015650d8154807c07683c0054034b9c007a03a3d00096cf1c1c040c08034ff066abc802027d3e4004605652002ee0800fb50169d4801e0800dbd0699a880ce08017cb23bfc480464f0260000c0286680020089298f000098802408001df3ab8c0802833dd70003cba5cb800200668780052080018d08003470105e500620383b00012080dd6900136480280800ffb004e548002083487100048880f40800d79007950805612410c009a08001672d63908036,
  0xc5284c003a03f57000500800d8b00131080660807115012914800c03d09c0006080011b8b9e80800408001af034d58808608027c103647c800608003e504d560807202cc5c001608005ab64f41080c0085b3bd0000308024080025701870880ae4eccb4002008001f30800481016655003004654c00fa3c17580020079b8800e20801f7b0150cc800c08000d32b0b6c80aa0681b800240f53e0017e02817c015e080199701e4888156064e8c04c60813847000b70801e08000d3018edc80080bd4540028358c44005c0448ac001003d374004854e49c004208021970006d8800c080035901bb7080264e1dfc00660237f8003c08006bb02b3408072080153700247480408a3d14028a08002b302837880340807beb0001e080027c8ab4002e08023ad03378080840fcbe800260b3f6c011e08004ebd512f08032080377505533c80280802be7001d048030,
  0x89864b000020801602ef5c004e4712b80020081316f0000f8806a08357fd0006548002025040002a40538c001208046270144f88046057a5c005039b2340070080002f0dfc7483f2050918003008ca6800160807fc90002f480560c2060000c0803b9b0003b8803c03ebd000102abdf000f604782c015c34d6c402f60800fd11a7020805ab850c400160804e05001f8080260809bcb002a44805e080e7dd0004f8800808001b7096448804c0dd730003602c25c000808001190e9e94802a084b02b000200802e0807ba9018e94805c9aeb9c004e334ed0000a08001a5c4be34802c0bb03c01428491200158080052714d1f08064086838004a08013911722ac806608301db0009f8805408027770006a0800c080075100a028801c080017b0d1c7081800f90f00138080cac30002a083d2293e4400f60802f5101269080387622e0004e,
  0xe5d28004a080ea43000f7c80061bcd18000c080062300884080486d345000160811ae5003ccc80685a02fc0036024b9800300813369001a68800c08004550269508046080531500039c801a160d90002a080094f002e048028ac128c00304565c400aa08015830578d881c6080052903b5148006080e6110008a0801a08026ef08842c818c083390d00017c82989534840164098694f00001480544f1f2400240800a6f00f7e480460814e490005a0803c080458f000348802003b5e800be118944001e0801b65194fd0805a080b9a100309c80e609fdf0015c080df330002a8805408004690e0a5080220800853670734801a302738008213dbec004236795000020e21740046080025102160082f003262000be4188e400504d47c4001808003c708003d7005e1d00044b36e40098080359b00158c807602271000243ae0180042080266f00075c8062,
  0x801349000ca48046322278003c080009d0346b0802008005ad05a7d080340803259004f6880420800251012eac803c36dcbc004802ca240086086c41500011080ea05694403ee081ecaf000120800843f510000669ef1400220800e350035408050080075701742080467528a40006069d3800380802033007948804c08003d1cce700801e945804006e091dad500002880485ab49800662c5724003a0800af100a3c88024020eb0011c0802afb00fce8829a08011691f13fc80483aba4c000c4977ec000c0c4ed170000048028080ecf3000a2c801208a03000840801237006a9880b00809d0100020883dc08072170002708006080199901bec4800611a288012e08012fd000cdc803a080082900ebc8803608098bf0034a480421043e8007a1c1744000a08371f3000270801a080005303e17c8096081370f000850805e0836c2f00008480240801aa7001f448192080006104a0888198,
  0x4964f0004c080c8e700070880c8080007102ab9880a8080244303498880221b98640026080097704cbf8800a1b42840012133a7000180851b9f00030080c802c75000340e4fa803da0806d730013c48256080211305f47880480800cf74f38788048d18c680050080030105801880c402b26000540803b7b010488804243002c005606eb5800300804f070036c8805201fd34003208011f500392080180802c350032b08016080246700819c800c060f3c00380ff64c0024044c8400760b839800022b2814001e080137b0ad9c8800a086a7b700002480da600000273019cc1321d6efc0174080570500097482620d06b0008a080012501203c800617f1f0009c01c548000e120c2c005408000fb080010705dadd006029cd4c0042066c1001240304980362082030900130c803408003ad044c64803231d828000c08002b301e5608006,
  0xb434600030080564b002e40800c081609f001a08800c08064c1001b508072083215f000214803c770c0c000601d46801360869c4010208006cd0148388038a8f5d800ae037144010c0800b510ffbf4804e0669a8008629d034006c08af2d900006480760800d850bc748816804be28037406ce90001c08127bb000348801808253d50004c8802408000050800029870001008609b02400600818c2b00058c80ae080229f01afa880540808dd90015508066080015d013aec803c080300d006c34811a033fc800300802e03003e08803a080cc1d0006b4802a080358f0008708096080031d52eb1c803601bd98003c08009a32aa680801808002e701dc708092080933d0002fc8222080011908001670d33d907ec2f3a1000180806da5000ee08006085ac8b00002c80160800293838b78802a4ec63c00060800f47455118800e08016af13ee14800a6c2b0800020800745005f5c805e0800359262d8880720b6fc40002,
  0xec8600004081eb510003788006080007120f3648008081a5f700037c806008027e300298c806c060a64004c0800dd500404480540800abdca4ed480080ca6fc03480395440160080332b01b6b4802a0836ac3000150802c0801d75000908806408fa30f000030829008001b100ec5080b808021af0075c080380824a1900095080640800a9f054018801204f29c0030741fe4008c577bdc009a08007550024d880440808c0b0012d08006080050b87dc248016028cf80110154978006c080c1cd003200801e08001194e42ec803a037650007808004fd123de0800c190c08032008009490ba2488022080005304bf6c803803922400120801bbf02de308018080008b164300801208054e902777c80ee4b090000060861cc00360801ec5002178800c045ab0009e09e1040052134d90033c35b578025e08001b10088ec800e08015290083c08028080baaf000ed08002080045d4410748066,
  0x80ea19000140803a0ec8bc00060803c97019bc0801e08012d100a05c81d00ec2cc007008001b713697480020808bff009980804204159c0004195cfc003843768400340801541009a748054081d75f0001bc800e01b518002a056554002a0808b090028308028080003508e1a08032080059300ee3c80b408018b9000b1481320800c115817d081ae0800f5b42d7c481ee080681100279881148a7c90002e08016d308f2a480720852c9f000030802c09d5b801c20800fa7014af480280801b550086048002080201104f52080940800e0900c5888020080817d00134880540805a7f00ac90804c0801b590056e8821008044bf00274880307856b8000c0689a000660809985002ba480560b7098003c08d1d00058691c8000542158c8002408000c50f4170801e08003fd4ebe8c8194080e933004784819209322f900003881960800013103efc8108bf1d2c00060804e3d000b40802c08070790002188024,
  0x80139f1f2010803ca3be0800068321cc000c081fb3d000604803017683400d6080a0990001c880483703f8000e0848e3f00019480360800eef031570801e080abbb007474806a184e00000c0208c8002c0800e570113b080282c334000ae55aebc004a08003354a5a50801229ca3400220801ad71be7a8800808000e90e2348800c08002b302dc40802e825e4c01e0037c4404b80a71040046220f980002026354001208b2a4100008080dc778f38002c08323150001d080240864c8700017881ea0293f4007e08137f5001368801e0801d9f019dc4803808003a1003dcc800c03d3cc000c18c9f4000a08015170b572880440800e59001060805208039bf00258c806c31e5f4006e08bc8800700800eb700bb388012ae404405d208001a50f56608058080013908005cb01e6910030036210000c080085f04792880bc080024108003e5026541006615de34005a,
  0x8001150720d8802a6d22c400020875505000020805a2967f400120803e0f01f418805268e95c00180820a1100048c80380803e290334ac8010245f04010e01ab0800a25ca74400120809a25000d2080e45d79f8002c0278c000060805053000a848006206be800780ad4e8004c3692a001160a0f840408077a74008e08013f92c461881ca0803bb900100480785d8c84007208002230585a080180800443005890800a081d38700159c803c08012b513605c800e083c5db000058800a92100c00300800b0358a304805c080002b080043f1a9415005a03bc08000a080dd23001014806c09f024011a047508004453980000ca082cf2f0002ac801224bb98003ca03a70005ca9b50800340d2bd0000608001df28ee348030b60304002a030930035008102790013d083a6027444015cc61fec002c2b52e40012,
  0x4a908001e03a8d400300ca96b100000480a0080063d05e404805cb04dc400600805d1900067c808e6788b800068bb72c000e15aa60000c0801cf9006188803608003d701873c804605b2300006081ca7b0001448008080800f0009bc80ba03148000dc070d5804262603f4004e080098f00432080141d1ef8000c01ac2000700802a130032408020081d2ed0003808042515464001e0625c000367f5f64005805b524012c0358d400c882688c001e080e8eb006980804e02b8a4007c0800175011b14801e2832900036080e4c70017dc810811c25c00740802b4f003a0480b4080335f00245c8024080b44900019c800601f8b000360800ab5004a54801c081ef1f0017648020080701f0003dc808a238468007628503c01b6080ab0d000fc082f00e2d60023808002690c6d508098080cfcd0017c08048135430001c,
  0x8058c700b0dc802a08007cd073aa0802008ca91900002080069839d40024080a9eb00092c8022360318002a08000fb172014801842b8a4004a18b83000183ee9c0002e080f265001254803c08001c183cd6c8002085d3f10000c8817a080122b08faa480342c103c0606080d013000a8080140806ebd012a78802e0808eaf00090c809008002393ec69480b6083e1cd0000708036064e04002e540e28000e5a889c0004029dcc001a08005090041b080520803ff104fefc803c0803e110045248008080008b08001cf034695002e08cde2500001880080820cb700023880c4080a39f006e7080020804c5500b3ec8064247c8c0054aeb2d4001a08000e503261880040cb880001a08001c900d034800cb9212c00480806ff500059c806c170564024a31e25801ce080024b050fdc8008080598901d08c810608000ef06c48080184faf7000e401b70803120800e5d0012e480382915a4001e,
  0x8015410d8af8803014824800300ef8f800860804f8501622c808a08020470025b8800a080043f9d90bc8042080088300939080cc08186b3001008801e0801f85001e24802a2cf988003c2c65b0001e0807dbf00072c808c080050900e83c8076080d811006d50812e081ee890003dc81263c6d28002427e620001c06c798006608064490018b4808608028d5002830802408003fd00d50880060531c4003a818ad8006e0800f4d001ae480167d280000120723240024080049d0bd69c803c080110b00b8bc8036092fecf000030805408b0c95000048805a29a534001a0e7160023408305510008c8829e080336b000c84809808033790020d480040e5d64000c5a5424000c08a6e4d0000248056042d48002808007450f55f8801e0800779004374800e08000a3080044f036d4100520801421004e9c80600dcf8c0162080628d00e89881b8d95cc801c80801b8311e2e880640800c0703a4d0804e,
  0x104670000802ea80000c0800c0b010c5880646197a000180801d69053eb080aa0806d7b006f14808e08016450b040080260800373014cd480dc30ecac00ae08000490b376081880353b0002808016db1a4fc080a443fd98005a713eac02047a9ddc00040da8bc00060824907000a388026066d24000a0802b31029958803c0cd4d000240832e870000a8800c119a90002a173e5c00441a110c003a19ff2000206c35e0005292955c00ba01c7b800e60800481003e148090080103f00c5a4853e080217300bca0803c4970b8000e135094001603c1e0003c034b48003608002a5046dc4801e080612d003f0080aa02c1d40010080009705c5bc80020897feb0000e882d008000c5612bd8804e031aec000a265f98002a080a03f00050480124ff740001208046f9001524807408002dd00ca3c801e08003050198888028,
  0x806b2d01e9c0800e08032b705ea0c800a08006410184b080320a5a9c0004080363b00579c80020279e0001c091a9cb000018800ca7b5300062080025f0065d480460800fe929c10080d40a143e700000880cc080208900d4c0837209e8cc02b20800053053bd881b61b220c000615d400001c08045c7000858801201d6dc0054080094f0fcad4800608028c1002850800e56f16400300800989014c3c80280800347017a6c801e0800a4900c07880660802dc7000504803612ccf0001e08015290048fc800c080010f019bcc805a08009250a7b98800e0203a400042691cc004808836bd00003c804e0802ec10104b8808608009230087f481180856d5f0000fc802a0801b0504d8f880ce109474008e50a09000bc0c5fa8006c1ed640000ac06cfc006608000df4d436081ec081a2bd001b7880f806d628037e083bccb0001c48012080eaeb001378801c01f2c000020800d4f019bbc8016,
  0x2dc3a00012027964000a02fa78001436bd40009002e1e000160807303000984801a0800233009740807608058b5015954801808028d50313d48042080235900066080b6083575b00017c806608003059564b880600228b802860909841000054809c17ba4c00c80804f1900067c8076550818003c080058100291080d401e2f8031002e308008608002651cda8c802a12f9f800940820237000720806e0196e4002204a70000120806bef00882c802c0806c9101e614802e534eb8008402b6e0000808010fd001bd0803084d3f00052087b03100012c8018080a6df001a1c804408025f902d40c84200802635002edc801008011e7006abc801a080049d01c0c0803008023330123a08034080012505827880303b6598004202991c004202193001fe0801d5303960c80b60659d800ee02f63401e808000ef6344148066087230001c09a518009c,
  0x802ccb00705c8002090b1a900002880300b4e859000008800617d79c000416b2ac006e0801e6d0036b8805a63f13400100820b970000e480080801f4900296c802a9963a0005801d13000301d295000a20800cb9002874807814ffc403c60800f070628b080380800295080048100d1e101c82253d0003008038e1000a3080723cf7840102080006702fc3880de02d6ac00120800445051b08802a08005030fe62c803a026160001e0d95e4000208005db00346081d4350638000c4871600034080636d00a6c88042051fcc000c08003b908006410054fd00500faf04002408004fd00848c804806a25c00161fc8d80006c926040006080335b000de080065d375c004801ce3c001a0806221000b3081ba7b74c4053408031610041f4802a0800737014d60805408000fb3fb328802a08184df0001a4801e0802ab9004218802c4e05900022636f5400b6,
  0x816abd002efc80ba0804b250021e8800408255010000608006080089f2f8e2480141127cc00a208037030243f880308056d8001c02223000240801b3b02e75880145bb860006a29f43c0078619cd4006c080040f0071dc843208008510038a0826c1090e8001c080563901aa908012407934005401983c0062080060703db80804e045004002a040e700238061e6000980307f000640802b8d010ba880080800eb90f7568802e08011fb182bd48008080a355004bd4800608003770209208042080316d0281448100080e22d000a14801e100000bc8cee0803e03da44000c0b29ac0058080115f027ce48026080c95300091080944e472800a20802089002364801208259ab00084087c2c8fcf4002c06d594002a946c9000160800c890295bc803c401a84000c080019107bc9c802c89d4b4009a31114800620378ac002a0847ee500007080e2,
  0x38a0c000e080014b02b780801808050a1000670802e051fb40074080446f04a9ec80c60800d130017808070a0f1a000900811489003d80800c082d6110009d880140801eef107fc08016080060d013e9c80bc0cd7e402340869e7b000224800603a1380040767778006249ce1c0046080125f00169880ba28effc000e0822cc9000188802808025070258d88030083b2c3000078802a182d8400308813dc0030020dcc002c0774f403700a746c002608003fb00398080124bf34c00280365dc0072080063d3b449880f08ab6b8006008008290053b8802c2db99000100819b9d0015f0802a76a124004e0801d5d02f6a08462080004f144f9c80027629f8008e088ee3700002480a41992d4004208006491e9370804c10f248000809ee389000008800c3423d000787bdcc00040080139100e94080320800107080025901201500e4080280300be9c80fc,
  0x8020ab0025d480420d8570002a0800043080023b202bb50102815a7800542e1d300030080004fb9e83080140802851000758804e080374900394c8510081bc130001848120043a2c00100800a7b0e9d9c803c35b0a400685a20ec01600d307400680d9ba400dc119244001412a4b4000c080064901561c800a0800a750044e8800c08006f700c870805a080108500264c801a32eb080066066ddc004640c1d000d213167c000e772250004608001370311ac80123d6b000008080118d030bb0801c08021490012d8809c08007e14408808042137f040050071e1c008203397800c60801b4701611c83ce08008e952811080062ec51400101a30640060080033571a624800223e34000466ae90c003c08ff4c01d4080015b016a1c8116043b08037042610800020dd734001208451e70002e0804208006b92774e480a0,
  0x76c5c0006baa9980006080025700dc148014072a9c003c0801a6b01870480c00800d21009a3481960800841005ca0802c080b80700063881f235afac00843d637c004c080074500485480c046008c00e40806df70007ec80e6080a673001510806408005990b0b68802a057fe4001e080040962b4e880a8754ea8000208001e7041d34803c0801e3d00283c806c3069bc003c1d839c00f4054cb403000804357000c6c8018023ed40030053904001a05ad10002406947800180805f990008188042027bbc0004088f64d0000fc805a080007108002410280f9033e0f5264009c1cec8c010e035348006c080157f001e7081543e1df8004e08001af00a974802608002f908c3e0802e0801c3d003414805602573800a20d0dd4005a01b920006a0800e21001bcc80c2516e0800c00e00a8000a0801025003b1c800608000710291a8802a,
  0x8011a50366e880120804fbb00143c81d408aa1c003406a3ec000802689400c00804e9b00cc7480165b1fb8007e3d440c023008138ef0006ac810801e1b4000c01e88c009608092ad001ad8800408029d7026910802a08024cd0052bc80481230b40012083668f00025880020800617027854813608064c101d65881d62fb1a400104465440020080215b004024800a5d883800320800a630274fc802a08011d700c7408070455220033008000610dbd8080664802dc000203853000226de45c01740800c5b07b71480082a112c0042080727f00be70813608038b700464482160205c800020287e4002a08449f9000200801e1450cc0006122518004c080019900b8e0822a0964340034080089b008dcc800e08021970172888036033ddc000c34a0e400b808080ad002cdc805008195590000c4810c069f240188104eb40004,
  0x80aa81000754801010b39c00f008011d70014c4805a0800da306fb88801403eb40002a08000e50a279c812608005c9002ce080cc080266f07b9c8803408021f5006720803c0cf82800188949a80018023568007409cee0002808009f70105f0808602c41400900806253008a4c803c0806ceb005954802801f6d4005a080032921ebf8804e0814077000a1480441c615c0088080bbed00126c80244b684c00188561c4001a0800e7d003c28841808000c701300881a45a11100284080a12900047880520800fd1003a2c800e08472db000338801880b408002a0801da5001bec80601291ac00d20800e570ba5e0802208179f500192c80120800049b4db18801a08007c308570c803666344800668e810c0004080050ba24df4806801b0ac0034080012505ca5480121beda800207ea28800420817ab900026c803c08000970800133168155000481714c0438083094009e,
  0x296ec008e0803413006a6880664c4ff4000c08012df0027cc8024106bfc000e79feb0006a08006d929f0f48014617c54017e0805683004728820a17a89400600800f0d0066e4800809010b3000034803c0802c410055548018080944500a04c8012080010d08001250791f940525632bc006004b9fc00020805cd700046080a81faed00136080513500a584801a0caeb0001008003e5043e9080200cabd0006a4d3f1c001a047b78004c395fd001ec080138b00df0881dc080224f0120e080a008004450751e0812e080416b02946481bc08004ff06d73c801c40791c01461620c800700800e3500bfb8804404ee60006a04f92c001e08006df00a950803c13708800780f97c80072036294004a2713300030ac57100048080074f899240801c0802bf3001428806e7073e400960800f4f003e8081560800b0395a044838e0c3768024e,
  0x80975d0040b080c830c82000ac18ade800d803be08000201ce1c0030275b0400180809d270087c4801c080121d0086c480361252e000264508fc0078cca01c009c080067f28a444817e0802dc7015f90808c08005cf878c7880120810bf50007fc804c0801d23006294821812a8a403e80649ec000e0a4c800058080007f08000d31121d100446b5d78001601a76c000c081171d0002c4804a0801e2b002ed0800a080184d000d448068335c4400ac28e8f400da0801d9f006c80800a01c3bc00142af70400160885780054080161506b6d08002080089f06d31c80407549d400140836a0f00059c807c0827db100006c802cb45f440078080065b11c4f480e808181510000fc800627f1c801f472f74000ee08073c1012c6c81fa080092b001eb080780801dd7027a00801e6b20cc00280808bdb0024b480e0086342d00022c80a20800eb90879b0804e,
  0x80026b006054800e292a68007e21df04000c0800469af8be4808a080010702ae9080160801efd018fe4805a08005cf53b890804e08863c900003c8012529e3000020986d97000014801c92310c0038080032b3b480c8030080bc8f002b5480104bdc7400e643137800284acf280006080733d0001ec801208008bd018888806c080263b1011c0801827aa70000e0826fb30000a481ba08006a101ef00803c7ef1f8003008002e7080059300619903848908e0005c08002570b9bb88034083a00001e049044018643a628031e08028ed004a4c800e99e1a0003a0800b9b05d3b4803e0d111000062d21ac00302149fc003c085176900002c80060832c8900008080240483c80052083a1350005f4800208100030001d0801808002a1cd9a20800c08002ef22e278807c080e7cd00231080441cad5800060824ec90005fc809608069e3006f508010080079d003db080260b95725000004803a,
  0x807381001e2882280ae6a1d0000088064080004909ed00814608039eb023f5c80240b2e5c0006068f60001602d7a4003c081c1b700108c806688a970006e1dc09c025602326802120801855000f1c80100fea5400660800623003228801e08001390800287019d3500260a0ab0007809140df000020802e02b55402ba03c61001ba0260c400060800907016cb08014080020900c50880400800509008358802c05d5300004080b62f00a0688050127e680030835a1800e41000017965680800a21fdbc001802f7b4006c0da994004eca8228000604b3540008051a4c000c81278c00540e27540420031b34021005fc0c03b40800a57187324800a08002510586b0803008012b9003510801e48bb5c00180c2ba4000c03a38c00060800871067f2080121df2ec00680800f5300340c80100b84f4000c,
  0x802c8700a684800a170da800500a3018011a080029500c40481ce1adcc8001201e8fc00040525fc000e0802c3900517080161be8ec0054080287507938c817c082ec8b0000ac805e080060706070880141f22c00034080f319000348801408064210181f0819208041bf0003c480480852d59000044811e080006b08000c123e7410012080645d01b21c801e080817d001da0806008019b101d0a0811c08000b32115b8805e40188c009c01c20c002a31812000fc080004710ca58802608035bd01318c8016526b900020080fbe90037d082340801d39032c3880820802ea5000c0c801a14f33003d80802c1704dce080bacab6ac0006abc7a0001208013c300160c8004131f7c001e0717480006516ffc005a31f0f8003c080083360d68080ae080214900075c804e08007556fc7c8804a080315d0059bc805e08183110007388048080181d0ab018804e0808bd50079448072080006b0236288008,
  0x6a6728010814c2f801920807f630099cc801425945400100806ff500387c801437a26c00161b9708003e032ee40022338a78002008001cf06bb488084080f18d00035080644dc2080014027400003c0800167038f4880160e673c00cc679584000208001bb0445c0803c085a9f7000028803408152d70002a0808c0806949001ca880d0803ec800d403608002fe080030100fd8c81e208001f3029a4080960800c91018ac48028080028d05b64480181cdcc400260809e81002cf880103607f800240800151189ba0802405b15800181f9b4800f608003e500a88480c608007cf264ed0808c08031d500adc880241468f0000a08051df020e5c8050551ad4006008001df04d60c80f40827a730000cc81d0079814045a0801e2f00cba0805c544e3800067534240004081b38300009c80121141b0000601ddb400060800a8b2a7a58800e,
  0x807669000738800e08003dfa22a7c80460800e210274b0802008065210047b080240801145017d68802a1b257c0006080015b080025700c45900402e5a98006002e8480084080020b012fc0800c080010f0e31a8802a080095910d49c80c633bb3800420820a4f0002dc800e04664800164314cc003801b04402825e9f5801420801597002bec82480801a93009c4c80ba223000012c08118ed00056881c22202ec00100800cb50032dc805a0803f590199b080840810643000e5880240800737004800804a0ad074001e08025010706f080460804f49003bac8012041280002c0804c55021808805e364b0c000643e1200062080a987001a848028a153a4004208008051bb178800c4b3b100020022390001008083b90006f08140080042547cd1083e20f570c0066080166900dec080da080030100985c80300863b45000104802a0215d8002e7fcf8c00180827e2700006c8042,
  0x7f75c400b8080e73d00122480322a6f58002e08003370d677c818e0800fd1034f40801e08000950c412480a208002930800295014b41003008013df0a17a0822802279001c679bc6c009e08000b501edb8801c12fed000122ef7dc001808627bf000054800201c10800187ef78800404c3fc800140848e0005a080103d008c848406083f163000420824e082c225000214806c023f3c001608023dd0243008038310550000a080251900786c801402defc0088082e88f000264800e150278000c076cf0003005987000040800a67007a888042080015b27cf84800c080204700099c808a080358f06d6f880780800347210cd8819a0800c7300eb7c80900831f450004e480300b8b64009a1e80a00006088644000e6bc788010e0895cc00f6080078d01301085d6080317f09223c80400800d1302204480360800065667b18800c16d34000060892ed500003c804e,
  0x800d2d103b14800a08000c701b468800e06b93c00048d1d7c00a2080006d267780804e2711ac002a0801625010ef08068082464d00094080043c028800420800cbb00d3ec80aa0b60e000060813dc50000dc80160800f530015a8800608027e3003f9c807e0b1a200032043424002e0800c310a6c208036080e615000114800e289118002404f030002e0806e030004ec808a08045050067e0803872a090002450f848027454c0000122043114019c32841c002a080f9610012908096082e4ad0002c480f008029d701f13482ee0803fe9003b28810408083510007c08016080bd950010bc801a12dea00036c765740090080bdbb0076e48072027eb0000a0800e270801fc800c08011d70322d48008080520900e3548024089d8f700002c8036080006b04798080d80242b000280d3f8001b00349e001560800d21011c94804e01c908002c08010fd0e428080ba,
  0x5ed1c00029481e800420bf7cc70000048136149c58001403b840000602a53c0004a47b04007e0800d2d1811d0806e03d37c00ee080f7ff0006d880020847d2500005c802e2000005590e08c008457fa8009c09286a50000108042080486d0124e48004080118123937c80184f586400428744d0005408002d700a008809c080730d000e7081345d3b980268098f2801aa1f2eac042c080c3a70036b48056137da0000c0800c61007eb8800a08738400080809ded00047c802e0802011056148800e080eb9d00083c800605cf600004080139d000c78800c0567c0005a034b0c000e0803d3f000ef0804208004430a0d0c805e080229f03321080866ac67c00340804f750004ec801401ddbc005a0804633002c60800c2fdf88008e0804e8b016074808609285ff00002084f80809275001a90839008081af0003b0800608024cb002024805208254350009608032,
  0x80042d240c9c801e082fd9d00010880a8180001d1f46b8800ec27d7c007608003c70057c0806e080a457004294800a03bd9000020c57bc000a080c7670006d880960807d530020ac80060a1b8000780d953000de08125f5002424807a02a0e000b20800a8500534c84e8080010f98737c80520801ec100df9880c60803121003864800c1e9ccc002c08002a5005da4800401af1c000e080079f05bb8880060f61c4001608013d50053708008072f20006014bde0003a08019b10086ac80b658420000400800a61367f8080f008004d50051608162b583cc0026049f7000281fa04000083bfc30005a0825f0700034c8022080032bb463488014026f50003a08000530a242c80088643ac005207294800d4080bcb9005e4081560e7e2402ce250818023c08003cb0830808006080151f00440c80041841f40120080067f004194806208003b31931388046,
  0x746f400320804b6d014240808402c03800940807133000210800e0801fbb000d7c80d8081447700028c80100800977058ecc80a8080277700f78c808a080032b00dd40808006a3c0003608181ab00160c802802ee6c0030021624007a0a7b100060064df002e6080b43500120c806224412001c6081207900023481c47837ac002e080085d003b1080020d45fc0034333bac007e1afce8000c4eb7f000620950613000014804808261730004cc8024080083f015e0c80225b35f0001267328400aa16f198004008206fb0013f8810a0225ec02b201b76002461e4ae40078080017b0284e4802a08001b70887f0802828248000188bc65000540a97e801100529d800540806b230038608028082401f000db080962dadf40048c5961c006e3b7ce800160af4f400120800af101ff688014081643f0002808016,
  0x85805d00003c80200800269080046901c025038a08023dd002ee882a0080006502b4a880040728a000cc0dc368006e0ab0ec002a080230b0009888016087da7900006c8008180000d3a267c8052081eac90004c8800c9d9aa0003020b3800062938884001c08017090588fc804205df00004a0800b65007e4c80fc081164100015480f008003711437dc808e080092f1c13b8801208000ad080034705652d001e073ed800141ff4f0006c04c1c8024a080091d013be480448a710c00068451100004069d68000c0803df30010b0804e08074b10046bc8038080b9630051dc800c04144c00340422f4011408291650003cc81da813258003e080018d048b2c80be080de4f00111081a00804b0b00041081f8080293f0039408012080134f064894801c0d668c012c0802f09001dc4801402e9b4029e08019150028c8806808003770071c8803608009ad3595b4800c080d7b10067fc8004080044300999c8054,
  0x8181db001d80807e08000f13de17c8004080a1ad00027c80120801b230200e8814c05bb400012025a140012080f517000118800a13205400720bad8000240801bd70c6f488012095c92900000c801e081be2d000a98802a08001b101683c802c06817400040a848bb00000c80681ae0f4001e080090500314880246ab77002dc04ef98003c080047f0294a0847e0437c4001817f36400360800e2177041880320202ac00060826eaf000178803a9540240008081e33b00175c804e0679e80010657ac800601150f8000c02c2800066080735700105c801a0803a63067e80802a32173c002a08005c90128d8803a08003cb02553c80420800bb90091e080fe9fabbc02041df99c002e0800841009480801802b1d000021a494c0004b69b2c001808094c3001a948048081ffcf0011948018165d2c005a093f600062080c39d00019480d0,
  0x71ec0005e2dcc6c003c2af024005a31ddd80032ad36cc03840453dc00c0080042500e75c802e99ae300002080e639000574800c02352400962e52c800880dbdf8003e0803bc300061c80ac3cf6840042080033501de20803c05b338004a049a54004e0809bcb0002d88010687a38007216791c00240800b2d5dc3b4802408059ff00045c80a80804ded001f8c800608075a701996880606605b802a6080563900051c8150056e74017c0844509000194815a0802e0700c39080540800d8d0013088038084428b000038802e08000df017dcc806e080044319316080180802135000790804630857400540854a2d00018c80b0161104006c08050c90004cc800c08015110ce38480040521f4004808001c108002650689ad00204f9acc001e08025130006e881480889c80054080e2790003608332817774044e080ecad0016e0803604e2c4001a,
  0x80095500d58480200801ead002ec4802e08007eb0041e880900266e8009c08483c5000330803203a14400f6080232903af60800a0800aa9163f44805408026ad082fbc804208c3b9300006080060520bc003c080098501dfc4804e03f54000d808000a777055081ca03b794004e40e16000480307d0010208027af000bcc8016080003d0877e080480800305009990800603717c001208014710189608032080150b29b984800a0800b8d17812880481241e80140080059505bf18821a080044559012480a208000430800133076f21008c0f3908002208000fb0193bc800814d5e4003a0800097395d00808c0800329007238801c08010c903d6b081a61ce314006c08020e3000754802e0a4370005416c938001e0803229003a44806e080023300c9708010088731f000030800e080586d01096c80d82ab254009a0810c3d000c9080200801615061210809608052190015a48016100003b0afcc8c1a0cdee08021c,
  0x820b88004c080092f156c6080360880833000144804201ee10002c4016780004080160f019dd0802408000ad0148f880361f99d400420b26680006076fd400440801d09002d7c80460800185da884880320ec0fc01aa087583f00008083960803139000664827c08075eb002d04816e483680004009930000061af6dc000608004e111f148801e0803d2100065480140272a40046049bd80014080017f066cb08018041060011e08005fbb375f4802a0800061080015122be71004e080001d09bf64803002550c001a10dea0005408057af005fd8805e080d0c10006e480a8080bd8b0001a480622bd0d801ccd76d90004a0803a0306d4e481f22465080022080207d00d314804e444a98009e08000ef312eb48054080b2f90018648096c021e80022618234002431386c0090611874002a080020907726881220808891002bac804e078ef80052,
  0x1bc03c0096080009d336000823a0802be7039d2c81b00800049080024103b755008c80c5b400360400780012080112d0a942c8034887a3c00c608002a102e47080f0d4541001c808001fd011e208138071f700008080e3390002e0806608171f50023b48012081310002209ad34001a080357d013708801e0ef41c006408006f704074c801402ea9c00180442f400c60800bcb27c8b0803608004630f439c804e955d68000a7847c4001a074500000c795ab8000a0241bc006208019a90d50108078080187d00f9e08022081272100168c809203bf68036c042760001c08295b70007c8800c0804b59001350804e08003fb005b1480560800fd31de498800456184000123e1174008c085548100008c812c020bac02c808011ab3498cc81be054da00010066480005008006412f65a0806c5d9a78002e080688701409480140836e5f0007648006,
  0x81c21700031c80540df06c049608030a900055881a606689c000a082f11f0004c8801e0a82f4100000c80067c8d500002080011501ff9c801e113a7001602482b001200e0370003e0808cdd0128e4808208082c700129080ae7e4584003e03b2b8007808002dd2481c8804640734c000c062244001405356c000c0804bd9025d9c802e080063d031128805c080a723001990807010d3100006084b8d500029480780800b237d52e480320818b29000910803c080475100cc38812c08002f56e97e08396080cb9f004eec804c991224017602bbd0004c0800089080010d1e36a90026080041b00f394800a5f8d880026507f4400280708b400d46509d400fa08027e30225c080a208001fd91e3fc810a0803899007aa8801c0f44d0002c0a79a800a8080262700b248800c0802aeb02f890804c08245c5000378801408004d51ed550800a051294002443020c0054,
  0x3688680168080619d000b888104083bf170002b0814a0fab9400460800509008fd080480800013080002534800100de08000e502031c803c097974002678cf8000641c56d8018020d2b801e0080254b02818880920a11b9500001480120fd4b0001885a080002a080031d0189748060b5acfc0138080010f2b792c80a60800a1f0071d080560805cc3013cfc803608008ef011ba88132080078d038ccc8058080244d07fa34808a080003b2fa03080360800eed01598481fa0800f5b2d3f7081660800277a00cec80064fa6b8008a0801d53003a14801e08003b342b478801a080199700b1f480d208008db03fa10809c25cc780058080512503a398810408000c1022120800a0802795002e5c808c08027170347b4804608cda800d4b630c0004e0802d9d000ac4801c0800d03008a0c8018080092b002a0c80360ddbb00018080cd97003f60803008002a511f94080184cb9300012033f6c0008080229d00a8348018,
  0x80084166e910800246ec5c001e0804c21000610802408097430001b88048080118d004e68800c0805ffb00538082980800283dba1d0801a1508a4037602ed10001403455800580861fff0000a88036080ece900156c80020565d800100442c80018080025f0c7518804a080472300906480700860c4005c9f7e4c008e0801c090018908092133774004e0800115077950801e4ed08400060b5a78005e080d8e900114c804208000655168b8801e1bd7340054080a757006f3c8084080083f018ccc815c089cc670000e4803208013af000d00807208004b13634848028026c94003e0804ad500de1080240372580036084579d0004e4812a080005308407884b00802543011f8880061b9a44001a080012508004c1014c49005a01b7ac00221380f0002c0807c37003d78808208022f70036b4801408239a500050c810c0800fb53c5b2c80201cd864001c10c9bc003208008bf00b6f88058,
  0x5ed21c002a0366f80004080003b080059f0b6eb1009808010c103ca00800c8e7de800a608003a907091480020831f270002a8828e0825da7000d4c8064080194901689c80061ec0a80078080006d0800233022a890002064bec00ac0800043080049d053d25000e080031d0386c08600063f400058080345500c690805c080085f27e6188012049ab4006c02515c002808073c901002c8072023b98001e02c2d40008082ffc003a080649f001518800c080011b122970801e0d12d4001208069970179d0801e080073700756c8048080417703255c80c8080735b0008e48012080005926417081600860eb70002108390080125f0345f081086a230000aa08051f700115480520800185080064701777900de09d3bc02b20264180014080259f004340800a080101f3284c4800634cda0001408001d3045a58801002a7680008080006508001cf0fc81900300f656800180b37e80036080246703713c801e0800d010019108130,
  0xbfaf9c019895b53c0008080274d01dc9c80520806673003840807a0808bdb0017ec81e002afd4048a08003b3032a48800681072c00440801ca30301ac809008bae1500004c80060800de7010078806408002a1016f508048080007175f8a08018365fd0000e05911c00108c960400781225a40104506c6c007c08019b1026d6c801e080115f000f18806e084ac47000074800c12c62c0090084c2c000a0812d870019e0803808018c700613080160800859470fdc801a080b4bf000ad080ac0cd848005a080240b00693c80c808018a70029a481360800b511be56884320acbcc01d40cb22c002a02f3e8004408069d30076608042d51bec002a0816789000c08808221797400480801a0302222480200802ccf000ca480123653b0001208000b501994c80222879e8001e51adf400440c7334008861b144001a062120002410ba580066,
  0x26e264009a3000003cd18e0806e01d9e4006408001e7046b24802043bb7400227cd388026627fc140022080d96d0018188044080023b37e56080c00801b7301aa208058080009706b2b0812e1a1c1c00d006d8e400ea080056509f1e08008080018d015a10815608000ef04da4c8006081d36b0002088022080069d1475f48018080024b2049cc802a418c50002652f0ac0070096e4c00a802d84c0006080a673000408801e0800527006eac8024b6d4ec0014080806501534c803a05c2c8004a489bec0120061b5c000a0d3a40005a11df3c008c080159b007ef4821a49b840028417c82801729997bc000c0803b8901788c8026080037105fcb0801005fe50001408249650006e8802208082bd001254803808184130009dc802e08012df001b1880621e37340010359b14003804dadc00420803577048bc0807c2337a80012,
  0x80075702dad8803408001390585c080300801b6b000c6080661467fc02b208004bd009ab0802c026438003c0270a0003c080007f08004a303d869000408013d90469e0805008032ed00124080886af6500012080786100507c80600808baf00282c807a08028f7028208800c7e9a4005f808001bb13eb1080202131100034080009708000b30257290056385054004061a94c005a0801a05006228801a080009d04f9ac802a08001eb2887c080461c83cc015e0d5de800580800301483258805a080021d6de78c80126f2850001415f03801540274e00048032190004a085aa1b00002c801e080036d004f40805e081e04003c034974001401c70c015608006bb53e32881ea072b6401b00887b5100005481680892f570000cc80321a26f0001c9c1f08007208000ad40db14801a18470001120858e6d0002ac806e08002f500a400800609f53f7000014801e157b880072,
  0x80436900a174801e02a590003c083de8004c0803cdf009540809046dfa00020080052f02eae080480a01fa300001080301a1fd000940800b1b004728802a097c5c008616fbf8001808141070004488042030a04003a080065301c8c080140c2b18004e0805d6700ebb48028080d27f004fec802c0800f47001bac805a06a66000fa21f27c020c23956403720815f9b000410802a08041b700208c804660d35002183b87e0007c55b648000607392c000c080043f050d0c802c086ddc30001fc804c08011e7075e04804e080703901039880540804de10007b0808c080073709f2a880a8121b28002208009c700389480080808617000a24803408007cf1dcde480c602b62000980821e2d00007080e4080c4d300365883fa0a116c003c080c28f0050dc803208000c50395f8804e24f22c005e938580001e06402c003208206f90001a0808408054a900b8788018,
  0x8029050006fc802608004a315e69080120806cfd00793480540d54040046080064701a8c8813e01faf40026080082900575080060a3324000a0808a410038d080681000059035ce080280802a13011e5080ce9ead0c0012a05610000c080023b08003a1006779000408077ef0005d0802c0800b89052258803008075f500020880cc03e860007c17adf8041a1aa11401fe0a42380006080090772d6bc8054081116d0002c480420800abd0feac08062086027700005c803008003ad0109dc805e080a837001260800e5dceb4000c7a76640064080128f009bdc80a40801ebb0a4e648018030614000c080660701311480400803d8500c0cc801e0801fa50008888026080534b000764807608011c5063060804a0804ed1000a3480a008086a5007f5c806808016e529c3e480104bb6340132080004f08002a1049ea9002c0802d89000ca0801203bb6c03be0a014002fc080178d000f088046080b119004824813e080028101cbc0801a,
  0x9479eb000028800a076a34003008227fb0002ac800cd1e05c0084c1278c00260804d290118788022080921500060c80080bda41d0000048070bdeb5c0032488cc00022080038b080047f00f80500780800443036924803e0e9570007003879000c804e82001740800871023a3885760801d21002fd4805208058bd00439880120802cff0047c4806c191a5400540ca6ec000e0822df9000f88800c0801aa70088908016080077900744c806018c6cc000605da6800ba17f994013408014bd011d5c803c0d444c00060807225001268800a0312b400440960ec006a080091d02d8288024080279d077f4080ae88209c00c215d4e00082084e517000054800608000c5016770800c94ebe8000808032090029a8804608010a31219bc81565bb99000aa080284900f0dc800a2b58b800960800d556e157c845008112390033b480ba1f07e80026404c6c0040,
  0x55bf54001408096e50011e4805e080adc300030080b005f5a0000410bf7800808c10f8003c0811bc7002fe080a808015110705d08072080a24d0032848064541e6c00243dabbc02420a320cf00000880c0080187d1cae58801c01f560003604a364003c085aead00026480740802969005b24803408004a31bd17c807227b95800300454080326080477104318c82e0080a207002034803804539400160802225013c80803e3ddcfc001e08014d500114880121de1e4000a068190003c0800e2f09a6988006384d74002008004cf0033f4802208001b727cbe8822ab15f5c005ad3078000280800acf00d050801e1f01dc004208865a500003080445bba280048cd383802760237d400e239cdf80018021c18001a0828f4f0005b4808e219c18002a1736ac028a080b1d3007b4081e6035a5c00168075e80008,
  0x8000b508001cd05655d0036364650000e0800095695ecc803a08065e30016808014201868000c2f0140006408001a308004e10113b904a40800823255f30802a90c87c0494080454904a9bc803c08010c94f4c84801008000490e8f44803c08000c7106ddc80020800071087620802a02d7f4002408001af142a6c801e08010f3095c6880640800dcd0db600800c0800bb900184880060803cbf000fe4803e083eddf0000a0801e080361100c56c8028030ad400200cbf9c0046080055d2e55288008080100f00534880a80455980054026600000a08090af00177c8032084efef0002d8804c5b8390003e0a48e4001e1c4e1800b208002e360fa1480fe0812eb1001e58821a08003c7047c3484081aa80403bc08008f50a9cdc8052080015b13549880200800481170c48801208002871e7e2c800a080004709600080204d3e4000300800de7059060800c089b23100003880063b0fcc0046080016fc8c7f08018080285d00b880804e,
  0x309c0002a030edc00380fbe64007230f2a801ae01c404021808001510b8664803a08027730024788038091a9800f60800f25007684818a0802965002838809248414400340801c4b11370c802a0b0a78000608008db002454803e080844f005540808408045d90003c88006081237f0001f4802208044ad00436880902bed6800980801a69001dd880640800ad9001b30803e0a36dc00103cae6c001e0d4f28009c1ce0c0000e0da36c000c0802c77011224806c08004cf123994821406299402941679ac011c7b4a9c000a08000355bd23880960803a4b001494801e3899d0002c08123cb0023a880362cfec4008a0805aa9009f8880e8080038b03f07881f411dda000100800595145f8080324ff57c007e080097750d920802408000a7080016119b1a90018084d90f0002d880a6d3ed5c00c208063eb0048e880ea1303cc0088021ccc003c,
  0x25ecc0002c055d0800122a7f640046a0267800d45053900168082b4e30001c0835a02e42c0076080006b0943e0802c0802eb701085880106ebab800260413140004080092b080274808425557c0060081ddeb000294801807d91c004a02fdb8008e0801bef00fc6c803c08022db0d956c803c08097330025bc804a0364180040066048000202ad3c00040ab2e9900000c802c4ee4bc009025f8d40034080df3700053480240801e4d19d2148116080064d00587880f091496801429d9f2c001808009ad05864480321bbbd000a00e2c50002c0801537000c6880ba026f240334081560100018c80120b5fc800d40800b650b7cd0801c0801e950049c880a217349c0038080452b04a16480489d61cc004e034b9800520802f29002b4480780800d13001224801e06751800300800f5b1775288014cc37600070,
  0x78d76001560800257120b2480160800d7901912880480800841014ce880a808003df2297b8804e1d379c0012215e98001a01e3dc005e1ef5e8000606a1f400145af55c0022080015101c080800c08002ab9627d880201504a800340829d230005408006080006b08001af0223bd00120800dd5002910801e0821817000204800290e570010e08030df02c164800c080121f09ca94803a04abc8001808001b10800293045c49010e081ca710008048092080c367001ec8801864c348003c16d8d0009a1e94a40086080f7bd004a908148,
]

theorem S0 : RSFrame.seg 52065231000000 52065231996596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410441444414115554115545051410511555551415555510414455551511445555550514511151411515455551450551455455555555515551455555555455555555555555555555555555451555555555551555555555555555555555555555555555555555455555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065230991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52065231000000 52065232000000 52065231996596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410441444414115554115545051410511555551415555510414455551511445555550514511151411515455551450551455455555555515551455555555455555555555555555555555555451555555555551555555555555555555555555555555555555555455555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065231 * 1000000 ≤ n → n < 52065232 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065231000000 52065230991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065231 <= b) (hhi : b < 52065232) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065231 52065232 RSData.cov b hb hlo hhi
