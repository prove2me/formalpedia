-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065222
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:23.900338+00:00
-- url     : https://prove2.me/submissions/96ec2850-d519-4bb2-a370-7e385e128f5a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065222. Every even n in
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
  0x800dbd01234880540800119030780805a1a3e740024080760f006474802c2c4f8c01360c5dc000b60800e3515755c8004d440fc001e080003508002330b0df100060804c8d0003fc802008863c003c080594b00513480661d7e80009a08188c3000114807a092fbf500002881f808049df0155d8859408018b9000ac08012080236300634c80340296040084080039700651c803c043a4c00320800115060a7080589f8fa0001a080fbe30002a48010086075500005480120855a8003e0800cbb3ed5fc803a08077e10073088032d28bdc00063a1648001002de58009c0807825011490802a05763c006050f6ac000c08198bf000384809008000472f112c805013a084001208006a1002c20800a080260f00467480064e7440002a080001f9d66ec8036a1df00001e0803c11000aec801868d99c0014081353700011c806685cfa0000a08ad3210000b4801208003fb631bd89638,
  0x7beb5c000c0808edb00026480384b46fc003408000e9d5b9ac803c0803497020ae4805c1b02bc006408082610013d483ea08013d900c978800e0800713003f1c8052080008ba999f880540be530026613cfe40018080170900f584804202d4d000700800313057030803c0847cab0000788246080ab7300024c801a054e680084080586f0023f0800a08001990349a480125e4f58001e089417b000084805c0823afd0002bc8064080003546c1ac80020b21f8004880b5c800240818875001180802a2b1464001e080032b08c35080ee2d3264001eb129e8050a08000a708343c80080802597008a948006080323501742880b4080fabd000bc0805410b368003602af8c002808061cd00d83c801413bf2c000c13e194002408163c7000dfc810e04dfa8006c080074b013ae080660805e490114a48034080006d06e1e481280812839003d9480b4080097101a69c808e034b480018,
  0x3a2a00058043110011c0800bb90b1ef8819cbdcfc000380d6e7000c6041c8c008805cd6c02ac080013d080025101542d00aa0800a1f01e8088004081756d000180803e0296d40072071d2000840800281080046300d049012011bbc8000c0ac9400004080cdbb003a6880303a9c9800840806b750119108006080fceb0003848086080068523f098803c01b5c0003c080f8ab0000f8801c08047cb04923080060803d7b000c3c8002080035b2daa00804606abe4011037b4c4008a080121d06964081bc08000e56b1a588438080058f022e68809a246bdc0002120160006408004d502eba880360800dab009474801a080018503ee18800a290b4400a20851f83000060802a2e9fd40006080078d8d36008002080363b002974801e0686c00016095b5c006c08011470bbfa4804208000670f3d3880960804c67000cfc80669c66c000500805c2f0177a0801e28c2ec0028,
  0x33f84047a20ebc0002008006f113e2008012203d4400545d7bdc001c034ecc000e0800b3f33532080040805147000f1880207d9a8800340808f530114f08044a10d88000c028ab00064080c580002056b34001049a0340098062984000c23014c0028080064700249c8006080025f948900804a080360700a6b4802404d47c0154180000562c0dc827e01b8800024644b18005a080025f0239548072037ba0001e08020650007648016080009708002b301abf90008446a58005e080076d130314803808007f700caac8018026f3c007801d0cc001e204ce00280209760007e080032b02d51c8018295944001a080056500e2c0806608001df024acc80ac0a499a900000c808a0805d6500aed8825808005fb33c4f880682fc318000408000670de180800e25897c002e0338e8008c08001b700a4f0802e1ec8ac001a,
  0x772908005008f116300003880760802d1f00168c8078213bf400c808024d700179c801c028c44005405468400500818e630007fc800401effc001a74d6700036080bf5d00484c80b808002a1647a54801e08009eb07ae98808a081897d0000b4829c46a7a404f8081770d00015480a21c6e88008a08e9a710000148016080b629004428801208000a7307b5480180800071095f34809208000c101540080468cba0400180312fc00120801d99027ea0801e07638c001a0828835000df08004023cb8006c081f0b50004b080440809917003b488028628ff8003c080001f0b05808032080050314fcb48004080069d6f6c3c803805773c005208000470800301031b01001e578604003c08068390021fc8098734c5c00fc08417af000274803c08009e3624254800a08003b90128288024080096b001ef0803242f644004608001c91ec12080720801e070008048180080095f0035f481868080b0019e,
  0x808209016044807238ee48000687279c001203ce28003263556c000601f4f8004211d3d4001e888038003608037c901c664804008002ab058e9c803e0801d63045a10803a63e1cc0006080069d54e130804e08009770051b480c00323dc0302080020b00adf084d8177120003808001b1308db08016080138b0028d4807e01e228002408030bf04b6c080140801d7d051128805a080121f0018bc804c080179f004e0c80e6278080001c08bfefd000018803c08003fd459210800e3fea8c003008002a501174c803a0805fe70002a0800e0298ac003441afcc003808057010005b4806608003c71dd5e080065155340034080243d001464805002105c01e0080384100076c82e20800fb300708880d208001b1053ccc82820802b69056fe081542314c8000c735a20001408190f3000158801008f09fd0000488042080a2d100cc8480180803bc303255c8002080003507b5208004,
  0x80766f002aac80ae080169f0d663080660de2e401d208003d104ae208002080254b020bdc80100800ab53338dc8006506250004e0800c2f14e6bc802a6c0900003c28a7d800080803f5f0014688012080c4a500878c80167da018004e0809c490005dc8096080002b0800095576a21004810a670010a08126a700025c8054080e917002a2c8300080060d78206c82ac31b82c003002ea6c000a08030ef006858802a1196dc003605d168003608042c500dfec803e08026f5013760802801d4900072516da4000c080004f07d3348014081a11f0001048004080607900ae54803008000c52ade3c80500c71cc002a886cd0003a080062f00285c806e080232f000e8080ac028b4801703ed3b80288082486300101880580801f4b04aef8800c0828b97000a50842e0903ff90000148072080a5f7003df08132116584000a031d58002a080947b00044480500828aa700028c804c66c0e40048,
  0x800167bff05881a608024df00ad5c8048080045d09215c8046027810003803c260005408005bf0ea458810609e160f00000c80141814fc000a01cf50003c08010a54f49e8802c137b60000a1d69dc000c3b4cb4006e0b3f38000c08230d1000100802e0800be13778ec80362ab808003e08003f50143cc8096022430005a124dd4007e08021f512f16080ae6e4374000408002f90523a4802a0805e070183a8800c080162503a7d0839808043ed0053608070ba0f00007e1d87c40002323000004c0879945000048803808000610557188018080c6a10001888006084761d00004c804025c6d400c008001c100837c802c0838eb50001e480ba08026d50007d080e4080d7830002488114080018508002e7017901001c08008213fd8788060081aa55000738804a078afc0124080005902b2e481680800529499d9480f601f59000c8cb0a20007208038e10008ec8100035cdc0008,
  0x80bd8003a1fe1bc004a0818251000490801c026a480008080068508007090027b90004254b20006208890cf00008c80183c925c00220237480036080157d0a4544806208195bb000118803c080161b03c8c0801808a6bb500007080760800139036d8c800808001bb642db480360223e800782aa6a802ee082403d00028483a8026c1400040208ec006cc189cc00143e8f1c00a2229040009c080d2e90039f8800a08000978d77dc801e08000250b94d88008047cf8000a08298b700042c80e00807be900eaf4801606f4f800180828223000978801a0800301098a648072908ce0003c080692f000d18800a0ee02c0018080365300d89c800c0800cfb0075cc803608002395a8b208060083a03f000060801808035d50080d0801808005b301c800800c08aeb8002c0801499000ad08004080048b02449880061bbc040066354d500078080064dc786c0812c08000890541c88558,
  0x8014b10093c080200800653002f80801c08121cd0000d8800c04e5700018080276d0012008042081a94500012c800e08004c110fde0800609355b7000014803a4ea8600084088b33d00007880662946fc0012080002f71db5880180800f432578c8804e08004a94d649c800c0800a213173dc804a08146f50002f080280803b5900066080b68f6ac4000a080008905e560802601c9540066082076100011881600c43680002090cc40036048838000408001df9ebcb080320802ff503072480b2080025f08275880540800971017be0802403112806600842b80060322068008696a1bc004c80742c0032061cd00084074e2800643bc04000022134f4006608003c7010d9080780b968000401a8500000e307e140052080ed59001d408044080a9eb00030880482e8d78003001c678006c080010f00feb0801c065f880014080142f0c1690800c,
  0x59964c0054080481900039c805608003a9007d00803660344c001008000a701ee4c8098080195b00a004807079236c0042093120004808020b10c2a3080920ec14c001808005b3566cb480480c5b92f00000480363c3d00005a317b54002242f138003808000c10395788016080016f00ff3c80180837c1f00051c801a081a20d0014c880460ea81c00aa0250a8001c081390d000330823006583004004c80f001ca0800047080015b3f4a4500fa080dff1000168800c08016ed0bebf080500806a07002e70804c0800fa10057d880ec5b21a000400a2360003e0800a1f041d34804608279e5000078800208001eb03f4dc801c081458d00021c80020800101127df8800c08107d1000200801018000078bdee0808a415b3c002a06cf48004a2aca0c000a0809815001c5080320812cdf00306480300825f510000d4807608002b308005ab00726100b43cf708000894e778023408005fb460fc084c0,
  0x802f05008f7c803008044fb01d1cc803e187fd0001ea0d9fc00b40b71cc00ea0a82acd000008809608007b56a576c801808017e907c904802e0809535006000805656597c008a08000b5023ec080104d42a000ea0800bfb0278f48084197f040078080006d0206c480e0026e040168080050b0068a48010080159b0029dc85d0089910f00006c802008017950013e480541fbf740016082d70006e080134504b5b48040086d80700015c80122c4090001409c736f000008803a080052f20781c80de08343c1000048802008006793dd228800608000bf08005110495ad005808005bf7f0fd4805022b0a40010448b24005408034f101968c800c0800e7500f21c80bc080033b00c61c802208002bd7958a0809c0801139004b488054785d00004e08048b9000c6c8026080079f05f878800c08005ad00460080360f392c005a080dd15000ca080d21ce03403640800a7f02fab480240802e1902e52481c40801bd903f23c8028,
  0x97af802da0800fd9044844803c082701d00014480920802cb3000688804208017f50042dc80601a89ac007008e4ac000808034630525bc800c08003fd011c848006d6b8b00042291604013c08000290ee50c809e08084af001a98800a04dc7c008408a5f1300003c84567820d000da0815fe9000a7c807e08008838d8200809c6c243800e459bd0000420857a3d00007480b4060f74000a08018771ef90080120800fe9005754809e06e320000a08008f971613c80260800d3d002ec080242cc488004c08009a300852080a8080009703f990803c08024af002e388066080025f02f10c80d26686b8002c080101f0636b08004ac9728000608003b3012b3480600800653004ca480480800eb90012248078080031d009a1484980b5a4c028e0801ead005e50802635d644003021a1cc007e0800f0b0014f880060801a7d0c9b448004023754001e08013eb000cd8807408003a1006c708022,
  0x8015410cc744800608002410506b8808a080164f1108bc800c08005cf3039b480300877f9f00002480380802a4f0005848030080014b08936c803a080097100a75881103bc9d800dc0803599005520803808077d5001930802a081059d00364c803a080ac9d000d38812e08021c10039bc808e080258d02b650803e10833401d2504c900018080b48b005ee080e4351f48031837540801f40800cf101c1c080600c3a0000520809af30013bc803c0804f49002a5480c80800dd3011d7c800605a4a800046cabc00014080173300e7e8800602a37c00b80bdb7c001a0800ac10094a88024033260005e0800ddb00ffcc8086798de8003c08004b103dbe0811e080049300321c80068106d8009c080006b049020802a0818ed70002f48006986d00004a0804c8d00077c806a101568002c080637d001c4080e80802f750921908294050fe80044080004908000d32180c1004c88ada8001808000c5080040f04f0f90050,
  0x2b3fc002a095f52f000010806a3d1184000c0896835000024803e02cc080028b00f58000e17381c000a0618180002100000b7fed9c803a0800083026670800c080236300bb0880720810e650000e48038080368f0007e4800c12322c001e08008a5018c508028080202911a0608006089ead100009c8054517b540074469dfc017e149f88001808036590410e8803209d424003607acc8001005983800388744980046080230b03f1748008080393d01beb483905c671401240cd83c002a080042500972081b809da289000010820408a8de1000028800c12703000060816b3b002ccc802a080210d0b6e908054a12618004c08036f70028508030080008901c590800e0591a4000a080010d0800259024421002a51cc9c007e0800a1f043ad080fc080066501ea3880601743a8003664b1ec0026081eb6b0006e0805408a5d8005a08032cb0042ac8118,
  0x345724002a3d141000a20801565003d94816e8167d0001808418f30000408010331da0002008ba457000020801e06418c000a08030c704e990801276857c00840807a5900204c809e0800b15001798807010ac58001a0819be90001dc80420800653006410801c086b4c5000138803008023ad0204188008080b7c10007e880067e1fb4009408003df00393c803e1a56d800fa460d04048c080091d00494482b8080be8d006a148060080035900594c80140829e610000dc80360800611119378801c084dfb3000150806608002870486cc801808005db13103480142b600c00400424d4001401d29c0006041738008408b790003014263000041b1008005008013070049a880ba146d8c009c08008f962053c8024080769f000514801c080548f02c88c80569447d0001c080074f006fd8801a088fac10000ec80660802209006158894c0668a000140800aab2ca088802a,
  0x6d1fc002e080026b032508801a1afedc00d008202d5000c9c819a080163d01dfe080d60436bc0008080084114af648582080059300b720803c0d46480022188afc001a080238301987080160804c7301be1c80a819a244002c0cf1f4002208038b70088c88006080c51d0006fc801e0802ec1001110803008001e70361b0805c08044ab01557880220897d2d00002480063b1468005a08066950003e48042080083f03c4b0800e0806dcf000524809a08007c307fce080020653240004080006108000b31e21cd004402abcc00102a447c0032044978006403ccc0001a080014b0800359051b25007c086ec4b000024805c0831bfd00049c8018081f7590003ec80640f3fe40038080047f01c2dc801cc6e0c400ec08021e500ffbc80100800347254cac80e0083616100010c801c01d18400840858b050001448068aec49401cc08260ad00101483ba08091ed0004088150080151700271880864a3164006c,
  0x6e280001e63a614000e35cc48000608027c10158ec800c08000f108005290275b500061928180096080018504481c8154035a6c05e808010930984cc80203d63c40034080085d008604801808012df2cdd2c801a031e88003a29037c00ce02fd8800720800dab49ec04800c02df340004a7f304006808093b3008d8c801c080026bc2a72c80780801cb7014ba4805a080024b037ed8810e0810f510029f4802c080f2a7004bbc80100242ac0012110c7000020809949009de480160832581000060802008010a302ebe08054080049d1880c8801608002393006248054080085314ffc48038080006704822482a632c5480532b6ae4c00ea06c0f0000c03895800061e3534001e08006ad071070800ca99fc80002080051508005a7003435000408917a100006c8020080250103abc4801c080069d02598c805c080008906cdcc800c080bab500019c80281270d40014087fba90000a48114,
  0x6579800cc08007270025a0832802ee9000f208a30ab00001c802245f2e8000606c504000608190670000f0800215109c00420826d110001d88066072754007c024654002c05e37c00220e2458008a080014b208884806c067e0c000c080010f080020b025b0d00086bea5c003c080009d080013d048b15009a067d58022e080029300ac4480682b9d44003c0800e5d06aba48030265bbc0012080009d6d8d0080540800b23041df8805e08035b701884c822a166ec8025010453800800814059000178817a2a559400460800b6f028c0880da0ccdfdb000004803c0800da30ea50c8004080018501403480480801e0100a224804e5950680062080359901723c8066068968000a08006cd1b90fc8002092fcad000020813e0bd25c00a008008db04fc44800208043eb0018a080400f1560005a0acb36f00000c804208fb729000048801e0803e4100eb2c808a08de5bd000018806c,
  0x8296870001e8801e6c957400603e53dc0046080128f0609f0808a080624b0230f480383ecc3c00102df99c0032081f16f0005c8805a08081c70021d4801c08024df0730448002080258d000a288034922050000c080013d02caa8802c0802b3100058080101dc8e0001a100005956ccb480fa1800007350e088020084038005208000a3a20384817a08003299ba420838a082b0e500054c83720b3cb8004808471d70004988038037468002a08039cd01456480460845caf000348801208b24fb00009c800608001b70a0b7880387271a800840882229000020807e6b58c4001008040df00b0ac80620c110000422ff7dc002e080377504bde08026080097121db34806c0800ec3002224801e0800a3904c540801202671c0088081ccdb0001148008175684003001c4e400a2a7dea800420466c4002821d23c001a050770005459f878015408007610a4e8081c4,
  0x8167f900120c800e08000ad08001cd04aa29001e080217d05164c801008016c301af04800c08124bd000b4c802a29697000e008019a30afc70801008098f900027080960800a7f4beb2c80060ca3c8006c08028db000a20802a082b64b00029480320f4fd80004080045d006120801e156e340044082255300047c80d00805f950029f480d2080040f03559880860228ec013208a00f100002881c001c218028a04c9e4038a170d800060081cd2d000140801c08005fb1b52088060022ff80078023718001e0800cc719af048006447e10002a080079d003f6c80501ea55c00100800481126fb48048071304003e082b10000a08011f502166c80261063f0004627fc5400788f505c002c080229d00146c801208571800281eaab8010e080069d046c8c808a02023800aa349d2400c0024d3403c6080110b000f88831c0800101c70800800808004eb08005d10056b1000c,
  0x852907000048801841a88800f80801543002a08817240b03c000c527e7406ae0244e0005008005bf0202c080607ab4000022046a7c002001a51c003c080ad05000374800a080033b0140d0801808004ff01a4c0805008008f95a6f2080241dd5d800220801df50037bc80021fc75000540809aeb000ff8800a0803c7100522c8012080006b02c370803e0d19b400cc0801aff01b1e4802813629c002a0700f80062044a8c00360809e6f0038f880060802f0900065c80a20805293006ab880701d2c0800080800773163258808a0800e3b02ad0c804806250c037804506401ea0802ccf005ee08356080283d062564800a029ca0006c04b7080036080653900de2480aa080401b00ede8803c64b19000180800c5f021c208052081b3470001a4808008170ef000a3480d21bba88000ad1a744001a0804b6d0004308006062804000a07cfb0001e,
  0x9ec138007034294800c8026458004e01fc64007c1082c400480800a3107299c808a08010b101c50080f202ad4c032a08000c10688e8829206a704003e0484e8001008067df0025f880c608001f7468e4c80c2080007108008ef0255c9001208044bf0010cc800a080071f003fc080020eeccc008e08f0bbf000060800808006c5004c30804c03fc1800d203207c0002434db0001e0811821000424800c02e2ec01f60800e35001290832008a830004212f46c006401c05c020a080096b008970815608027c50005f48012080042d057ea08044079e28008403c35000525f0cf400140cae140006100000d79b058801809db58007c0847d17000090801ec05f7c004a080063d0041c0802a080269b09e8fc8042085c4e900002880486b91c800300804115023168801208001a3018304801e0801421001708804808000c5085a48805424faa00004,
  0x8004e100ccd880200593c800dcb64c000092080006d08f62c804602c6d000020800a750024f4802a0a0df8006c08000b5022ba08012120af40064204714001a1e8000004c08010a5011f58802a0801ea10007ec802a080468b0234c080ea080c18100366c800e0768b00016080202d0ad8ec802c080af9f0022fc805408001c905539c807008028c100ff2480360800223214038801e080044300980481fa5799b8004c08010af000ff080320aba04003a08001bb080035501345900320801d4100572c80280805a67000edc80680b8fcab00000480307253bc04c80808893013964823e0c9df80024a9698000420800bf56dc3ec808c3d9834000c7b788c0046086c19d0000c0803202557c001e08000ad02fa20801e01cc4c00120844117000140801601b21c0062080137b01045080520806b5f007d94807e0aad30007868dfc0003c08f7d80014170d20003c,
  0x802a5f00e234800c07ba0c00a833817c009c37bf74005807e90c0006027ac8006608041ef04716c803208a69f3000028806609bf2c00120675e800700837c390001c8802a080134f001aac80d808083e700030c803208009590021208094081ad130001c881f8080007f0525788110084b1850000f8852208183250003dc800c08014bd0019b4800402c3dc0006227b08002a1042d40006080147102f08880b0080085f00cb7880a80801e3d0a5818803cb1df70000a080145902382c80060820b000020800cb9062c14807201ff4800b4024bc0006a0b985c000c0abccc002008052eb00927480580b5494002608013ff001298807c2f4de000120e66dc003c302fc400240800059542124802a3ac48800ae0c9ffc029a080b8d50009d8802c0d8d0003c60d134400121839b0002a3e7f4c0046080042700b310803c,
  0x200b80018080004912ebc88036026eec00a2080119b022098800e087d4c002a0802291000938806c080481d033580804008063e9000900804e6938f401d008127630009948132082817100032080780800be160077080d0081286b0005d08024bddc98000e08112a90002a480f60800b99003380803a2f7a14006e0d9ed0012012de50035a1dd3ac00160817e150002d0800e0800e2f095f44801c08024bb0058a4804e173d60000c0801bf7087a0880322ccbc400520800a61002700811c080c7390016e880220d704c0030080824500021c80c02c6004006ca24a0400e063cc1c0010080007108001616455dd0036080207d000d80803008044db0008a080440801ab91c2d48808a068884004c0800755017604803003f9fc001e506df000b00800851058a5080c04d70b000fa08016a9027aec81c4151b2c016808000bf080012503c14d0214105f240014080c7670002b48018,
  0x6e8e800be3dfd4c004808114c50001148024080010d00d1948084027c5400ccaaab9401207404e4006e0785f800d808003b90ca888805208003df0c90cc808c080b14d0008d480120e5118002e272844003c080013703d2cc8006080044399e6e8804a08003ad004c94805a0801afb013340801076c3200014080035b006428803008001c900da6880a208121570001cc80ea0890ee90000808096155944009408917ef0000cc804e09abf00116837de40108ac616c005a080892d0002e082a62ae98c00a208294310000d08016865fa4003c08000e3032f34c03008004cd0218dc80060800515038d008036081357f0000fc803c08019b50144e48246254bb001da08003d10066cc80182fd714001a09f6e01000008801808217270002688058a9f99800440802983036c1080960e0f4400040801a8901425c8038085be8f00013c800c0805c47012d54808a09370a1000040804c,
  0x80023b0067e880040800dc70271b0804e080442301878c80144a5864001008050ef034c5c801a0af10800280805cc30012a880325b8914001e0800b2901190880220800329006534801e12bc5800de0800b7b00c3b480140800c1101159480a008066b5015c84802c0be91c003a08bf1f7000018807805aee80140080629b00b7c8856a02168c005a039520000a04fc140050080af7f0001fc8070713a5400180820c5300050480123add48009c0800971021e40807208002bd0e7ec4800608044ab01197080240805f99011ad880600801d890decd8800808001b108007c90090b900400801051006858801e0fc6b400d465bb8c004e25067801182d80b800020800dc900461c80189a831c000a13b840000c0800a3903a18880a808040eb006828801e609b94000e080020b01a20080520800347050b4480560819dab00019081bc0387c8043618330c000819adac005a,
  0x9303c003802744c00c40802f090414fc80242d3084003c04734c00140800463b42b8480361e25f0009608017b3003dfc80420803eff000a0080ac01d8c8001208008e90053ac801e08002d740f998806c081fef7000b7083540800dd52dd45882fc1a75b0007c09d9b9300001880a20804a8f0003fc8020080316d01fdcc805a0801ff3007720801208021fb006b6c801203f118000c08000df0a8ac080160800b1b001ecc8060082162f000f84802a08051cb001e00800c0800edb00298880620815d3700051480340800b51a9db2c80560802b97000770800c080011b10ea7880f0080002b0962f8803a086cb89000084805008c4c8b00007c802208008a5012240804208009853c29dc8002080060d03db5880a80d9a780010046db8011613bdf402f4080015d50068c8502343b90005a05baf4004a0817c590000988012195eb4006a233b5000e6a098c4003408002e701cee480309c6bf40002,
  0x948669000014800408003b302fd54800e0810e7f00047080040800427025338803010de980018069fd8004e040e6c00f20838c9f0002d880e4080067f02e5508070080043f08006d9006ff1005008070a50003108028da1840000608008cb036e34802c08094970050cc800a08003a101f4e88026080333500142481720800a7501b258809208cffc011a0822f8700014080fa08016f9001a7c801e3329d0000c08011c50d294880060800b5d02d33c809008000e901434c81c808017a501a1b484ee80ec6000400800b57036ea0800808043c7000dd0800c080023908002c501a559003c081a5a50004c080360801a4d002e6c803413248c0062046dc80054038a80003a02cb8c003c080265904482c80080800aa9006adc800608137110000b880420809203001edc804008099f100818480c808209cf0003648082080003d153120800608302710005dc802649d638000a031d4c001e0809505007b7880140943677000010810e1e7f84007c,
  0x41c8b4000408001a308002d702ef75000e080050900e248805e39fce4001ece35500006427b3c002a080018d08001df020851001eb6259c005c0dcb5c001c0800b6507623c803608f17800860801c4b1484ec809c08003a900a57c8042083105500005084ae092e2c009c08220af000c0c80380800dcd4c7f8480220800133080039700f88901d408003590186c082360e85d400040306b400020802b33001078807c0cdfb0000c080027712a548800e225cc4001ed78fa0008a0413bc00a6080a42700c180800208033670094fc8040da838c001808081bb00177c800e0808f15000fd08010090cd4700003080020284ec001c082eead000114807a5ee8e000160a4e43100000c800201acb0007208398e7000214825e01c2d001e4080004984ad58802c0821085001570803a086ff9b0000b4803c093606300003c823c021d3400c603a48001fe08994f10000dc804008009250686c48038,
  0x3f404004e0801945173e70804c080aa17000198800e3af744002836966c003e080127d0033b0801c0803e2f000918803008014d5266628807208002f92386bc80240800f5b0014dc8008c0085c000c266164002a08005a703c3108088080067f033d8080ae2742fc01dc08000ad33e074c0a6080044f006f6083b614ec9c000a2f4ba0002c0800c891fa4f880ea080109d052024800a08002572cda2080306b940000680829b3d000670804603791400f67cbca8005408006a32c829080081a0000005808008839d4130804e081ba0f0000e480244897ec000e0864a5d0000b080160807e710002948014080c38500058c803c5426bc0090538f9c003c0800f6b0b79a480120801d7b0821d8801008006bb7306f880549c0f0000aa329d7c02d608015650c3400815a037fec0006080170f123540850005794000040bc3880014b8fc70003c08093950041a88006,
  0x1a4acc000602f5b800721c4a64000a1eb7f00056080472f000b9c835e080195b000f7881fe0800241080030500e13d006c0800dcd013d4c807408066cd004ae4802408004bd01bc4c80401355340042080835d015720806280190400ac08009430427d4806c080136d0f05ac807a3008680012049a74000a080406d01ca4080540800b230017588074080240b01c67080362ab5e4004601a5f8002008201fd000da88198080363700960880580806b95007c3880a208002dd02118c80240815db100036c80060800233029e808038080602f002170803608006d90454548040080574d00147c807208000590582c080aa05df94000608107a5000f208006084bec002e080160f016d288066080403100fb1c800874296c00340a9d76700000c80c6086e7e30000788410428a8803a0069cd800144a16a00028116c700002037ce400360d9de000100800035189fc0806e080305b01000481bc,
  0x2f05d4015046eb040026084ac0002a055a2400063d27a000900451c00006080037783656c802a080ab5b0001a0801e0614e4000c032b6c00d00326dc002608009774416a080721f0aec002e0803bff000960800e080023b14e0fc800405db1c00ae080020b05f2e08012080094d0069b4800808080e7000644801e0834e4d000250807208000ef01c9f482920523c801c40803b890142a080280800c89149c70800c080166d00574880360560c403900800e8f023fdc81769be0000010080f367001860803c080051100d188800e082327f0005fc801808004a90111dc804608000e301e8d0800e4a6ef400a8080010d0242d4801e084e32500011880764248b4001808085e100048c801a033fe8004c05a300001415b068002408008cb108830814a08042b503ff3482020b40a8003008006558754a880c608005cb1537a4801408007ed0457f48040947b8c0008,
  0x801c3d02d78c807408076550049ac80ca08010e70029e8804e13b56401b80800e35002d8c81e0080214f00661c81da168218001c2c56800020c9a6c0003a08001910405e48038090585900003480820c5f88010a156494027008008c30174d48016080062f2d8c2880025b1c8c00102e18bc00d2324c30009c03d8480006042aa400840800e170010d4806e0804d8d02835881c002ef68001e120534001e080119b03a6b080081a3440006a7a238c0012080032b4c3968801405066000580aa550001808027530959408062081a0f3001f0c80c409fa40100000c80365bfae8001e08030950006fc805032c6440024080a3c70027d48036863168001601c734005611b8e0007620247c001802a744002005407c00784ab64c003c4456e400e208372bf000168800c3e92800198080b5d5001d1083d2,
  0x8589c7000300804408099470001b8801c080023b009e40806608025310607d480aa08003131203e083b4044c08011e054d5c01640809a4f0041b4804e2260b800101255680018081c53b000fa8800c080c119007cb0800224274400ee08022e10249f080860197cc001c8efa6400021f05f800ae0805135000b748028080030500c32481e681a3b0009e118bd4000a081497b000240809c080004908001eb3853c9007a0805a2f000d34800a0802b7b071e8080fc08db325000048860090fdc8006012d6c8005021375800060805fcf000884802ac301e8000a080f70f00015c800208024fb041a7080060c9af40030087399f0000bc8048080044301a6bc808a08000b308001af0427a1002a023dd400040464f4001a046af000960802a5500067c805826013c00e07cd434008a063e2000040802ac503cb8880320238e40010118bcc007223f490001e,
  0x24e280006208004cd19b8fc80660f2f300004080037110531880ec080ebc10005f080c6080050900bbc4804803ad54004e877ef800540974b0002e0802b310c1bfc802c07a0b40034080027700d35c801a080009708000df0524e1000c29cb28005208007133f37148072091d400060080534700450080060800b2d044fac801e08005d5017e08802608003fb28c0f4807c0bc16c001a03e9c000780801981011c3080969da3fc032408011c50011cc800c0809007000814807e08059170003e880164532dc00665ead900026a9940c0594080038b90d094801261e4b8003459ac90001208314b3000084802c080092b0039ec800a5352c0008c080035bc27b48807008060730020288018084b1c3000108805c0804e370003208022c493bc000689a5d00008be7f00004008001df0793808062080157d00adfc80be080010d034bc0802a08176ad00032481b808002bd00ac8480be,
  0x8089db001000802e032d0c002a080ab0d00ba30802a080512302ea648006080015d08001b70f51914080100033b0056f0807060027000da2d1ef400b87306ec0026080245f02d6e0802a0ecb3400dc080a2c5000d1481b61a2ea8013a091095300004c8328053634001a08019ed000df0802e0803be302ad74802c0800373080072700405500600800347067924802204a388002406b610007454e318000a080006b14940c801e080193300610880020eb394008e0805597000b8881e60815263000384804808016ed000dec806e080023b10dc20807e0a9904001005df6c000e583f880046098ef9900000c806808042890147c4807e08031a9007cd0803c08008cb022af880a0080032b0e5d28802a0803a2b002db4800808006fd003154804816b14c0082080019102d960814a0803c85007134841c08007d3005044806c2391dc002a080132d01d1f88006a624ac007c0560940066081f8a30001c8818c,
  0x199e4003a4d05c802c608039b300dd1484801283e4023e0240c000783cb010001a6a5fc400061b4f9000300bf870001608048ef00756c801808001f305e854803cba5fc400060800d813831f0802a0801aff00ad7c80781516bc000204b44800240800a6165af40817a045a3400340831e970000b480080808c390001e4803408000ad080023904e3cd002a08010850841c88080280e8800640f7e90004e4c89e40066080120d00b0b8800c08003770042f0802a080f7730019ec80ce8c1fe002565fbdac0006080999500037880060802a1d00c51c80262a11f000040fb118002a080099b0facec800627b4d8008008006230030b88100081d23f0000d883200800133027a1880b40380c0000a01995c002c11a19400460804273007ea880140803095087860809608006df27133c80787b067c001e0a4be800160801d2104a844800e,
  0x145dd4004008de949000054801e01c41001320800a63046a6481fe08000830f573080de08006490d9f1481a60ade63500000884060801c4b0fd01480748adcfc00e8080d6ed0033e48030098634000e372ef8000608774fd000104801e135560001c08009850267a880207ecc280040081a11f000468803c10da30005008038a70037108004c76908001e0800407019374800e08000c10e9590c01008066310006f080500809ff5002450802211e884004e0802ba50acad0801401e1b8025602b1dc004808020fb006f54808c084d03b000154803a0322e005a208005090104b481a2466638001404c2b00022175fbc005c22eff40018080052f1d5fb480360800c832d8e88802402d0d0002203e7e4000c10cc2c001a0801ec10011808034080a6df002da8801e03162c002a036348001a041564000a08017330012c0808a080005902d1d48038,
  0x8009ef003240800208004070233d480120800821097f8880360801369016d54801208009a90094e880280800185053958800e24271c0030080177b02cbc48016240d50000e499e740034080147500f474800208171e50001e88010080236b000cd8803608198e900149480020fa0580060080015b080038f03fe0900660826f3500097c806c0800de710f1e4804e08008832293a881ec74d2e000a2201cec01a40801e8902a6dc80340f818405ea08556d9000298800a08170e10000fc801e080062f029ef880505d6a78002e0800851090324801208007eb0141a88026cfc1dc005eb377e0001a080103d001d9c8022034458006c01be7000de08060f5027dd480143168c4001c08009eb01161c803c0809b6f008c048008aeb744000c277ec4008208107770026d08020082c6f90005308040065cd0002a32436c001408056390008848016abc7f800120800053119a54806e0800443102b38810e,
  0x7b3b40042080025100825080620dc27c002e0daf10005008dc921000010804008028bb0010b08024080310302782880c808774370000b8800476a31000de5d2dfc003e05ef5801660ba23402e41c6c04008ab3933001420802a2f05256c802a0802cef0359b880020807f6100023c8058067074003e5810c8002853f0b801d60800f5b00a2c480bec09b10003613a4540086081a6e7000fb8806408015c5072810802401a3580036080002f080085d06c4a5001404aa2c003011d49c001c043014002c08000d30347a4800c0810aff00118c802e0b26b0000e0d772c008a37b740002a703edc006408001af008394809208005d50028008034126e58004436f83000cab41b0c04081beb7404b00800cbb00426c80141510ac004e01eef8002401d90000285f7c900054066a680024,
  0x803929003810805407b648030221679c0118083fab70000cc8020081bc370000a4801e08021850009588010064488004a36ff5c0054021c5c002808002390610ec8054150b04004e081aa71000ca88252080102b025a0480720a080000320c357990000048010522924001433f6dc001213cc1000420243140024092231d00001c800630a868004009ac0800140800095096d90804208092ab00033480ac75651c01100bf24c04e616bde8003c052ff0002e0806a9300aee48012080df5500057080620803457000d0c8016589e00004808320f300015080067c45d4000c04337400c008008cb101d848014022fdc0090080023b00979c81f827979c005a080248506c8608028083c40900015080620801bef000a64804637e2400002025e34003a0a6608002c080058f009e90802e0802e930057e4803c273a440054,
  0x80044f0157b08002080279b0018748016088895b00006080bc02bc78000408020ab04b060807e01c41c004808015431a56d4803e02808800cc1ea340001812607000480801d1b074d80803a0bbc4400500800223016e4c802a1a9f9800103d1c880020080586f0020388034be4850004410b30801ce0800a7500df3c82f808020c50008f48062642ae800ca08660402f610d81800e4080808d010310803a08e4ec300002480c21ddb78000a0800d03286674803249414000ba0802069000944802ea5a2f00006080005305b6bc8018119364000e0800e6b00fe08805ea5414c001e025920001a304c7c00460801fe108e0e0802c080065b6c7f588058080033502b818805a08235c009e08000d308003c701167902760823641000674825008015b51193c4802c083739700034c8004080141b016974801408035a1007c1c805e08054f7000468800c0800bc306a2008018,
  0x1a5d8800541000007ade5f080120852f630002648096c5fe20007a080078d503fb48006c10a2000400810805000120805a06ebbc0038080169f0a32dc805e080002911ac00c01428eb180024080321702a0d0808e0acdc4000c6920ac000e08079b7001640801608002cf191cac80180803085000edc804208002ab0800409005fa1003209fc9010000148066034c70000a22ebac021e081e0070001a0802e080226302a6fc80301765bc003c1dd8ac004887cef4000ec01a0000f408157c300325880781e78a800066d23cc03c67581900138080315d00372080561982fc00607384b4007c56cf1c00022dfc08003a084262f0000cc800e0a5298001210767400120804513000a608064080cee30003d8809202d72400b8080015126862c80600801d6900b3f4800e57f308009608fa4e900001c8118522b1c034e08004a9009e108090,
  0x118e24002008007e18d9b3c8076080055d4478e88008080c7bd007958801e0803325000c7480362d36d0001c05b6f800260518e4020e0803b1b0003f0818c2eafb8006808118c9000748803c08006fb010610800a2fca6c006808000c7080061701432d000c09577c00120800a7b05575080425119e40136081341d00132080f87db3900012048b0c001e08000ef227bd0800c080587b000928806608012b51cba6c803c0c431c0006033f680040080358f000c188024080004911a4e0806e080096b0037dc80164eb7a8001417ce30003c080022d00fef881020803b3900d78c807609c16ed000018812c0804db102d27080180801b23000c008024080061f00fb588066264c240044027244001e2e56c8069c041410003a43197c001e08007ed01044080921fe70c00580501b400080cd2bc004608001fd1b5850800e0832e7300010c80047d88e4002a,
  0x10baa4025e020e80004408106c90000e8806c0800b3f10efa0802a080082900d724802e08002f90071d082e808002ef178620801a0bea0c000a08005d1016458800c0801b3b12d2c08008080ac370002b0801601da24000216ed00006c080091da9b668803c0800083029810809002827000be08004c7033d2c80266a9f48002a035dac003a0801d7500d80080060800167053fc4803604e8280002135f5c007e288098006c080022d14d67081b008002c5518c90821606b434014808009495bc83c828a0803383000b80808202805c005608009f500197080340803d43054b2880120f1dac00780d7de4000c3665dc0020090ea4003c0cef0c0010198324003c08000496f9a5c8066045ba0001408002770a863880cc08003b300b8a080fa082085d0004a4824c0825b5b000cb4800c081631b0007148008989bf40076515f400020080011b00ce808076,
  0x440f8c000c08029690109b48070024ad400240800293012f9c802a08000b50242e880da0927940022465e40000c7cedc8008a0804ded0183cc82420800d5501bfd080e8080de4f00054081a0087a9e700008080240824ab100047880b808018e5001e18807e08000d334aab4801808000ef09f39c803208005cf224d388022080e9510004a48012080410900ef10807a0815b690010fc807808168fd0006bc81488c4d4401da08137e70001f8800e0801ca514c6cc80a608014e30072c0805495e998004a130e44000a08012c12732d080b60b9f1f100000480100829c7b0001a480120800355008f4080140804d810019a880d808151a90004588190080191b19eac880c8080013d02e868822c08d360013e08044c90015b4801a080a88f0028d080180802221015380802a08002411d43a4801e025490005207e59400129925c800b608000ef03647c804809628c0076036e4000ec08016f70068a8806404dd6002b2,
  0x801c330f0124819609aa1002880e4300001e09d98c00420800a7b0086408050080da1500022080602143a000120800481080050900b3b5002e0801aab15b460801e08008ef0206948032080152907834080460211440044029a1c0016c6c48000620800f2500124c802e0802d3b03c2a08020080a44d00046080280802c7708df9080360e56d400f6080074b08007ed0028c900020813427000374802402fa7400220801e2b0288d8805008000891ec6c880b45409a001321b07ac036a2db718009226e064003c080051500c5a480840801edd005474805808008c3b37954802409a3ec00f0080992900110480e6028ae000f6080554f00033481da06a840012c08068170081c88022039ad4000e082a48500047880821411a4004e08000c108001851a29090014020bc0000a1b29ac006e0ae970005e080160f008dfc80260bae3803f42ac5a000143fcab80036,
  0x180000737fe9c81760800c2500cc2880ba080035901ad4c8070080ece700039c8006080d1c30040c88024082bc09000150801a08001195a977c8012839f38001e03970c00460800175182eb0802c0a7e3c3000008807e21ef5c03de08001bb23f360800c964ad8024c087a509000070818008045f5041d50802e976c2c003c080122b000c24800c09513c0012080048b080052f00a4a1000c0801345001d8880360800b9b04386c8006083d1390004b0804808004e1db1200807e0801f9101c044800c08001a50168b4801802b89c001808005270204fc8006080c137000d808036080a0330014ac80b408071c901a3348002080008b01c5e8801e4e122c004e7bbb30001e074d14009c5793940042081fb6d0005c880c08e67f8004c2e38c0000227f4340034080095500222c806c1a31b40030023544005408004196b8ddc807e0849cf9000228828a024a1c001811a70c00707c8504008c,
  0x29b6700018080009508001cd0ba441000a084c5400c6080c3ad0004e08002266f0c00040803cdf001d0480d41dd79c000c0829b81000644813e0802795031f8880ac04c98000800847299000280802a0808735001d44804c085b06f00006c811a08004a300aaa0802601cacc002406513400760220e00006082991700027c807408086390001ac84aa08c2d5b00006880841faef000540aaba8001eb48ecc002208003a13310c8803e080201d000e9c81120800469023c88809e04d78c003a0801723009858802a095b95f000024801208000a7211ce0803c3ab5880008248c08008805752801462254fc01de28674000200802d65037780804627c39c002a3295e0002a61a93400120800c6d024df8803e08004b118c01c8046045c6000449364280084083b73d0002b081360632ac0132080970d000b40803c080fa97004b78803e57d18c0094,
  0x203dc0002a0803a1502ebb48060080118100489c80e02a070c00280804d050090b48030085338d00003c8026080026b08003d1019f71001608002c502ad8c80720803f790006608030080007f08000e504da01000c0803c65002c5880180202f8000c8b09200012116f7c00502787940042080014b0869c88300332b4803040f9c3000a828830000507401a00012080358d00dffc80b401eb54000c0bed97100000480100a83aa100000c807808008bf004eb4800c08029d70025448086080221b0352e8807e9b970400960245e0007008039cd019980800202ef64000a08007d34097b880cc0292b000920fa0c403b2ad3568000e1a312c00582f0ed4000607b33000c00800a6f0a0410800c3b2e180048080139d0023b88012080e6d5006c6c80aaa9115000a056e2900264081dc0b00013880a40802359016b80801608019790010a480264fe8c8000c,
  0x800d6903ee0c80040816a95000edc8002d9d2d00016080090507fa0480067f213800c0080005302a73884c21a00ac032404cd6400060801c1311c820802c08000f1015038804809cdc6500000880941a613000262aa24c00580802d1d002a84800201a9f0004e08002f96b3b6c807808174230024dc800c3bc28400660800199080021d0373610048051430001808004e1008420808e08002d700bbbc8018080137b0c063c8006080004faa818880263ea4e4004866e9140012080023900f96880900a749db00000880780804a1d002398808a08009a9002d1480720d204000780805e8b008ef0805a09c4c4005e0800089080047f05aba100ea092668b00000c803008001b7065ff482840807a2d015344837e5bf14800fc050410003647eda4000408000e56ca5548024080253d007d7c8006792f48001e203604007a08eea9f0000388030080012501ce5880ca08007cf002ebc804e080071301fd8880b4,
  0x7901c80018125308002408050a100b0c080100801e01000de080aa372584000a074ef8003c08004252049c080ec094bd8f00002880a8082342b000178800c3b678000dc599c28001403dea000181067f0001e0802f81070ad4807e749bb800640800665079b3080180819c9300024080780800e2f01edb0801a080260b019c1c803a09b658004a0c12a4005808018850459fc81086419f4000803b37407b0080010d0758b4811a6dab7000160973d4001208000ad0157e080507890400006139a9c003408088f300030c800208046d30005088084080059f060640802808052bb00e4f080429488c40012083d57f0002e8801e080187700480c80180c2bbc00260a613000f422948800141e0380006a0801da500ca44800e080406d0003b0800a080076d00f9b4801a343438001c080170f282810801e080654d00a314803c05967c00b0,
  0x80402b004d1080567c7674004662d3a80030086c2270001388032100006503a054801e08a161b000038817a67cb040004080682d008184800e12628000220ed96c0042095087b00001880360801db700630c805c032edc00cc0800b3f0022dc805a247dc8004c08007090f39908078cbb5c001b21cde1c057a080fdc9000348801e5015f40008080442900449c80240874b8700013c802208e6e09000030804a1fa23c013608663ef0001b0803208119e700417480065bb0e0000c2012c800460807703008b7480260f8150002e080e2ab00231c80620842edb000070801208281ab000c1c80220804043005178800e02b2d40010080016f0547ec80060800e1d00cc6080620a25240016080353b0843f0811a08423190002f4802606487000e81feae002e208000b311a15c831e7b48600006049c5c0050031bac005e080833f00040880f608fd1f3000024804a,
  0x8002f90c5f94803064596c00562f3f20000a087228300002480141e5f54003c1b230c000a03eb380008080569b0002c880104bf9a8002a0ae63c000e19d6180010080f3af0003488014080008b046cd0804608022db0014dc8032421a8002f204ebdc033c0801933000ad4837808005cf2365a48044a0744c0036076940001c021e58006e03b4d4005809468c001408057e502ba4480c010ed3400120800ae7ac90f0801608116c30006cc804e0858cab000048800c1a31f000300800f4d366210802c03c998000c0838a910002008028565fb0003c1e964800080801bd70015c8804808015050b47b8805a0800b110bb90c803008ace530000348060080006d080010d0770cd044e080b791006e288018080013d00d7b8809e08fa3ab00004c81180800287080040700b4e5010a08025e1006218800a0800e5900d26c80980a8214000a080002b274b60809008001f36636008018,
  0x8005fb010b6483520803b03035fa080aa080229f0034c481fc080099b007e24802a050f4000f608009ad1e16bc800262bc30002e083a08b00027c802494c9bc002c0800d798183e4805e08ba00d0000188008087a26d0000288034080610f020be0801a0207dc00540803e2f00254c80280800b3f0334448008080f72d0001048036027aa8004e3e9cb4000608002a56be6f08064150828000623b8fc009e080398b00124080165ed4840122080028702b9108184080d97900019881140803085055020801a08088030052ac806a0800cb504837880480816c8b001668801408074e10040a08012080087106f0048012aedc48001608005d100290480b408000c1086ed4801e080078d028668808a0800071080028702afcd002a080bfe10001e085a20baf94007e1bbfe00010104880001808018d10047d08014080203304a1b8801e080320900077c800c08001a54f57048016080928d0004f88030080095501e7f880a47d0c00006a,
  0x801ecb00dd70802c19b538001c080004f08000610e4c01001808077e100651080300f42f0006c2b7898002c08bcba50000408028080078b040710800801ca60002e080055734916480181767fc00a20290d000066d0e0c001e080217306f1f88014046be0000a09b58c00800806179013fac802e08e7fa1000030808608002ef015dac800a0815e45000270801e080247f00a13480480806b23002f9480965a54d8040401aab00144080430f000e78817a08363250006a4803a0802a0102f2e080141b12e8002808008f900c168805c126f100046080961f00030c80269e5858005a05bc1c00ae094d4800280800115054af8803208063b3000e0c80769ef0e8006c0801d7d0244b0802a0ba75c008c08000c701471c80160838f6f0001f8801e0800eb1003684801e080cfef000180807e2f346c02d6026b680008080202d0cd558802a0800be100ecfc805a080160f001c40801e,
  0x80374f012308811e081399f0014f4807a03ab88000c08000610800617025b81001c5fc5f8004808002d700f228803008079f70115f880260856bf900005c800404ab7400082a65d400340800a6f00870c814a19300800d809e68cf000018804208001670105e480140e634400545adb04012408004a900eb148018080010d08003470282fd006e0e456000300802e190afac0802a0805ebb00a01c802404063c0034c267b4036e573320005a032294005416d6bc001c089726d00009c801213cc98002a0800e6b0082a4805c080334101d9ec805413e07400180800a9f31f35480060800cbb00bac880900851c8008a080013d05413c802807d94c000c0808fd50012b4801e21dda0002057c760002e086d5530000b4820608355df000088826e046e9c051e08031730046a08046080008318d7c4806801aa9400108b851c000e080177b03de58803609b3740046,
  0x800251007dd08024080279b0075a880260800d1f0014a4807c08016b5075354808a17d9f000f008000e9d559d0800e080006b0570148006080022301b4b8804e242fec003602e6c0001e080249b02575c80460810e77003dc8806e6b1cd4003c07f804004c0892b7300006c85ea1d3ba800060804faf0054dc8004084726f00009c803e080e68100015880720df9340046080e2cd000eb880980800ad905b5b880d00800b3f03a488803805465800129dc0f4007087d10400384e389c001e0800061080018d037899000a02d654000e0860fc5000088809408a62a3000090802a0ad40c001e08006c5004020800608398e30006cc800c08002f508003d7014785000c082eccd00078c801408001bb010334809a081cbc50001388054080b8f70022e08062080019100aba48036da7d9001a4080594d0003f8807c0835adf000270801a08024f7000fa480d0929fac0138084bc7d0001d4846a37d8e800720802a130055348036,
  0x8026c303571480340342e4000807484c001e0806a370163008004080092f093a688030080023319783880aa0801e2b00190c802a08017bf0b78f08136080110500a7c48044080259f00c3ac802e2f5f200002061ef4000a083e2b7000168800808011832f56d8808808020290030a8802408002a16d5ba082a60e00dc02ae0801421092f788012103d0c005a0800959080d2080121e7fe4016c0810d9300041480b0080276b00132480ae0801777000d28804008016af2a6d9880a42db7e0001003210000060e43fc00240800cb30717b4808401c404002608004b103e69880129d445c003406c2dc00366b2aa001be0800b3f0083a4805a5569f0050208019b100b13c806c080114701bef4800e08257090008a8805e08002ef068cdc800c080006d0a599c801813d75400e60842ba100023880d0080295d0005e88074085a391000220805a080fb17000b84802e080058f0471f080d20802683020dfc801e,
  0x7098f400461594c80242268ba4009c080051702564c804c05558404a4080a603001ca480ba0807163000a08822a7a194c000c080592100154c803c080072700980c80360800c250025d8801808468b3000448802a080310300050c802e080008b177168802a080570500303c801e08007e1002658800c465f6000a4080207d007ee88010080180718c618809e49256c000c080d1ff0017bc8010080657100111c80a401b26c00d20440c8004e08155890000bc80760800503032550806808002771eda0080100800061083d6080266871040046190188000c0803701000690802008017e11ed450804803e3e000120864a4008e06eee000b408028d50012a881021c2a7400080939fe70000148072083c1c1000080815c179038057a70af4c016e08003a1016c388012938934000e08118b5000538800c1469e00090088372b0000808034080015d01330880260bbda1b000004800c,
  0x10e3200168028550020a105a9c001c0802e7902e374800e1f06b8007e04fb140028080010702b3a4807888e03c009608013370025808014ba6d28002208516dd000354801e08005f30d0fc880300802f410112988078081bfa9000918802a0800a6100485480600830dc30000b48036080457d02926880125cd57c0012080004734404080500800b65039da0801c2da908000c6054f0004401c978002e0800329005364804a080038b00d948813c1601a002c6100002b1a1b24803a080103d468f6080120801b5900dc8c809e083dbdd000580811e080095f0048b482100424a400e408000bf0b124c814a4e0f48001e08001190227f480443cc8440022081056b0009c08002116a4c00c656ebd0000a08002d7014f4c8032091c4800120db31c00700803bc3000444803808011c5001c1c805a24349000220fcfcc0002373df8001808001151d0ae88042,
  0x100013d23b1408024080ba61003138812201e44c0228073274020a081a10700025081aa17f4bc001c0800f310ddb8c80240801505018e1c80081872c400ac06051c007e08357df00016880c208044db008f44806c0800b2301648c802e07b120006620153400540d6e5400da086fac300003881680800eb70036c88064088dc55000060802442dbd800360801e4d018d1481a0191bdc016808012b50f2da480160627f0000c02c5c801680800655003cd88236030134003608082f1000e30800a01fd1c003c57cc240026080156713f0d88046080a27d0022ec805a09cc480018080001f89aa988014083084d000400804008005fb04a280800c0804b3b0018d880320bd68c005a08009ef0124d080286afe000012080f99d00078c809c08027b300261c806c0803d1b00045c8008080243d090a24800408127a30001148026082061d000298815a08000a70d8a4482722b76b000d8,
  0x8448f100009c80020801669000a10807208ae487000094800a349db8001e080096b686cac8020057cc4005202770800b008008f50176a881bc14b000018c08116450043788016080b98d00021c801814748c00ae08af90000e0c329c004e081165f0007a880480804b0b041d588066080a691008ac4810008004e1002db480201a902c003a08005d50733988048156e5800500800095199a68804c1eb2e0000604dab4003039e3ac006208001bb00ac3080f00d511004da0800cb34fb77c80463dd730003c3ca36800b6080905300106480240800c5b008084805401f1fc004608000f108001b7033991008a0801a6b00a1dc801208000c708002950299290044082fda30005b080220800119027b0480440985eaf00001480be0805273022e4880440d8ee00118089e8d300003080ea04ca4c00ba0982f80024565f20001e08008bf6877bc800e0834f9f0004a8805a08244250003f4806a,
  0x6fae74004ebae4100030052cf0002a08001d300e72c80160803c4f037d1080240803a15001038800208001df3b3b3480041f725c001a08034f100507880120bb14af000004807e0801c270024e8804c142ad00012080260b00068480180d1e44006e080616f001e40804c02db58003c08f2d8300003080680997509000020802e080007f263b14805008008ad001abc804808108c7000a64800a0800089080015b142bc10080da03c005a6080035f642d24800a080022311f5e0800e0210dc006608003b30dff4880d0081b2d50001f8811c08006f73d1320807002934000062839bc018008002bd008874803810f16c003a08007e106741080142033a8004008053ff001668808c13eb90003a08039cd000a1480120805c4d00235880867479f4003a08000ad08003050dc48900183702d8006008003cb067f98801408005ad0044208108069f700094640818013408046030184c082509468600096,
  0x80356f001210800a08046b1021bf480060800137080016f01923100080643a000164b3ffc0032080c839000f50803406b92800d40858a0900004080280803463001470802c0800da300203880040747900074107b1800a00800f6b012978800c3f0cf00014b0c7c80018080043f0ebe28800601e8fc001699d14002be08010b10145d4859408080f500024c825e08062ff01d520801e0800e710f3c0c800608106bd000318801a08017bf23783c809a08010c10041d080263b6464000a084d5190003308002807eb400220805ba3022de880020801bc50b69cc800c084b02b0001248030080332f000f8c804e08000ad0174b080060801345049064807cd9f5fc001439705400280800cb30d4cac802c14e0cc008208018d703c4c88128080307900095880102279e801f408c075d00004081b424e5c80036d56ffc005a08003c70c80e88222080018d01190483140800cf1053ef480220351a8006e,
  0x80194510cac880ae086cb03000034804ecfa1c00036080cbb90019248024080074f01507c80d021c06c001e11fbb00048080007f08000e31c3fe100186cef1000a8080227f008be0804e080028303e544802a0894c51000090800696135c00421a24a00026074584000c091edf500001c801e080002f908c0080e20804679016e54801808000c506978c800e08078770004d0809c08009ef003ab88018080022300dbe8808e072204004a08012b5076df8803a0803037000864823c0801f01000ae485c4080003b080009d08cbcd001c0838de90000848018352b8400260825c390001908004080085d089bc8801430b980001008001b1036f60800c486c480048cb96b800e69bdfec0028019fd400180853e25000054801e084a6a7000090802408032d1000b888080080016701df988016082ca6d00066c80080747a4004258f67800ae080058f02479486be080141b123e7080680300800082020c6400b6,
  0x15875802be080074b1ab15c80e808262390002c480a808002231c26cc8032142c88000c0802b6d007de080340ddda800500800185080082700cb19005e1705a4001a081f069000158802803c91800180803455001b18800208097a5001cfc807c53d2c4000e08560e9000130803c08458ff00006880400803119012918805c0daaa000a00b52600032082a84062a080017f0fd4c88058082b97f000078804e0800a6f37d1e480020800b1523ceb8808e08012310a9f8c8044080166f00e1dc800a080109100b5e0808009abe0000c27bf780016024564002408137d500156c807808006852957dc8066080512502e33880080801d71076c188022080274d02e26c801208045490113a0816a08a6ead00007c801208003e5bcab388004080b9a7007e6080120834e4900015c80120806c83000348802a737874007a020fb0001c080000b304158801207982400a4974cec006a080c0d3000168819e0800ab501d8148572,
  0x80f8ef0008748268087923b00011481460fd588006a06af2c002c86e6f40028080029301635c804a4cd1f80034051360001e08256c10003fc80c21acce0016c10001b7018138810e08001671c66d4819227076800de0836f550002dc8012080002b777108804808004091ff728801a10000d3070624802476e874004e25c3c0001cb8d3280002081edeb000124807e3c4fa8007808003130800463007659000ac9a50c04701c02ec00120800f7f008000804608001b708001cf00849d0024080083f00f054804a993ed8007e2f4d04002a026e58004808001610e1f98801c080004f196680802601d414000c1f1d14003c080020914b5f4805e0800ddb027f1880e605eb0400cc0803d0d0114ec81d8771d5c000c08041f90046ec80a20ba76800723dc554000c080060d00dfd4802a0800551022098803c0800fe9196a7080440805a11025cd8800a0816bb900099c818e,
  0x87796900002480860800c31018f2080161310dc00f0080321d003354804e0892ce70000188042082e9430001d48006057828002c162130002e1d6ab4005ca74104002e080003d1e38a0802408000b507e0d8804adc3274026408004631a2c3c8294080035b1b3ab481445a787c00460809467007380802c69f9c80052080621d0032dc801e08000a703946880b4080008b080015d0596a1006204e7840336259db000040800779026ad8802608015c1000f4c800a9576d8000c026490000e14da04000a08066b9011100800c08007374a4b88800c0809fc1000b1080246348a8001a7b2894002e080016f04b9d88012080472300213c8018100003d14c7b4803c6dd04c003c15aa4c00600801e2b0017c4802c12107c000a0800277015d08807e039b7c00067e1c800042081f4bd0015cc803c08075d90170ac802a080139f0bd7b0806c08013691037b880ae0237840044,
  0x800061080006d037159000e28853c000603f140001c0f64f800300804bf7039be88008080059faa5ee880780801a050016888090986888000a080127110fca48146080800f00038881860800655023b348060061bbc02b89553e401f2080dd17000ef8800a58e90c0018083aea90004a4801e6ba588002003af28000a0801b47014d24801e01c42800120800dd5001b84800608000df080029505866901b8699c0801260c775c008808029d700081c80020800481007b9880220c70d4001a08059e301edc0801608014333572ac80bc2415bc009a081eb80042031efc003605e1b80116aa26c4016808018c700268c83540800c5f00c074802208024b5001fb080480824e51000f00802008007130a5f40808a0801c19028d8480b808c0dcf000024802c2bcf54004608011a70134b88036080025f024dbc802a036e2800543dcad0001a0800a990028948022080205100bf588006,
  0x233a8004672e544004a08003f50159b8802e0801093003924800608000435976c080500800823001ca080a62e05cc0018080991f0009b480ae0757c800060806341000264801e080753b000600803096f12000de76626c000e0a475b30000088022062154000c08236710008dc807e04ffb000b40406c800140827b03000320823a21738400302d44cc00e8080006104f77c80bc080102105bc9c811e080184300508880120800347026e148012080b1dd0030c0802a08000f1238c44801a8e6df800844212b0000a0800653223b848008085eeb5000134811a68198800de90f46c040c0805b250019448042080003d080010d09480100a883e3b000380818c00022b16bac000848b8040016080480700c840800614250c007808019b1014784814c08013d500eccc8138080055700b00c806c080008b07a314818a9d86f000360800e6b005844800e080968f002db88070,
  0x8033a30056208088037f5000980801b370035e0801e080018520837c801c01e21c0008091d4a900001c800602bdb0009601e8e4001c080097700261c80320aea58012c181b70000c08003cb207a78801c0800097080022305f521001e025014002a064590004a07bb8c00de08066950026c08732090c4c01380718fc003a08107db0004c8801e081889f0001148006019fb0002408056e7001bd880143cf7c0001e3f31fc005808cf4c006e0800af10fe07880280811d35000dc8800cb8dc70009239adb4002802b1c4002a0ed1f80008042ba800180254d80058126bb8003c449be0003c12790800140ae140003a26b524000cbc327400ba04dc40003e24ef14000a08020b102517080a823d960001e5cce2c0018093a2c001a0801e01001e40802e080fd2b000c54800e,
  0x8017d51aa06080c6da90dc003c092ebc001e08049e50058e0807a0802afb047834807208008bd001c1880840800d3f094fc0806c3348280046184134000c8260a4000208085630040408078083de7f00007080306c4fd0001c0d5b280092092b0b9000034804e769b8800600805e9f0021688034080220300069080f808aa66f000020804001aee000ce10420c06be0802c2f00dc9880080800cf700d8e8802808049030031c8800208559ff00004c8012088085700004080526d3a7c002c0800a7f035a048064080090756f40c801e0802eb7003e40802a47e1f4003e223c900010080008b01959080362869ec0008080a62500017c805202c6700008b98a2000d6080077300fa4480ec085deb300008c80900801b55055094802217926800d20801b4100a7c48492080047f0069308228083d3e50001e08026021704002a106a80001608017411d769c8030080109d01cf5c804a,
  0x8011fb00553c822e3bb6e800600802197001a4880a8b6628800280d99c8001e080814300ea54805a080eb07005ce8800802d3e8008e08088fd00270c80380b671c001068625c0054047dcc002408025070d42a480784c1b2c007e080151101d010808a085959f00009c802a080363b005e38801208004cf01623c80420800dcd03ff00800804dab0006a081c83700158480240801fe7026db48074082bfd500062c805e0bc5b000360803d3301d91c81dc14a59c0112080aa6b0001c8820025ea1800300b5a98000c080150b003070803470f42800307bfd68001401ec8000160800fad003f24801e081bf73000918805c08033cb0010a0800a080229d01fb0c800802c57c001004b804000e25ab0000dc04e288004296f1bc0014080008903c56c801024aa3401be080a993003700818a080060d00435c845e03c77000dc08003b308006cd004789000c,
  0x526268022c08006fb0d7550808a0801d890daea482fa0811baf00070880020801cf3002ffc803c0800755007ba480060b90c000ea057c3400940800527152994808a080080f553050802a0851e1700021c8026080004f08000e904de7100180956600030080480000c01aac8004208097d90083e480900801acf07ef34803a969e700012085f0990001bc80140e9ef4002e043518001a21884c0070086c01d0000fc801408016391163bc802e691cb0001408000c5020d9881383f04a8000c171e6002c20800b1b032cf480a20807d4d00610883740803b71006530804cb14c980080629db8001e0801a2d03232c801008013df2d462c806e08084af000b2080420802d49000adc8040080021d03794480680f766c0016081cd23001860802008008290aafe080c608007e1007bd480b83831fc00720802987008f40802a080007102565c80120c0768003808001d300a0b880240800d8b031e70801e,
  0x3d18e80028074f88006008182890001f8806c02a0c0002445796800140800985102010801008058df0292b0800839c8e0006608d154001006edfc00aa0801b730064a0800408004fd8d478880c60800af12e4214806c08000e308000f10113dd028808089ff00204c859a08049b500495080d8028980002a1313ac003e0802c7701e8908012080249b00ae748030091784500003480180806ccb0165f48016dc33b00042080047f03cf3c80360b0460000608001250137f4802c088362f00002c80780800427003b8c802814127c001e04f800004a1d884400100800a75003d44801e0823da10003f0803803b560001830335000ae06b914000c08010c9043814800c1b665c0048080ad5f00086c8012080048b37a83080780800ceb0286c0802a08047bf0056ec804e265f1000520816ed70002048026080052752c960801c08003c70244c8801e0807bf101514481b008019ed00525c80f2,
  0x824a3d000a68804a080194900d67c811a080230b010f60806a022614026a0804b43000318800e0800a8102f55480064c5110000a332bbc00140801567003e84807e0840897000058808a03092c01840800427255b34806e0982600078024b3000762e4c640048066a44011c080029301860481cc0800f7f0019a48078ba3294004a0801afb005f60805208005511ac55c80440255ac004003f684001402935c0046080003b06c600805c029f78007208011a704a7148066286dd803dc08000e903042080b04f4a80009402c298003c4f4e20002a08006857b34a481b80f53a4007216d1080042082c5a5000524802e0f8778002ac4b2ac001e0800e21145248802018d6b8003a08080d7005874809c1c78a4001a117c58001c13ad9000300811e3d001590800c04c5780020080b567002d38800408001750663308104,
  0x54e500166084a4ad00003c80e40f46d40488080163300450480047503cc00060800443006378801e06948c000e0803161000f80801e0800223057004803a08050a10069f080324a9a5c00ae0802eb10054d0802e08032d100056480540d3bfc00cc08047e100039c8072024510018c8ea028003e080028ddae01c801e2ecac000a00eda800078080003d3f3090803c3bfda8002c0800fd1001640803007bd600010169440002c080df37000cc880b209c324022a43df300030194ed0000608001c10579c480522972a00048057ab000f0206f10006e0802be700284c80600398ec024a080177709f7808176a6916c0084228224005408676e1000164800a0802983000570806208039dd0004348244081048900161480d808023c900096c80200ce57c014408111eb004e148028080a7b10043ec803c223a04009c249bf40012,
  0x2000007d2f4a48014080363504578480941558ec000e566f38001e080325d003244801808361b50006ec80040894775000084810e09b0880012081cc3300012c800208007c31c8700803007c060002a0802527084efc8088080119b00ef3480420fce880026080059500641c822630cba000321b178401f00802a65008484848e08001d30fb740800a0800d2b050de4807e3c31b000021b0dfc006403132c001208010fd0e6dc08026280fc4000c080123100332c800408004cf26e7048012260af000420a59f7900000c802001de3400127a0ae8003c08001376bde908010080088300e6708042080432701aacc80900800d85005124814608003370089808076063edc002a9720c0002a1a5434000603d7a000e0080e95f000b20801c9cff180014581ec0001c69898800aa0c3ebb9000004802403d8a400d00800581002ebc808002f24c00de,
  0x80253d003a0482e8080118330ddd4847a072fb8000a08181b100134480360806a75000558803208017f50043848018080165523488480f0064c24001c0800101020904801208006cd007c988090080c5fb0009488002081490f0001b4801c103a9400080802027048b84801c08001df08005d100e1550068082e8c1000194805207941000425d63e400a8080251301095c804a05bfe8003408002e71866008018080c979006e70803c10000bf1ee95880360800e090036548032080619d026df8801e020bcc000c0805107009314804001bfcc00660236b80018286bd8000611c844000c67cb6c00500c4114004208042d302acd0800a92b68c000680d7b000244260a8002c08003c7a5daf08004086d780048080bd17000168801808e6e7b000018804208024d70e327480d20b16c0053008da82100002080dcb87c8801880201e800b40b059000f478f3a80012,
  0x65904001a080015d077948801608001cf609cb48044026c1401a211c7c0000e0800175369fec800a084c6f90000308020080332502f9b080303495500034297e28004e052dac001e85f7d001ce960c540090025944002c080085f00ba64800a080007108eb1880800802627011738808a0b7f64019c08007e102cb14832a0800ce3164bf8822877e4e8005632e91c000408000ef00ec4c80560e213800540357b000480802a1d002f00800416a928000208002ab080052900e115003c58be8400120547480006080035b015ca4803a0a2b58003808081bb013898803c080029554caf0805a03595400880d64c4001a08b3e99000028801eaee9bc003c0800b150018c4801623c1d8001e0804a0f01b20480260800b6f00d930809608008291ce6d4815c08250810005d4806603aca0001e1183ac001601bc180012080019908001f7033fcd002c,
  0xf219c008c081d00f00137c802a08043690017988070d2e6e80014080003b078c20806a09c87c0032545078002408082c7006560800a0801c9900165c80600801837001be48096027f600012080236b02061c8054201204001e080015b032778801a0906db100001c80842bdaf40096080003d5e321080520ca05c001e080222501e390800c08005fb0773b880387d6d380090080098f12c278809c08030cb036dd0800a080046937b66c80020379e80052183c3c006e03ff88000603f3a400be080006b080029320fdf100540a4ec80054028b0000c208cef5100005c808a4d4ec80594080010f018dc0801e09a0dc00f64133d8004202abfc00040803ee702bc5c80320869cf1000038801c149af00006077cdc00ba0802be7050bb08018109d40007801afd0001a357fac003a029f580084083e4dd0004208042154cbc0018,
  0x800071053d0c80f08afb040056080044f167c18802a03e4c400600800167080070900f765000a0800c1130ad70804808000bf080020b18d081000e080cd8100481480c608068d1012a78803c08013bb049120802a1aabd403de080c2530026b080ba7087e400460808d4100177080e60803ea1001b448082080539900ac808026323bdc00044b19a4008a5960280012973e9c00983505ac00d029271c00fc0802f8300a5b4800c08c0c95000024812808001150873c48138019d0c010cc6789c00f60800dab0035d0807e080013d262d34800e0696c800581494a8006e08000bf08000c10247dd0060257504002e086f0a700009080d807242000120800089080009501a45501a008006f7093ac480180801a690009ac8138437ca4005a0892ff30000288066080b1f100023c80ca0800e75124308805608012532c2aa480043eab4c0450086343f000144804808100b70015cc800c15ea0c00203b12ec007c,
  0x80023304f4c080ea3fbef400b8080033b186fcc836816e8ec0004058b0c0090080003d08cdcc80060925c8027e0808be100022c801605a09000363167f4002c1b5014001c0807489001734806e8489d800e44bcf5000060b6af4004c080015d07704c81f80800eb106108c8044068e6c0048338a7c003a080052708463080620800aa9008c3c803008009fd004ec48004256ecc00125cea4000180818f250000908026045c34006a0c95700110c609d000e815c30001c4080813b000d18822c08000d30ae060813e01cddc002a03b3d0002008001370dfe70802a08064390041e480cc083d1400060827f250007488024080085900acd08082080378d0006548320696004005e0800acf002f10807253754c001a0802a6b00d3a880460800449003e64800802e73c00161a8ef0000e080078d823f3c8034028b540054,
  0x80001f113eec8012085ce000860bf7ba7000004802a08118db0002c080600800527032000804e094f0400b42fde5c04240813aed0002dc80141700bc007e0809c2f00a85081e63aa0fc00a8be7f24005e0646c8002a20370c006c08004c154e7cc800808131950003d480ae08013d50011e0806a0801d690acc7480020806943000278802808010c9003a6880c07b37c8006c3691e0002a0801ec5015ef4809e08040df02bc3080300802d6100fd70806408018490531d880c60adb44057c2528c401aa08012470049508174047ce8005a9d61c4000208361310003d0801608018d905136c80ae0b869800020802225130e5c805405c21c00121d3ab80066080163d00277c8018081e27d0007348016080c0f10002d0800e03452c0036080017f00a6d8802a0805dd7000424808a08048cd0007008034080017b1082b880140800e35110f30804008071830008d0804e6401dc01ca,
  0x800bf50076048150080003b04a9d4820a0805e2b009518810c080ac4f0052808018080015b08001eb0e48110072080179b1d136c801a4763d800640805afb000630829c096f38010208073e7002954816837abcc00460989b8002608025bd10804480160800043054f60803c0800199024a68801202cf940018164b7400842ffdcc00505ad864001004185c0036080006108005cf0527a1009e22159400165d73f800300802683003108806e0803e770014e481de08002b304fb0081680802069051f90803008000d3b1b0d0807a03d48c00ac0800acf002c34800208007275bef80806c08012bf000e0880480801f97000a1880421411e4001c0857c40020b8f5ec00b20800dc73e329880ba093b7d300000c807e02140803ea080b07d0045cc801a0876ced0000408022080da7b001bcc805013ab6c001e04f760000a0bae7c0012036588009008015f7001f08803807c2b8000a,
  0x80f37700026480722b4a780042080011908002f5015fb500500802029054c148022080017500d47080020807d77001b1480ae0800abd0ce8d08132ba1f3402d0081499900050c81d2080a55b000168800c95d390004208bcd4000e08042230021b080580800013080001d18a74100624f8ebc0106080006116afd0802a082e62d00024c8080080015100b0cc821c05f7940016065d18004e08010910b4a8c80027ad0b80058080152b020148808406ab60003e0894b530000f4803a01ee70005603829c0004080136d0167948062080283d01bb9880760e1d14011a0804c07008c288440d062c800040aac70002a089c04900008480aa220108002e02bd7c006c023e5c000e0be558000c08001c1061840801e0ec59c006c080020903fadc806a7ce1c8003c06bca0003608002a502e7c4800608017e1003558801e08144e9000264800ecba970000c33fb980096,
  0x3cd8c0000e082bfd30000c48022130320000c0ee9c8000ed3bcf400d2c12ef8005a3a675c00cc0800a390062ec822208163f90006e8800a08003730237fc826408021b30238d4801e080c3ef0009608014080305b02712880b404dd5000040800449006e8880060800fa30017ac80a8080281b0025a480ec0800829022d1480ae485758011205100c00c81fea34019208000e3178960805808000f102f01080fc60b8f8002608bffad00005c81140800e3b00f1dc8114080114500a43c80b40813f25000de48126080d891002b88808210001852b91c4803608149b7001f98803c0bd300000c134da800420802b3f0a530c801e0801105001158801e0810dc5001644800cb0397c00660803ea1001e4880ce03ed8c005e056490021808006a104a38081260800d030a3ec481180217ec004408003fd6422fc804c0800b150075b4806e1a1de80022075da4001208014450162608012,
  0x88992f00010880360816efd00009c800608009890e87d0801801caa0002a220c8c001a01ad3800180805815010648803601b604013c36cb7c020402ebe4003084b22c01921d85a8008a080143309380481d602e348009c080030508003d700c5c102b808000b306e0508004080008b08000a706de1900562b357c001c02877c002a08460510004b080080800c25006100804c0805deb0006d880261e99f4001c09c39c002a0800971011bb080301c0110004eb5a094001469fbb40036080033b008e0080a80a3bb000589b580002c00afb80000a0800685029a3c85d2b79688001008027ef025c68802aa26a5c001808008dd003f9c8006080179f00aa28800808000a3203ff880d8080092f4895d88028080154126f11880560816811000ba480161457700012094fd400189b4e7c0014080ddab00011c80ba08000c507814080120804d8d003364802e,
  0x800083022ecc801a130dd8002e0804193001e6c80a808004450162cc8012080249b000708805c05d0d000060801229001e5c800607e008006a631b54002a09615000080803367001ea0806c717358001608005a7bc0ebc800c26f06400264e8108001e0e22ac005408003b90051ec80120806aa3000590801e06c01400600f47bc009c03583400420d3a68000c08009e30035608792039bfc00906f3af4000a0e8c0800620805e490015bc801c0819e8b00038480e6085dcf7000140805202756400086d4c3c0094133614001a0801675006470801c080008302c118801e73f494000c01af1c0018083ff530002dc80180813a8f000144800c0802d1f0100448030af128c004e0800b230582f08030080468b028b3080065930ac0086084d2a3000088807c0806e7b000240801408075b9005408802a02f9b4000a0803bff05de708054,
  0x13669c0400080052f04584c80600800641046b0c800608b47000780bb080000209687400160517b000541236d8014c08b4869000050802a0f1c9c0094080014b72d65c800204019000100801a050b27d080180809cf100a2c08002086a51900002c80181b64b400223f11880062093e21500001480fa08065e301e690819898f6a0000208012970f3124802a080b0530043b88016080555b003d5c803c081ad3b00009c80ae0ef958023008346802fe08c51eb00006c8026080085f0041e0804e1bee3c00820800fd91a8ec080660825921000174801e0803095002b0880c80801945009f68802e029d0c003803baf4005408001750396a4802e082dcef0000d8800e0802b4b0016048016081755d0002d080029db5ec002a080041b57dc18801c0800059099900805008047c3003ce08102080006d042554807c080013d127e84859a082674f00039082b20800977001cbc80069dc140008a,
  0x801b6501aeec802a08163610002888060c4d448001208001fd028614804208003350800443008e5100a404b598000608051d3009f04802e0800f07001c2080200714e0001213dfe400a00833e71000474802001a444001c080f5b70015cc80540806b9f003dd48026082301b0003508010080098f002af0800208047fb00625c804003095400121d5f680024080050b2b1d0080f209dc29f00001484800800edb018f7c841a080d03300054880601357a8001e08383f500004c8034080139d0026ac800e0b4f3800121b7f84005208300e5000060803041cdc0001e08030790020ac802408008bf0042e480508a57040010d5c774001e164640000e0804bdf001fe480160817825000348800cbcf760003008033f102a30080800254000034065298002c048c40001c080119b0361688006080029500867c803208ae98009a29dfcc003847bfc40096d17f2803c6,
  0x8017bf023bb88142080832900345c806208003132b11a0803004b7000004080004f031968801e10f164002077b5ec005408140590021448090080103d0022fc802e08010b109e47880483991f8003c0800241080036d00b6d1001808006fd02b320801203d1ac005c10603c000408001cf080024b00ef9500180b2f8c0002080e2fd000278805e605c7c0084080010701a784805412444c01042ad1ec0058d81764024226002001480800581080059f002eb10164080aa5d000238801e08000ef07d8f4806a074b08001204592401a602f55801566fefcc006608132f70002508042080008b080010103c2450040081dc410000cc8026b18fc0001666564c001e08355150007688008ba34a800461d406c00080f134c003a0804adb016c08800e0800449021b6c80340802c0f01266c815092c214019e020b68026c08f3000010082179d0014a0800208006df009ba48028,
  0x8001f704dea4805c080044f0044ec803008001f3080051100768500520801a6b126870805c81ac780030080867d00c80880a80800a93001dd880a0024e280018080099b15b9e8803c08000b30166e080080807e2f0014b0800a730ca4002001f90c00180809ef50005d4806608001eb0346c080720802d3b00259c848c080031318f08c83248518c400a00a1544000c08008718b3a6480d80800061bc9f1c807830528c00320801bd701e82080181014700004080191b0251288002054344001c0821fb300009c804a13ff78000608435d30000bc802a6c41480048080010d0143688016080199900dbe4802408002a1008fac8066081fbaf0009188008080017b06af188040080020b8604a88036119994003c08023b1002ba4809c0812e0b000a74801e03a3800042154bcc000c081f6930005f48138081a8a500054c80320800e75006e30800408002230bf6b8804808037f70413e8805c2a70400552080040700d41480ba,
  0x234cc0032cb2d500016084c42100024c803808017b305003c805e0808699001e18804208019b1000f3c80200800ed50011848016080023b96c3d880620800fb50b439480c42b10dc00060800287008a3080420800e8701d7cc80140803659017174803c0882c25000064809a0b0da80054080275f00cff083ce5c40ac017a2b67e0017a080348b04a39c800408002ab16563c8012080010d0c0a8080080812a4f000430806a080909500171c80b00809373000c94800a089a60100007880a8080051700db1880241311f0000e08081430004cc80100803437000e948050d67aac007e080071f003e0880a2081f9b10001848034094d2ef0000248038080bf5d00044c8118067b9c008a2cca78000611accc02a610260004b67ed584000608053db0005888012192384001a0819cb10018508040080038f05b11080082013e0005418ccc800180802c410386988024080187110bc80805a08020c5000b748010,
  0x8148480054075900004a086e4a900003480109c43740054080012539087c80aa1d917000340800f954f0c38800e9edc7c001808ecdc00a608015cd0c6db0805408001eb0572b88008080f0d30002a8819c08005db003ea084084415d00324090198000c08004a9221cd0802c6eb0d800300a3eb8001e0822f5d0000ac801c08001b7080035b008dcd003e02cd880076088f2c00360802f7d074a30807207cb6c001a08f7961000058800a25f19400140803e87019c2480220800abd002898803e021b74008214bab80020082274b000448810c08003fb004380801208029c30be6ec800203225801200ae728006008003710aca3887920809a550087d480460804d0f008748801e09f116700000c806c08003cb00d6ec8012829b300014037828004c0ea1b0002401fe78001201df64002008000a70af21c801e080101f03b99880700af5d8005a,
  0x138954005c137efc004c66126c0072025158005a12d6a400084b8a3400765a3bb800aa056294020a0aa6900360080754d0009d0811205bac4002a08086210062e880140814615000190803a081ecc70000fc80140bb207b0000048034080059300dee4817c469b14007896b7d4008e02dfa80020080460303c9e88046080067f033d5c805616b070005e0764c40008080159702543c805808002cf0277a480300800f472d15e4800e05db7800160800af1003384805008044ab00853c80820800bcf14d558800608001334cfb6c8018b0fc0400f08ecbe4007819cf14008a0800b89002a18803e1cf3640154241fd404f20800265005fa080201c2ee0000c08019cf0018b88220080b91b000fd880020cf29c003026dfdc000608018d7007028801009eef800980806a8d0014a8803032f618003008010a51c5ad88010,
  0xdcd08002a1c9354016c080f60500414c81463afd8000c6080022d008914817a3b2400004e14e534000c0801537004bdc800c0e9f9c005808046cf0132cc803017cc0400e088639c002e098bc8014a08007c301b054816a130ba0000a0201fc008cafe31c008e7fe3a8008a01eb0400480801979024b04822e08008ad002f58820a02e08c0080080ac15000154800c0829f330001fc8024497c0c002a082a829000730800a08b70400260800f43010ff0802a1a0054001c0a2bf400b0080b8b70013f480301c9c3c00ba0804ed100fdd082f20804255005934810a08058f90005188016a1d5c4003c08017e91ff4dc804a08043e100f1c0802e57579c002c0804b77000d4c807602976000ce052a3c00880d31c400bc562ab400d008010f10291e4802c080298709f184801207d620008808004fd0800509003511002a,
  0x80006b0c1020802a08001070800443049c5d003e08492670000b080880800c83096b40803c0800745004998802609b04400fa03d2a8016206939c01be0800ad90a32e88090607418001e080166f02bfb480103062dc002a0800107080021d016f0900140f253000040244980074032d20001278a804006408039950011f4804a115d60006653dde4000a080069dab4b00801a0317540004082711f0000cc80b008004698b705480ae08053f3002588827037673800100800025080006dbd5209001e08d7ec004a0804a6b039ea8807ea1e37c004e0803a4b002ae0801c1acd1800260807e290005bc8010080692f0055ec802cd7ef1c00280893859000084801e0ac8d80098083d38005a3f5fd4005a0814ea3002f808030080221b0045e080701575c004b80809f0002808004c7019080801e0747e40042080098903d8c08012c96d44001a080335b0133e88018,
  0x24f8400125c395800120802c770017ac80260a745ef000008800c07fc10004602628c006e0801c130077d880b4039f8002ac08005b303c51881c803fae800a203a90401ce088988006c080139f0e2ee08166080267b00288c802a080063d003e4080265a18740022080363b009ff08018080001f08004d507c50100360820a890000fc8030080368f01aa5480080800ddb002f2480109833f40042080883d00bb808054081e50b001548801e080051b20e1648092080125f1e9538801608919ed000054806c080002f14aec480627a13500312076d24008a28aa0800ca101d540168080800b000c9c80a80805fbd024d8c804408182510004248046080b3e100663080800811c170000d0800698570c0042080013d3e04e0803602126c00a87317bc009c080022d1097cc8028038634000c0800a7f4b120c803c080045d03609c800c08001d308001df00b2ed001208000470d4670804a060bb4002e,
  0x3eafc004a080010714478881140219a000f008001df008780800a08001c1153cb4802a0799c8002a087b1390000548020080ae6100020c80640ba12c000e4125a000280802897000f3080962513ac0096080024bb4a8d8802c08004b109dfa080282906100026080194901b8b48142080722f00378080661a5b54009258a1100166053d2401d608168490001e880f408002bd00c270805c039ec8008a05816c001c080c39d007c74801804a7240030080e16d0009fc80960820603000150808008002690087508028036f60001e0337d40090080011b0932ac803008645a100018c80020c18a000ae023a1c002a07337000cc0801b6b04fb8884c8baed6803e8080e42b000828804a044adc0010084d82b0001448056019c4800240801163490430807008001cf08005ab012f31000603ecac002a135510001208002ef0090e4803e08083b90027b0809a,
  0x80062301bd5080180800b1102f28080622e2eec001c08067ab020e2c802006fb2c001208010c10e1320801c080048b0547f8803e08000f1080010100fdad001e8f29100094107928002008031db0061a880360800ec300e6e480220802615000c18806803fd7800b4080c2cf002560809408000673b27e880500800119080024101c5e900b2026cac008c10a3bc0786080696b0077f0801008020ef02fa30800e0c4034005a3e8ee00010579180005a0eb62c006c0287f400240805f270007a480083470d400460800aed006930802a14451c00300802ccb0569948006080010127cf30803808024f70015a080040235f800246e8d70003c44ff5800600802047030b88809618dddc00320c7bc8000a478fec006e080033708f138805e029154002c081210f0006d4802e0cba1800380806be1002fa8800a128964002a090ed0000601a55c00b4,
  0x1800007c3b700801208057130017348048080067f007e6c8024084eb9b0002f4801a080074f062ef080a65f1a2c001e080016f08006fd011149010408006650193c081f80256900334595c3800420800b2307f224807208172450001808012038d0c003208018b31e8798801e080035b00622c801e0801b83028e80800a08008ef0da934801e08033c101845080202b5a90003a212cf4001e0294c0000c080024115bb68800e09d9c4004c192b4c004e080c9d900019880a8031c68004417e7000024080169f007898803008020b9031fe8801e080e69500049480a008002f9011484806208aa52b000028875a080008b08004eb02d5ad00240ad2ec0084030bc400020843ed90000d0806c08000e97d4e9880287c81980002086ca330000c4800c084e30b000044801c080495500372c801e0801c2b06a5a880260a27b1b0000148030080394d072f2c80044a06ac009e409c78005e08062e9023b7480740800d8500f974800a,
  0x81125d000340817e098454002c36739400580408cc0006080566b0029708038036ac00012080021d228c8c801c0800a971ac91c811a021810016a1036cc007208001b7080049d0153c9005e0807c81009d2c800601a670001805bc80001e6cc7d4015e16b80800e8080014b18fca880626ff1f4004e080181d189c2881e408005f3046a10801e0d851c00900800fad0013bc801a0802a9d06170080a60801a2d0058d480620ffbb0000c08006cd11e5b8801c08000c508002bd04a521000e0bb1ec003c080022d01f85c801059df3c006e080878f0001f080280840f630000c080f206728c053a0800d79021a588028080d8f50005888072080518900bd54803c6ce9dc001401b064006a080b16500024080840808d85003d6880a40802b1300e870802e57cb64004ad09e80001e04cafc00580c9ad4005c0801f9100f404808a447548001e08003e503aba48046,
  0x1664a80054080059f0061a0801c0802d9d03fcd880a8080222100421881c41bfd7001380667a001727014b400fe0800065080006d1b5f0100dc433ea8003c0801b41044fd0803c24b20800381c4f48011808512801820804ed70003348126044b58009c080ab11000230803a0806a8d0004d480185c6bd40014052e4c004c18afd40018080002f060ccc807a0c737800360803865033434818a08001cd08bf08801e6629c40156080067f01fbc080bc213c38002a06488c0024080273508cf14803a08006170d65788006080280d04c0d480440201740046080d4c500307883b6039fd4004c08106010005f480602615f4002408000c7064adc80441702fc001008022f700aefc807e452928000e113fd4009c08786af00008c82bc158d6c002608024fb0157308072057434003c080a10b00c004801013c3a4007e080801d000588820c,
  0x9a1cc400d85dd4dc00140afeec00040b34b4001e080006708000c7537181008008021d70bc080812c08000b3017cf8801008338ff0000a88006080074f02477480a8080011503b724803c0803b21063294800802e43c0028081721b002094803c080023300d1c4805408247f300017480860800d69018b488048080357b03d1a8805e3039e40036080928700cb1080cc0800125060168802608006fd006f04802826873400aa13bc0800580801369213558805a0805dc7002b74800e86afb8001c0874cd10000f080860be47850000048064baa674001408038a7003664829e080002f080003505161903d80800be1016d88803c08003290263d0802c080c83f001078802402c7d0007e14978c005a0d850000242375080028080b93b00025880140806859002e40802808167630000f080123b858400ba072618002c227200000c26d7e800640800095940b60802c08001070a66d880363b3d04002a,
  0x80c51b009b1c801208002930348a8802a026bd4003c0800cb30686ac80320605d8011e08123dd00012c80360800757014b208036080033b03bb2c804a0805f5d00c52080460803b590122c4804e02c448015c08001a304d100842e0803347002ec481b0080008b080029502d8fd00044ae59c002c0c6b14000407869c019a1109a800300800ffd008b8880040800139028a40808c04bce800786bdf68000a0803d0d04146c80540822bef000a2c800608491ed000090810a17053400360800167059950805e08003b91571dc80062b4d48001a08000490354bc8076080397d06b83880386282680006080cf0b000154807c065dcc0060080042705508c8048080009708000bfb373cd005a25a1f001200800107080016f0beb910012065b7400420800a576ee4b8817c083ab77000490813e0401fc01981154cc00280808d5b004ac4806e3e3e880046085dc7100003c806208021970007d8836c09f3495000010800a,
  0x145cb800761a4c6c00ea06cc1802840811ff90002e080de037fb4021c082fdc00c6104c600070cc7e0000120800f590053dc803c058344002c3bce1c003c03abac002a08000ad08924080ea0809da90005d4816c08093f700663c803208000e9059cb0801608001851866b48054066ec400780a9af40024915804002603c038010c080035b10f2c081740800259018348815c0803b89058b60803c24d3080066080071f051a1480b0080438b005eb480460823c2d0001b08048364b6000120801ab1002c94800e0802c81038de080dc08044230005e880424acb7400b00bb21c000608bdb33000028802a48fb3c006c088daf70000dc83b408298f3000074800c3eaa94001808003fb1d8c948198cf5ffc00a80801b6b002c24803c03776c007c0f74340030084dfcf0000e4806e0801949042af080300831fcf0009b08064080020b0212288036,
  0x80748d00e36084b65860c401620800ac1001bb083160832ff90000848008080060d04e874804c06d464000229bb9800520f5c34003c031a6400507ec59c003c080005339ab1c80a6073428000c08000c708003ad01dc4100620840c2d0004cc800a0802a730668e8800c0800cfb045330801408002ab07a8288040080ca930019088044080061f04516080280800593002b50801239ffe400080803703000f7480222cb158000608001d3099b0480e006cb440190086afc023a03ab1800980b5f1d700000881f8080116300873882200696d8002a036dec000642baa8001e08000e501ea14804408009070a654c802a080ecdd000e608054b159f800540dfd300016080034701665c80660800647002e9880620802d1d005e9c80700805f47003234802604ca68005e080232f04e9fc800608006fb00726080800805bf10093e080700dd7c00050080224b004ba080dc080028701e9d88020,
  0x800101022944832a0801de1007bd8800e080de5b000ae4803c08668570000c4804208391c3000560804e28441c001c08005d100cbac828e080040f0235b080423ec4fc00e408006fb2ad4f48002080014b0402e08052979e3c00f003714c000c028fec000e0800d2d011e58805208002ab0d9ecc800208000a308003cb01f101005a0cc6349000004806c08105e900503c80b80804c6700075c80320a98200012ba64dc003c08002e3024ba4801208001d30ca8a08018092e09f000010801229d94c004208256bd0000e880820802605099594839819a8040042080025100f350803c049d3801bc08012b300236081a408013ed002d68815a68d66c0012080015102ff40802a694044003c080011508005510204fd0026038588000a057c84005c48ab94003008046cf043f3c804e08025cd0669e0805227f924000c08020ef014b8c801804ef3c00140b67a4000a27ee68008408001755127f08068,
  0x8005ad013bd8805408010511041c0804a5bbcf400b4080413f004edc80120e7fe00070220a4001160f454c00be080015d2080c882d20aa41c001c08089d100288c801408027c1044fd481200801ec7000b3c800c080034707ac24800c79768c00340824389000534803c858bac001a080287503f2508016080c06d0097bc807a08250e70002b080180428c000600800eb700ca00801e055544004c0bfacc00c036cc5402c602aa60019c08009850e725880b0081aec10004888034080013313aca080840587e80030080028743f54880d20d3884032c05a61c0018083ce170001dc80040a443c0062080052f0391c0801c083d48001e08001610e0f94803203276800180802051006898801002cc58000e08011470375048006080108723423080402f6f1000020d0f7c004602e1a0007e09a524002a080014b08002f502a151001a0280940268,
  0x80014b010280815008006d342a2a0805208024cd039d8c81220817513002be8801c08017a50009c080600801a51015c0080ea08006230f110484f208021b3000948801202c33400f2064cc00030080044501aba080060801b3b03a99c806001b8d4002e0ba4c800089878380066081ff8d0010048016080095f1893308008082f3630000a0802a08008e101563480461050c0002006c380002203b3ac004808c51400d405bf8401c80809e33000a9c84480812cbf00060c808c087c52500002c80060800175080075700ab41003422dfb8004417fa70003a080164500acd48092080006d0245488010573f7800aea040dc0038026e6c000c08002f5004ec4809408007731d298c80122dacc8000c080007161cbf080140800f3100b518808a087759d00002c81aa08f740005e0800d0f01ec9c8090d3c62c0014080011b08001c904943d008a216808000c08009c7003b30806408008270101e881b0,
  0x800407007700801e15b6cc001006ea0c00248426dc004435048c038a0fbd4000060996f7b000014800403d0440044080026b0065d4800c932fbc0010100000d080009d872db500260210a0000a05a1ec00ce08013c3007cf0800a128f6400b0578b0400460801feb008d908192033bf4047c08035bd004b8c80dc0cb4e40020080468d0031b48034081230d0035c480360800a810400f880c8501c08004c08b711300006080080800c0b0c29b0801208b179d0000648040082b9450000e48038210fd4000414b32c001a08011ab00578080180801c0901403080cc463708004008001510213a8805608022b700bc7480361b7de0003a080146f240fcc802c08556df0000748028055e8400140814dcd00217c804e08003f117f24080b401cbf80010277848000c080bc410001e0803e019934001612f348000826af580042082fbd300005c8072,
  0x1efddc001008001e77579a4800e0806e7700475080060822769000074803608344cb0000988006082989d000c7c802e05c49000440f8b5800160320dc0014087bcc005476dadc004c0801c8d1a6454816a0821fa900026080f60800da30f8504800609bfffb00000880180801d7b0073a8806a080ad53000edc804409463c015c080031d00637481f2080024b2ac70080ac0800049d265b88018040248004a08014b70897a4811e0800bdd9a606882a608000ef080028703f03d00800802a9d00071c8004080023b06b5748036630828001e04220400365bd7c0004402ab98003a0432fc007208001391acd6081520800161080084100c3650028022efc002606bae0007006aa40000264e02c002e07ea200068080463d000fd0824a080ac37000cb480fc08000e9080011b01926d003e080bea900a9b8803c080017f080068300d671004610d5bc0098afd80c004208023b1000af080662f237c0042,
  0x803e4104544c802e0800985772c20800c108cd800c869f7b8002a0aec4c004e08629b1000038800a08065e3010bfc80140e07ec001603bb20002408002bd0ba108804e181b84002a080139318cf18803602d48c022401b4c4033c01e2e402920dd718003e080ef9f0020bc805e080064d0092a080380800a9f00c170802808081190041a0807249164c00367823d0005408010f301a5f8807a080bb69006b9c8042080c46f000910800a080124702097c803602cdf000122063c4005608155570010608018080094964151080100804963004e90800e0800db7002fec803a080010d02bd40800e0801c33002fd48012382d0000100800097080009d0545a100d808021b500b790803210243c00c608005db00b44082080808ce300ce70845c99bef8036611fb4400480805a9d0022ec80329845680058080010d01fde88006080016f018b7c804a080146f020c088018081bded0000888006,
  0x804451000de8802208003f508004eb0087e5001a04fba0001c33c1c8000e08098810072dc802805fff4003c4bc2040030a3efe4002a080ad050006308012080013908001df0ca1ad0036071100021808004450da890800408023ad07f9088092080bed900015480160808a850002e88012076944006c099c94b00000c806e04802000240a9838073008008c32503388006080035f08003c70042cd000e08003d100ef30803c08006a10128d88058659fe8007e28f3bc000c0806713002454800c0802bf9042cb4800259ca380018253388003c080c3e9000bf0800aa515b4000e0806d7300ee60801e0da164001208002cf00a3c080a0021c00002a0800a9f00216c815e080bfe1001ed080c06baf7000a00801f910008d0816e08136c70001a480e40800dc90ed92481b2cbdda800c664f99c0022080030500cbb8806e08005f3006184802428a6cc00220801253056670817c0811fc9000388801e,
  0x44ac9c00503c806c002a080058f1076d880c006d4f8004604812c002a069d68005a080022308003d101b0b5012c136cd4034e08211d50000f0844a080016f0a84a480380996bc00240235b4003c0800a31002044800a0807c8b0002588018081b72d0008b8800808020630053c8800608005ab072a84800608004a3011600805831d6100044080032900bf68801c080037321c8108074094c48001e0cf2140042332188000c0c9c5000060876c7f00007c800c080025100ee0c803608002690bb3c080245cfa080048081157f0044a880a6175a64003e2a7a60015408009eb003a98805c0edac000a801c93000040801381008748805408003c70351c0801408bce91000068802e19479c0042061a58009e4606e40072080135d0011c8809cbe0b2006000801c190395e080b208e25400ba08007bb008148800c080003d08000674906b14008080356f004a208084,
  0x8001cd01157c81181b26ac00f2080004905c558804e0c5a5eb0000048126080013308572081c81f2d3002f401e08801e608e1931000014801e0801b55106b2080a80828b43000110801008003b900ca5080120803cdd00606c8026080178d05a2808016080e747000444806001d42400020802bbd003f708054677f38000a26393400420800295045c90801208008dd00717c8084080010f1e1eb480180812ea700011480060801f75001518804e0800595290664807808ea3400660e30d0003e3443e400dc6990fc00140800265080028d011bc50016136158001e03d0d40006080052700b0408078293f1001920800a6357254481021b5c8801a60801b47000dc484b60a570270000108006aa7334001e5101480010080486d0008e8803c08008a56aa310806c080166d006378800c080002b080003d348d21005a08f994007866d71c0036055530000e50f27c000c211de40058,
  0x124300001c0800eef005f58801a0801f85000ecc80c40801ba7001644801e1000ffd00fa50801e0800e3b0051cc80260803bb700e978807c08000ad0210f08074089cf804145328400010080396b0571e0802a080016708ed64801e08002391547d0803208001f7052d8c801c0800ef9032ff4802a28b3600026021c7c001604ce78012c080118d00339080780e33a000301b67800006080562f000e64801e08000b3080015d0277f9002608006d914c914819208035e700731880240802ec10011808126080f46300197c801e0b2bc3f0000088004089320300003080242e8258003608002ab02ef7480d20ffcd80020aa0bb803fc1923a001540c0a08004808008e904bdc8804208eaac001aa96490007205f3a4002e084e5ab00003080240801cb7014b6880260c643c002e0803e81000540807e080d4f50001a48012023e200068351430006a02979c001e193a400032,
  0x800125080044f02940100a231755c003c43761c006c080042504b9248020080034700920c80940811cb9003c3c803c0813163000924800cc45c6c001e5996b8000808015cd0022d88016080206502b44c800c0802135008c94800e0800e4b0025e880a20800649055a14801e022df800c6cfb92400720800ef900adf8837c0801b830cdce080608fc0a0047c08018d7008fa880220285e400080800469003c648016073f98004405eba0001c08016bd000ee8806608031f701935c802057a9fc010008a45af000054800e85ec40000608013450443fc807c0806b8700168c802a08008db01ca28806005485800500800b158f33d88028062598005c08000c7324a0082c4080624b014bb8802a0800f950045dc805208000952932808030158760001e080439302636480aa08003fb0052108030231950007008001a506d17080c8358ac000e408000e943b95880cc08001e7031460825605d7a400da,
  0xc51990001a08003ad00c914800a29bb18001408002591f1b40806008085a3000a008064085f16b000078804e11e4f400922e93b80166080008955284c8002a7ebb800720800e3500b044808e35ce380086080026535f9748010067a340194073934001c0fb28c005608009590519d0806a0803f5f00110481a008023450f512c822e0814f8f000100822226ef640028080204d04fbcc801e08013f303c7b08014acde48000471dc000038082b3370000708022080b5af001e54807e08001cd0219f08068688e8001085ed75002be06d274002e0800fe900b388804a080052706572c8040080350900c144809608010c1005178802408002d70e0250800603ff0c0008524d5c004c021b64006c08004071df8d4805a0e22f0004408000899304b8804001c1280018c349c8005a3a9f8c00d2180001d2ac6c081be42345400c6080ab71008f68801c,
  0x1993bc00260807a65000628801e0802f51023c148004857d9c008c34a4ec0012083c9190000c8800408009238bbf30840e0802d7108d0e480480800b1b001a9483ec08d83af00004c802a08002b317c5788016161f4c00800805cc902083c8046080020908003550099c100200801e4d0b7b8080420894c4009008005810104e480480fb51c0006080370300064080220803ba5001074808602ee1000285bea20006008000ef03f7e0805623495c000408041ab00084c80142cf98c001c9d827c00082db91400160302700002033b24000408008e159b344803c080708d001b248054080472f00255c80120800095025bc0802c080051105f6488040080031300691880540519c000fc0bc71805960801f4b0c08d4804c08006a10e964c8068080018d053ca48018905a5c004c01cd34000e080094d22fed08010080048b4a7d5080f808001a30115c0806c08014a10593f880120801af30070dc800a,
  0x801f9d00183c81080844eed00008480021dab780016080159b06b42480420808d5f000378803c0827031000180800e08026150164b480120804f850015408070080033d004860809617088c00240800ed14f52ac80060822b710004e0800808c6ac700007080600800b1b013db0804c0418f800a4080023b08003d101f5d100e2bfd4a40042080075102131880300810d9300181880726431640012105180002c08206950011c88012bf44f4000a08013f90338d080146126880060da78a8005e0a9ee40002979448013008898c900013881ee080009704ba04858813e8e4003c080305b01a7a4800408000efaa61cc800608f7a45000030804808135cd0001e0800c0800b9b005a488032080ea2f000d9480e208001a3021360805ab7aa9400060800c5b00f4e0801e029fdc000808049df00eecc80960801597002318801206cdf4002a0800d21002d7080280830a2b00006080ec37e5c8001e0800f3102284c8034,
  0x80163923ff048006084b2b3000030800608001e705a834801e0800a6f6e4df8807a373cf4001c08064f1000fb48002c71d880060081016b000148800c315b00010216ebd40028080041b059e44805a080076d04f5a8801802ef08006c08008db01563080fc1b3048001a0d66fc00220801e890ffa8080740804c990006088078141ae8000a073ee4001808058c100080480240801a6900354c80062ae790002c6b53e8014203087c002a08011ab373e608092a3b38c054a080074b0075788026c4e4c4001608000f11b5af080020800df343a6e4801c0802e5b00810c800c0807a5700582c80060800f31054c9080680800d3f2d9c80801c8c1fd80002080af99000ed480540801237055ff4800a080040f08004450054a90020080cea7000ed880a005f988002627e6d400d808010910fb23c829a0222b8014e0821fc100042c82e208ab7490000a8803c019b00001e08009a34983cc8084,
  0x4a68401068a78c0004a08003e5080059f00b5dd003a08080c90005b88056030154001669df200066080137b0136a480140800a57231184800a080be27001938807401e1f000044e6a08005a40ab7400420800355020730800208adcc0142ae1ba8002638091403a61a9a3000860805ae5022714804609b4180038080510b004888801e08005d1140ecc801c3551f400d853b0d4003e080159b000d488036084df400a6080032b0096f080fc0801b650ab7c8830808a0ae9000058800626b6ac001008009fd06462c80140803e1100067c80120cc0500004049b480060022d88003c08000e3042a50800e0449ec009408a4d5900003c8008082053300007c8064086db8900011480a401bb3c01060800611002700810403e6f800466fb2bc003c080009d3864b48008080bcf300340c80480962f2f00002c824c0806f2f00307c85a00803f4100f9d48010,
  0xc3b38013c1c31100102131a6c00c802b09c0082080067f27f55880120808a79000ec4805417d18c006c0813ab700011480c8080349d0007c4801c080096b00c684808c9665a4001e08007374201a8801e0756ac00180826e75000efc81f8080b4350001dc841214fe380014076570003c2e83f8003a023f1c007e6737580038285488001e080005924e80c801c080087101a94c806e08bcd2900008880280802cef00190880381b83c8006c080166f1195d0805803d2c0006c082c71f0000d882400800d2b03f9d8800e08b42cf00001c83060802329009dc0806c1ea1180004080130700156080ce0803e87019654803c0800125219cec8052080040704df288008080006d080025703a31900300f078800040eb8f000bad3311c00180809de70006b48044080201d005014801c0a5930f00000c80540800e6b019fec804e9b7af800200cb6980028080001f08001750f32e90056,
  0x80005308001fd04092d400808079f3008714805e0800d810da22080080801c5501c1f0803008003fb5589d08004080092b48eda88018080457d012588803e080009508001330d45e50048081315d00023c8034080034718470480ce08046b1004a38801c080074b40d4f08240081c2e5001350832424a3080014349b40003408001cd1433b88020b7f7b8000672f5e4001e9205f00022080047f32adec8026082a05f000140805a04400c002a086d89b000088821c01a980017e080298301a73c8024232a9400440806857000a24800a08003a108005cb004b6100148a1838004c0806a37000de0800e03e69c003c080222b030d0c800c0efca4001e77f30800480e1e0800422526c4001e553358004608003010ad10c801808bbb55000084809c08002f9013464800c09190bf00003c806828d5dc006c080f4df0026cc827c080092b110d2c80282af7d400c21017b8012a0800e0900369c8048085422d0001bc80ce,
  0x2f0c9800660803565000d6c806067483c00040800b290093b4801408021410073c4804c0800eed28404c805a178e00002c020d680618146228006a0992640048085963b0000fc806c0800ab5019cbc8020082554300016c800c10b40c00d00361d4001e14d88800300bec08005c0801d230074308030080018d075ad081b066f010000a356eec004444438c0076080002fa68b888024084bc59000120804e811d640048080026b006114803801b22400521070a000140a95055000008804c08027b301eea08018082963b0007b0809c081c1b70007388014621df0004008028df001b90800208504d90000d4801815c4b400f40bd26403809e4d9c00c409fd9d500000c82601c0f240012022858002822198800320805ad3002b84806cc2255c000c1cf3cc003003469c010e0537b80046080038f14ec748018,
  0x454b40136080017b00e2f8807e0811e5d003504807e33ca2000bc08030a900d058807e0807183000d4c8022081ebe70009a8815e039cf4035e0800ec3012ed080f0a11210003c0b6d780002080127101342c80121740d0003a0767040056225af000240800a49157a48802a154114002a214d20005e081370b0001bc804a08010851a1d70808a247f84004805ba9c00ac02381401580801ab1014b6480c4080127300798c801408531cd0000348022024c300048028aa00030080169716560080540a90c8027e08005b30bba4483b824ffb40038585cbc00060f92300006ba091401023762e000166d7f04006c095f640018089d41500002480780809a1b00186c8006674970003608006491f92b480260713680094080bbed0033f080067a8fec002408106eb000dd4800e039ca0006403c4f80008,
  0x8001a3058e90816a080085d008e9480721bb708007c080021d280a40800207c754045008181f100013c80a609b3700002080322901526c800aa7ee48006c08005cf045060804e080b8bd00570c8072080147114c220803008000b3092400800c1c46b8001404ba40004ea452a4000a08147d10000f0800833fb00000c08114010032788054027d40006a0800af300164480e4081e00b0002ac83560802be700cd8880ee085677300003c8012d790b80006080022d008b148008080101f03530c80ca0951f3700001880620813e370001fc831608019930013f880f618fda4003803e3540078080340f0401d480040809b51002b448038a24304004e080105102b288800624437c00880807f31006954800e085af110001c080700804819016260806c084d9830000d88020080028d22c3d8803008dcb8003c080047f0052108022080008b08001a50b919d001a2d8ff80042206324002e10000173c340881ca,
  0x80285b010d20804c08000c1410748806e7654340042080e5850002f880840800f2902e96080c601e51400f408018d1011d0c84220877fe9000188803ad8df74004403610c00040800a3d00b9c4800c080060d0584348050031f940036850240004601a3340002080d2610005508094080035f01bf18805a0e4a74003e124fa8006c03f380009608082930013f480a010100400360800329016848819808004bd0a8048828408001f30110f0807e76d5f4000c01ca2c007e08015cd03df608010080010d5cfac08056080210d0029a480220832d970008108024020508006c0218d00066d958dc030e0803b590108c8801c080e43b0004b0803239d5dc00762c4cc000420837165000204801a080121d015608801808011273600088006082bd17000154802215e53800180800139080036d0691f9002c0800101080016f12fe01006008004d528d140801e0c5b9400a60800233080049300e1190324,
  0x18b8e400120724f00024b7e40800900805957000a4880460efcc4002a08019c70abbb8801408001070321208004084d5b5000318808408001a500af508096080222b01de5c8030083ee5b000084800e0603b8008e5c4774006c080061703387c8062080009555357080362ae594005e080fc65005868800e0804ecd0016f48016080d53500060080180de390003c27325800320802f0900397c805248a8f00120080343706069084260e8314036013f7c4000842037c0006080068530be588006020ee4000a025b18001e08005ad02c91c8062037d08004803c7d8007e0821c8300051480160905521000030803e0801e71065dbc80600801ad712e4f4801e01f0b8000a1e4b3c000e08019fd005828806c1b7870007619d7b400de040ae8000c080891b001290801a080013702446480546d922c001e4e0658007c0606c00050,
  0xc60ac009a08004bd3f105080140802d8901fdc880240b284000046160380042080d01f001a0480140801f910019dc801c080254f0049bc810e0809469006eb880020809589000c44800a045ba0001808024af0008d0801808080230018c080600802d71018180807e059d6c006c08145f900039c839c14d30c00c00803b9f00071480240800e4b23f7e480504684e4012cc0970c00160823b930000a880420811fd10032ac80d20800aed00786081a60800043048cec8048b327e40030c0b3a4005e120e28000e0724f4002a080023b01682880ac08016330da76080200320e0002e570fe4002008018ad001d3c80160c43680062080281b000c2c802e0a25b8002c273f200016080de2900018c80069652f8000c0800af32e73d08042080b6b3000174802c0808641009eec806c06e474000a096ca800a401f34000e20802d1f04ebc480b612f230058e,
  0x816217000b0480da0a085d9000008804c08015110331e0859c0ee0480034023d000042081dd6b000b94801a080078b01e718802e03da04007a08006c50020c880346f34b000120fc18c0078a21a7c000808d543700006480be08293d10000f080989713c001a208003c7047f7c800c5eaa54002638ff180058598a28000e08002875e060c80dc080057700462c804208020b102133080509d3f900036082f2810005248012080003508000fb5c846100ae19f0ac002273d1c0000c0fee98000e080028d015f348004080368b02478c8018080134f0021cc8012242430001e0e363400500800b930129948034080877f002c7c80486dce24005a08029ed0068b8815c3986d0021e08025f9002f2484740800ffd00562481b6080206500fb608010691140000211894c001e080004705348080782bf6100022053a9c000e0814a4f001330801608006cd00c2c48050,
  0x497f8c01ea08003ad00b0b885f40800097042c608056080ded1000f148040047eec0030080051532efa4801a087b55d0000e0800a640a1c00b608002599a1320804ebace0c000a080574d001110801e0e1b64002c02f2f4002a05af38002808002414f06088072084ff130000cc80aa676940002e02bdc40008085bf850000348024080e60900034480240801f671505148042080013d10ff408048080019906ac30800602782400040800b5120ba048020d89b14005a0800ac1001eb8865e0b21dc000e081d2cf0001108024080018d03140880422266cc001608003f105f9b880142a1990002e0800c6d01065c805c3c995c004e08000714d840080fc0801499000d48801e0800c5f1e45c480a00800d13017a0c8032080005304076880345b2cc000780808341011e50800603756c00062f722800b082f5c8002a08245c300019c8010093e93d00000c805401dcac00a8,
  0x48960004e224afc002a080055707cc5083480800bcf001ce081e008130e1000ba0805a248a5400747604fc008e170d18000e0800dbd5218c4801008002dd2a2fc4801808329c500005480960800b033b7ff0809e700f34006608024d90009588060d9d66800540aa420000a0812907001c448014a5c94c002406476c001202d8f80018020cf8001209f9c1b00001480700838d310003548044080b1bf0003d4809a080035900a368805a080093522de7480ce0843a6b00020880dc080b76d0003c0832c08050ef0105f8830008008f91491c880c0080a5fb000c28803408002c50a6c808086080e915000274803c080a039001bac801e8c0ec000340828903000078800c08000ad035940802a01f52400300800b3f005dcc806608008bf01e6c08036098785900000c803203c35000240806a6701c3d88108051e4800341b7470004808000e9080028104e1e1001a22d9d4002e0805a13008670801a,
  0x8020ed12042c83d401c9cc00a60f8070006c0800c315e816880140486b0009c0812fcd00018880a8075518010e0c4af1f000004806a028698002408a8e7d0000908008080001775e800800619ab840004080098900f48c8080080157d0da354804e07ea300070080017b03c2d080961a958c00c80801349009ed481d80294e4001e0c8958005008023f90207f8805208017b902e80c801e08000c50222a880f008076550012d8807804b7c8004a0800427005aac809c080b1190001ac8312034648012008005ad00b5d8808208468dd00048c801802e0d400300e156400b428eccc006208026dd009b48801e15d7e4005e080144d0038708098065ba00082083bbdf0000cc819408001d308001fd007ec50046b403d800980800511531268800c063fa0001e141a3c000c0805aa3003b3c8046080006d53e680800e01e8a40172ae61800050089f600040,
  0xc8448801bc022e80016c0800d1f0135788008080300102f82880a008000a3080015b01cae9004a08005db01b55c810008052e500362480de080261502cb68809e08006bb0020bc80c008012b9053434803a080076d005898801222d49c006039ad1c02840800dd50025ac80720805e2d000db88046080026b015d5c8008a8c79400a008013691b98c48002081381d00087882740198c0005009c220000a081c0ab00012c80840805e75001344802a080220907ea50801e080044f006a74800e0804e8500041880e80800e570108d882600806c9101be9880c08658f80004045840001408044590061b8804c079e00015c080157f047bc882e40805ba3006380811e684c5400aa167b300022080c39500081c801a6e130800040800d1300c0f0801a08181030006bc80d80487c400181c381c00066ba710003429ae5800780803c430024a88024031e90000201a8240066305120008e,
  0xd8df40042080027709e1a0802e105594002c0829a0d00059c81260807f31000260821c740c38035208005e7002c64804e080052f08007d30040390014080064144de00804801c670001608001f302e1dc803003b5bc000c05cfc4001808007370391748014d38f7c0064080006d0800125025cbd005008069f700244c805a313c48023a533cb40186023a58000a08008dd64830c8018024a8c001216995000180800a6f0168c0801a0bf824006c4e039400540354ac003a06da8800360820e15000c0c854008024d900075c800e08f1f3d000010802484cd280034080002908001c91112a100120809b270001d4807e080142100894080440800595031fb8803c080ac150005c0803008014e30876e081120800a6700df2c81ee0804a3901b5e0802202157c00662522d0015e080005912aa148042080010f025a30800a080363b07f1ac80120801e89006ac88020b18258004e080038f0046548042,
  0xd59b405660529e800040800ae703d260801a294a9c00182342e4000c09484ff000014802a08000c50182f08006080142119b92c801807dfec005808036cd03a2b481200800e17002d0c80143f7fc400520800257145de8800c14a0c0009e0823b730001f480120a196000520800493018f9c80080890947000044801e084760f000070800444a97800322efcc4004e0805bd5014e88805805d4c8001e08006df719bbc8002589058001c0801c27014ac0804208003b905262c81c804914c012e6b2850004c081b4fd0003a880920204d400b20e433000600800e8704c170806e2244d40112090b1c1000030821c707d1800f632f214001a0a23589000008802e0a4c7c000c0800d8d39c7ec80060800823008448808c080001f08004191e5e01012408013450efe98800e9ede4400424fb6b8005a487fc40018371e94010c08002e324957c817c,
  0x8009857cbc44802201e558012c2bd2800108080022d01887081ee29a7dc00d0080ecf30033cc80cc08020b100ae84800e5434c000404aebc0002604f20400180802669004a14801e080176301bdb8803c096ed7f0000108094080509f024318805c08005950029f080720801aa70053448052432768002a034adc01a008011f501782480180800e950ca66c80340800d2b01ac6480320ca0e80022062a540074080083f427c348240080149f001d24857a08152f30000a8803e0801e890157948004081c3ed0003e4807e08002510229088026080f1ed00013c803408005292f17d48042199ec000140802527003868806c08008050499c0804c0803571008268800808005c901acf880302c7ba800042b8390002ca450580046023454015008088850003e4808a0800dab19d8c8805008010e7008338802408041110004d080420bf90c0018154e5c00409a919400c00266ac02c4,
  0x80089b001e04805e082b57d0005b88042a8987c001e0803841009078805a15060c001ed0f158001a08029e9009e24806a08000c7630c90805ab04dd400300802dd30ad694801e08074ab000d8080242dd0680032287cbc002e0800115ce66e8802c08002e375c4608058081a0a1001d70808a08000ef375d5c8048080d393001d948002080157d00a76880100801b4f00b928801804ba0800540800ad900ca50809c1a85a80006111c3c000e08001bb0168d080060814467000104803402c4b4003e0872c91000080800609a26310000148040550aac0024080099b33bf1c80de0801433005070804808020c30068a080306f5a0000480800d6901605080e4b38b780080395648000408011a10016208018298e90006e0800a810016fc800a1126800228081c835000c308020085f90005211e3a4017a0812e7700049880380800133080035f04ed8900460800053080009d1cf4ad00020800419007468801e,
  0x799718002a080021d08003b901d05d008812807c00500802597001b948048123f7400b4080624b00a25c8010611964003804294c002e080069d1383f0802c08015970207088018080055d01859880340c48600068080883d010190810c0b3298002608017090a88a4803a08000b379a448801a02e7a400300b0dd4006c0800f0d0072c4801e084d695000050802810428000861042fc01442644fc00720291c802e2af5ab4037808017f30025548016059f88001e0800f4301782c801209ebf8001e0a67f400320803b39000958800408b34dd000060800c08b02ff0000a8800608000e5080028d0203dd00620709780042347c240004040c440042080025702fb68834472aba000540a09155000008804608004d521a53c805ac7a6e800620800c6d25e3bc801c0801b3b004254800e0453a00010080025901608080840319c8000c080021d080025f078661000e,
  0x800c0b1205a480d8080015d02966c80780801169181d8481120800923004878802659f4a4001c08000b3080057703492d000e08054e90032a8800a06df2c000608012c105ed58802c080283d0d6c60805a04f73c0040081351d0009b4801a08063f5000368807ebb51fc03d60801d9901c950819208044c901806c81c8080177b002b5c805c08036d1001904802a08000e508001cd01321100225208840038238c7c004208001190184e880344dd150000caeb2c80056071534000c056f5c00de6a54b80004746eb0008c1cf078002e0809c9d000fcc816202f1d8004ab8bc8c000a081bb69000510801e027c8400da080003b1dc2c0804008005e716c8c080449131a8002808004d5bc41f88056080a81d0001ac8060081cbaf0000ec80420810c670002088238377748005608025f70082fc83b408033ad00070c801c08000b5430c7481a4941ed4000c4598ac002a0810da50004c88008,
  0xb3872900000880280801247004f988050378f88003a034314003c08020630095c480262e7030000a36addc0246080f3d10002d0800e022b3400060800283080030501592900120800e8f013f0c8082019da0002a08003df00cfe482f60813c7f0018e0803c1abfb8027a049cec000c09b22c0044095ffc004608004cd0118988042d68f0c00a20808acb008340800c08006110072788014080026b012a0080b40802773072e38802808001c900f8b8818e08000bf0f05b4803008001b116cf3c803605a7a00046be34f4005c080279d04d764805e2a37200126be48740308084c9fd0000ac801864b1fc006008006b90b293480100806d2b002b1480324f00f0005e9a08fc004240c830009603624c00360bce380084b4eb500002080366d0004fc808e08013ed005250803042741000a205697c006201cd380082429aa400d4,
  0x74ad74008a07042800020802cad00076c801e294398001e3114ec005a0800089080010f0d40f9000c557cf0001008e388d000030801e0800aa901a79c8066080aee300043880540b9040003808002590bdbf0800a080033793579c814c1a3c840012080d7ad001180818a08036af00a47c80a421cecc00160805e2b000438800e5aa1440094080080f0055a4800204f7f000423a811c0016750900001a0cefe40034080063d00747c807208063c1014b808074080187d0110a880460800175080046300fc6d06da66f57800305d3ae80028080008317c2c8800c0800d2d20d570800605c094001e08180af000f7880660802b4b00707481ac77680c0016029058006608b5faf00009c8056080011b0800199020081008a089c50b00004c803c1cc7cc000603a2f8002e0800779015c0c808a054dc8001e0807ba100051c807a081193f001f18807c080007f0a0470811c1bd7180090,
  0x8024190048f080141089b8001e0554e4000408208d9000abc80d24a5f80003e4a7154001e08209a7000178803a08028d50348fc80500eb5c4005a08000530782008034080006707156880300803ea100b358800808087a9011738807608000b308002650a1ae500241f2c2401985ddd9403fe08031ed00248881f058eeb80018135b88008641f8540018084bb6f000274811e080015b416940800c0800d3f008b38803e02584c002a0b5e9800047661d000d2080c4eb0063e4803c080db7300114c8020080d3b100238c80182444e400a008000c101c224803c1fe9cc0032221c4800360890d4000c0801f51002864809a08049d301d850801e081a99500084c803206ec900030080f607005b1080ca0801a87030c2480320ffcc800fa08012bf00e34c81d40800e093bd0fc806e117580004c0808e910013c885ae080e279004564803414772c008c08ed56300001c8010,
  0x39fc8008a0821b7500093480840800edb001cdc81de02a0600074046bc8015408008e906bf708006080082700950480d8080013900fb7c80140c9eb4002208001a31cdd18801a046c94008e0800b51008058800226abd4002808fe39b00002480f808055850029bc801252cc90002808018eb20c2e0804408023c900e37880647c30b0007e0800c5f40edd4820c06cae401f608155830015908248756a0000760e34e4003e081bda900059880be5cba1c00540800cf703cc2480e60802063001858801030934800b4080a699000660806e08009a3355b34806c5d2d74003c38221c005a07f040001c08005090192a88104cf9e00003a0693cc0006080446500b580801808000a715945080d2142c5c006608001fd01b8a080bc08132a100017881e60c0c283000004826231f5a801be0800af3001ff480f408008150048b480245e590c0008080064911d0048046,
  0x50ee4000a0802a650b4900803c0d1778000c083b5c100009080060800cb3143fac80300803865002c04801808001a3015e34800608023bf03d57880200467080052080067f00381c823c08005ab0049b480c6113920001202d44c0040080e6810002dc800608415150000f080260800fd1004ff48004080013308002390a5f25003e08130d9000760806438a4f8019e080051704abbc807e0800209080065500ed61003808045f7035890815c237a88005e025eb4036e080082700e420801808008cb03f2908076081314d000f84801e080016103b2f8805a37a574007408001f301d14c810008067c10066b4809c1caa0c004e14b1280018087cd9f000048800808000c501f1a8800408013191a78d080080800097080028704d781002a0815901000f2c802201b258007a08019510210d4803a08001df1a1780800e1ce34400820800c73049da0812e90db44003a0802ba9018f9080e401ace8032a0800a9994884c80f89385fc0006,
  0x6717c802a60874d6d0000f4801e08001b7069ee0800c083aaf30005d8800401c140002008003e5034300805a0809cc100035c805a2d3ae800160800a9301d55c8074080a6c100061480820801615009480803c07d68800420813f6900045c802408000e939d9ec802a02dd080042080044f20ca0c805c08002ab28c79c80340801d75005994801208004e1005460804e027834005608003132111d8818408040f901e930807408000ad089e8880660e95ac00fa03f7c8015c080011b8136f0801e098d5d900000c80200bbd8c000a08002f903eee080500851343000140809a0800de5008e2c81ee080b68300047080d202104402ac08027770351bc804208003cbd48ab0801608001d3080040f00eb8d000e02a99800061c4c9c001e08004bd004e208004080496300175880126d1b5c0008080099b86fb6480d208002e704e34080040465a8001462f9b0001c0809e0b0003a880d21185e40002123490040e,
  0x8134d70000c8817e080040f0079d481200ed0e4014a08007130056b8828a08018fd039fbc808408002dd08004b1007dcd001608303df000270806c02437801dc08063e90036408034080026b006d38802057e858001c08011f500c4e0800202755400880800509003f3c80320805d190091d8805a1d086401b40802e39001014801408000c56d13cc800608027350031d880480800fb50013e8802e0801d4b00312c8032080eb800600801b3112461881fc08209dd0003f0800608018671b245480a488daf4037c104f9401ee080143b0d4c4880ac08078fb0121b0803c08004c701c45880480976525000018801208016e5000dd4803213cb80003037a4a000284ab47000200804997000cd0801c16bfa800920836799000044801c08048010083c480260800301080055d007b71000c04295800a80804807011dc8802808218dd000078820a08002c500a0d481404daed4002a09893000420329ec007c08006d902e2b481d6,
  0x8059e800100cbec800542bc1d0004a2200fc0070080205f02ef5c805a08971e3000048804e09d5cc000608046c90117c0802047fe0000340800a1f228df8801208000e9178af480a2080139d12279080260800ef900157c8072080016f08001cd00c1010012042764000a0801727000a3880060e27f4008408113ad00021c80aa080030536cc20802a080080f074c6c8028080028d04161c803e082452d0002c080040805d1302506885ba0dcfe400ba0800a21002710824c080f7b1001028800a1cf71c000e107288001c097b3000267e3a0400d2080b14d001ba08016080021d3933fc80860822e910002d8804c4d5170001208003d10135e4804204ab38000603bed4006e0a00000022080122b00f414801e080038f7936808014d97e78001c080046948642080d801c5f00072080455500a254804e081833b000ff0803c1a2cc80020027de8004e080050b194fec805a,
  0x1b0c6400220ec41800b618f44c0040084d27f00015c80b0034624021608004d5006910802e08022e5002b8c80129333f000840800e2f0316f8801208018d71393d48008080074f3e74fc80122176f0001e08201fd0000bc803c080114500131c802e080160702ca0080ae0b5aac007a2866d000120805cbf01224480dc02b4f400b41983fc016a02f37803d80802c87000538806a08024430cb9948002073d3000100800067041b508084080263b0f4e48800c080146b0179708032080d7cb0003ec80a60b84a0012c0801a05093a68806008004cf8d43f88018268d28002008008ad00336880ac0fedc0002a19d3340060a9509c00081453cc00060800b93001df0804208003a19fb5dc800c589cac0064020cf4008008008410c1a0c812c0800b5700f80c804e81222800d2db1e64041208001f7128a908206579ba400840225ec0102,
  0x95607300000c80de01eff0000c20f7a8001e0215f400020c48e8008208022db0104ac8026168b380012080139d18a4d4802a0811507001e70808408015050088a8802409f10001720800b8d0706d483fe0800239318820800c062428001808e318001e3b05cc000615ebf0000a01d784001204e078001a2f14f4003c,
]

theorem S0 : RSFrame.seg 52065222000000 52065222997786 0x410400000110500114000114100000414410014410104104000000110414410004514514504554544555510555550514515514515514155555514544555545115555555155555515555155555555545555154555555555555555555555545545555555555555515155555555555555555555555555055555555555115555555545555555555555555155555155554555555515555555555545555515155155555555555555555115555555555555555555555555554555515555555555555454555545555555555155555155515555515555545555555555155555545555555545555555555555555555555555515555155555555555545555155555154555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555155555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065221991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52065222000000 52065223000000 52065222997786 0x410400000110500114000114100000414410014410104104000000110414410004514514504554544555510555550514515514515514155555514544555545115555555155555515555155555555545555154555555555555555555555545545555555555555515155555555555555555555555555055555555555115555555545555555555555555155555155554555555515555555555545555515155155555555555555555115555555555555555555555555554555515555555555555454555545555555555155555155515555515555545555555555155555545555555545555555555555555555555555515555155555555555545555155555154555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555155555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065222 * 1000000 ≤ n → n < 52065223 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065222000000 52065221991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065222 <= b) (hhi : b < 52065223) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065222 52065223 RSData.cov b hb hlo hhi
