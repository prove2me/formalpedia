-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999993
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:04.334225+00:00
-- url     : https://prove2.me/submissions/51a812b3-8374-4309-b738-a6ff58c7b4c0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999993. Every even n in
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
  0x8ed2e800660805d6500052480b402851c00c6080031300db6880100cdff800de381bac001e080236b0929a080085cd6b000640804f6d013758802c08003370083b0801c0801e4f080958801e08bf1f700003c80080f780400c40801fff01cbfc80240891d870000b4807808002e70d686c80f008000ef01539c800e0226d0004c0802fcf0034088050087177f0000288034080894d000f90803c0800029637a888008043378019e7d14040186080003d16d38080fa080035900492c82607dc11401567b2920002808005652e28d0802c1bc278000c080208909eb608030080004303dd008036211ce4002808004eb0121a4801e08030d1000c78801297154400080805f5d007cac80100800fef0219cc80126edc900002d285f4000408000b308000e30fe73d00ae6e54e80032080038f00c26c8010080006708000ef041215001e0801c73002d48802c06b650002e0816b170005c4814003581c15de,
  0x80019108001f704cf7500aa08001a51cde10800a18c5c4002407f7c4009802036c00a20c316000d001bb400092080024b0376c48270c44b0c036c06aae4005a0802597014ef080340800a39628e78802a76a8ec0042c34e900056160d4400240848d8500035c800401e71400120800c830033f08012080f8dd000564803c3022bc00501555040034080f319001f14801aa4edf8001608025f700693c80fe076a50011e07a3dc003c1b8e74009e08002870382a08004080dded00112880441e0b90001e0e329c007003b1e400022cbd9000180804cf10005808088080008b01c5908062adc81c005201a80800e46b46c0001e080013d01ce3c87320800b2d0037e0805620edec000c083f9590000a4801601dfd00024081112b000168805a08005c93be94480020800fad07d81080060828c4001e08000f1058da88018,
  0x805f650030d8803c08001df080040900a7110078080006108000e90f3781006e080430f008d9480520800971026700809e66b7d4013203e42001de31e594019208002d7a3fc8081d0046c60002e081494b00015c801a0808341000af080480800463140ec0800a1d76cc00e64525a0003a04ab1400e00ecc8c00580fb31c000808005ab9c898480a0081180d000384801e08007550069f080c6080118d38fcc4800c08043e1002364803e080050b00ac908006ae08d400660800d8b04fe98800489bfb00422404bfc0024a6b7cc00161a7e58002a08002bd1b0c6c805013327c001e0a6e93900000883e40802cdb00134080060e9adc003c086349100002c801c1ba02c00782096c401100d70740004080ec1b002664804a08009f583ba78803a71c49c00120800ffb026c40801808001af249e70804408005810706488076179bec01500800265039f3c803808e8640004,
  0x15a674003c0800fa75548d4804208003a101cf38806208001df05b424804e08017c9073988813608004274da4a48012c991c800a2080201116a10c81b0080329907ac64839008000c108000ef8163e5009e082e6cf0000b8800c0637f000288c40c000e00800083055880800a080755f0004bc803e08085510082f0802a8727a40052080032bc8fbf8c0560480940016078a2000660800af17ef08480542143d4003e041230001c0c9d08008401ac7000620800c89015e9c802801b57c01c8080064100324c81ca0800061033488800a264f3c000808003d70072c4805a025c60004e0b2e2c0432080085f783da0817803d290002408190d3000108800e0802be701acbc8004080040f059b4480300800a7500db248054137c1c00c608024f5028ad080980907887000040801c0809737003ac8801a08012bf0ea0ac809a05a120002608009ad00292c802a055a800048ce0a100004,
  0x80722f003bdc81b80800cbb053864804018c7ec00085f5c94002a0800f95181a3080d001d5b0007a08007270fb9ec8178077cc403123c4de801d408001dfc6504080080803a310021708004076878001a0dda7c003c080013324a1e480dc080020b1865dc80203d40bc0042080021d016c00800a083eb2100006c8050080cd3d000c7c8006081a0a10005c08010080c313000d20803008196610000c0805c2523f800ca0847ef1000084816a0802acd02c12080100801d1b08c2808026080da0b0003ec80160e2d880014086390d0000a081900792c0015231f49c02c8080307d00549c813471c73400ae0a5958005808000ad01d808800c08041ef0009008048030e7000ec081b9a70002a88070080f233000378803e12e75c00182516a401a8082727500009c8032570298000608030d104ed64803410dcf4004e08006f701a358802a080095553c7e4800e092cda30000388022,
  0x1af7c00800804dc9000ff480be08018d9002ad8804a41d46400dc047b8c0102080006705f2f881980806fbb000d6880fc080008b01b30081740800959004a5882d22ea80c000a080b9ef0044a08036084b04d0000fc804a01ee20002a0891640006023f00001e02c86c014e255d08005001e7e8006c678170001c081fdf9000f78802c05a260001e06383c004e08016d304c318806c084a94b000050801e21893c00300747040016cea88800c616230c003e0802831066260803c0454e8000a08029470058d4806e0803d37002eb8816c080006507aca080ec0801e710011088028025878000e203e6c01c0067224008c034fc4006410b5f4000c080005307548c8018080013703104480200808ad100350c814408040db0005a4803c08051a30004ac803c02d1e400220801d630012a8802001d3f8002208021730075fc8108,
  0x80587b0009b4800203df30018a47a1ec0050cc3acc00f008044fb000af482040832c890000f481fc16a1b4016404adf400600800ddb004fdc800a616ec0003c080152b0036a8801808004bd030d98809208012b50010c48030080298307d14c804c0803dab0086048042080008905b8188012080bc23000cb4805c08012b3322ec48028086a5cd000024803c08042050254dc80684f572400280a2e640006652878005a08062210004d4806008301fd0004ec805001bcc4023ec0367800f0031488010a18fd94027a1cbb70009e036d9c000608121b7002fd8803c0803b9b0006b0802e67fa1c000815e86c00100800a990058bc8054648fe400e412062400200800e5700263c8100080835300aee4800c0800047080006d09e28d00e60802911011f30811a052de400121c7938001c0802a830006c0801e0803a270203c480020800089040880801c0800871564228802a,
  0x800db7004260805a08031f70004a4806e278f90001008000890f1230802ca50d1800420801f3904e2e4800a3e03400018d3101000023741640126080385300e14080f48210e80464080121f03c1308006080058f10a9fc807c08004c10acf2c80020821eab0000e8806c0ad0b000340f0b58000608000e501ea148072104bf8011408003010112b082840801fe7000f38800a2ef31400080801d630ae89c804237b88000284dea10001e080008308001f7022cbd005008006170a0f84800c08007c301624c804808f5f4004c0802395000f248024083e84f0005ac801a080035b08003730076e9004008110810002e8805002502800180cad1800e8113e3801ac0904b15000020807891e350004611f124007e08016190a9bd8806e081eaf70002a480068695c0008403e948014208001af03e3c480420817e390000f0802a081430b00018c8030080467f02a6fc8068080103901bb74801c,
  0x9f4d83000018803e78e7f40030a35dfc0070080563900173480f808004fd7c682c849e22d17000763a107c0168ad627402520801979087090800647655c001a08047170006708004510ca80020080169f0034a8800aa48134001e05aca8008602d2ec004008048a1000804810a08001070643b880460802c59017ae4800866de34004c08008ef108054800c08002f920eaf48020080038f020b4c80343bf784003c235fd400b00800115123a7c80725729d8003609a4ec010808006adcc1a0c81e008055c901006c851a0c8c2800743f155000060800bcf6577dc801c080016701ed14801a0ee9d8004c2e194000c0042b4000de057eac007208002bd08002d700dc21005008b2037000080800408001198619a8800c080020b2b4d6080500802a730005c080220800377007014800e080d7a100626080420635440016080009d1383f080780800bf56813c08030,
  0x80279b000a1480e00811b31000394800a029868000e08339e300005c8028082c4370000548068a7a6f4000c080033bcf33c480d2080035f008fb080940803e81017b9880140ac2a0001c64c0f8001e080034708003f10079a5004439d45400ae101608000a12bb74003008013f302b9bc8002080079f03d0f08028109ec0004e080398302001c801231278000fe080065300b51c8010617f7c002a081db1f00069080aa41c06c0058084ed8700006c800c0802881002b5c8036896808001aa4036c004608000b3605298812c08000c10130b0840abc5c6c00a62d069001e001ca7001c40803e0503db98803c080cc61001f108010044e50000e03cfec002802aec4006c08002e308936480480802353000cb4804802e29c000e020c9000100a01100056080946700c0448052080115f000e40804408037a9004fd88012084996100031c802a0a24400094,
  0x8001b10890dc8006080151f00ff308014033d58000601ddec005e08001c10bade0800c080010f0ed0a88036080657d000f9c816e080092f00f00080020812bbd00055c802e08003d1008820800211f2c4001c0fc75c005045bcd400cc0808fc90095d48240d1ebdc010e09365000be020f3400240800c25505efc801e0800469008370805408010a300dff8807808006cd018fa8823c0812fb300028080fa080958f0002948002070ec80048080010d0a31788144080b70d000350807c084b5c90000a880aa0804223001754803a08011a1000ff08086b457640028155f4c009c03b664005a08009d969fe888002044edc0028089ea4100002480080807e2f0080fc801608016b515f5888008080071f023c088028cd77d800aa0803fe900373c8018080226301259c8010080a0bd002f1c80f0080038b21933c828a08000a7039620830a04218c00060800f4d0069c0816413841800ac0800259124f208012,
  0xa38c40324080038f00d0f4804c051e04004e080e73d0003d8801203951c0002da86c0001e21507400940d3fa4003017a3fc00560800199016bb0803008000df0800449012951006a0819e0d0006b480ba0802831012ee880080e60f80030190258004008005bf0d6698800608000bf1899e4802a08b0c8002a086b78b0000848062aeb9c0044408001b707b93881f00219a8004808004b1005f88800c15af50003608009358e0bcc800608a3e89000018804e0801afb0054fc803829128c001e30dcd00072083c41300049482e2080028d08003370207890028070c38003e0818749001ec48006128b10004c0800b6f0027a880260801b05001904800605d38000341a84e8000c08c100003c080c3070009a880120902b7100003c806c456e64010a08003f532dab8835208000e308d69c801e080bdbb0001f88030081198900172880089230d8010606f2f401e0,
  0x80ae8b003edc81b82a940c00de080296f048a30800a088fbc700003c800c08005270046bc802608019811ccf28801c10aee000180bd0900078080c56f006fc080307607a0002608020fb003dfc805a080064900e320814e0807cc013808009231c9974809c1f110c040a075b380022151efc000ccadc1c006e785b9000120e2e34002a03f598002208009d9031f8c803c7522ec005410c704000ec45868010c0837c000b60804f070079c4804e0801b470096c881600800335027be8805002333800120800161205a6c80b208021f1047970800202b37c003a08021c7113e98801e0800959b55a4480fc080010d520a1c80320800a930062c08016080d8fb004adc8002229db000ba02194400ae080f359000bc0817808000f1147b70828a08006c50036c480be6048c0005a08001e702063480540843c63000114804a7b653000063a697c00f0,
  0x8004eb0066b48038080d24700071c80a010f3ec00180833c0b00045c80360805ed90048d8803c02c850007a080089b001e14801240515801aa069994000604f718007808042190004d8800401c8c000302018a0001201ad240032081e1f100048880a2a4d7dc01001bc60c01d60802a250040a8827603d46c02a0080142f0015a480040800a3d0fc98480560801ce1030728800a08cfd4900003c802a0800107052e60800c080a153001668801408051b90123a0800a08c0e4d00009c8024080026b0532148084080585b00093c80065cdbd0001a0805eb7000944803a0812f830017b881204a01780032080473903daa48052084898f000480801a9d64a402040820c1b000214817a080a373005ef0802808000250800239852601035005492000dea179dc001004452c000e0b49ceb0000088058086876b000078807208002930140f480067d1e280048045f18004e0813cc900120c8030,
  0x8001a508001cd00a525002a0a8318003c08005cf01f1d0803e49abcc00e2080062f0ba03084b60808c8900744c8044057c340046271cb0001e0800419073c5c803015b364000c080415901b3e480b008023a700117480180d741c0030377c24003cbdb21c0106080110b3425b882c4096f000036748b0c000e0801633076ce8800c080e639000320801209da1400060800683005e30802408008f9004948801e01deac001c3b934c00186345e4000208024f5030740801c08021dd009108802008004ff048c0880240803a6d032780802a08cef404ae08003d1b5dd30823a080040752af9480260eef10005a81bd7c001e09bbbed000020802215eae4000c992b8c00322bfee0009c0801ab901d128803630c91c033a15dd58000e0802d43000ea4801c1f173c003e6d67780064b6fd90000e0801fe10c47bc800c080a03900035c8004,
  0x84690700021c805c08097b700857c80521be4d800080b87c8001008004b1014f88800c0c5760002608010b10022e4805201a4f000360c99e4001279ede000420385d400140fee04002edcbd6800a40800a851cf0d080400865de300003080660bcd0c000e0800ffd00a678802808010c9003be880aa05a254005208216b90005a080b60824b0f00014c806a02c16000ea080045500852c840e020a30030e0805683008d14802e0aab98000c080022311f76080b608095b100aff4800c01cc4c007801e61400461b46200032081afa500121c801e080007f301f008040545e800006082e30f00014480120ae45000b00803ca700ef3080b40807beb0013288018081034f000568803a04950c002a0805d9500459080d8ba3660001a0865cfb00013c800608002d7da9c60801819e910006008004a949b1f08016081d9ab0000e4800c8040fc0018,
  0x35e900002e0816f9300009c8020080128f0a4eac80ae026698006a080059301ea8c80120bccd000240800623002e38803804a3f80004767bb0000e7cdaf4001608007cf00df98803e08004491172b48114080da7b0001fc8126706448003057fe6805641f8830008402c6f80070080a993000a68801808022db0061c8804a2378440064019efc007e024d80003608000e5026ed48048080588d0048fc800842695c0070080158f004c7480a8080163302ef14800c4f821c001a080491f02fd28808e08001750800649018e1d0074085721d00004481603a203c00687e073c00068f964800120800fa717e8a480282086bc0002283160008208041bf0005648030080259702e5fc80a20801499003d68801405c17000e40801f990009b880de08659c056407a7ec004808010fd12fa5480100b3a84000c081937b00120c800e01bd60002e,
  0x1cc8500078080335b060b20803a2a1c8c0018080096b0197f4803803d43c001221fa2800460821df30000fc800606b25000504c979000460be6d400ec08036e9061fe481de0208b0015e08000c10567bc80520801b6b02f2b0817a3e9de4001808605e10001bc804e080179f0110d0802c08184c9000158805a5f4014001e08036b9004168801c08000e308000ef0178b1001208000c1036eac813a08027af00545880060821ad5000974803c0801f7b02cc2c804e0802c930431d8803c04888000288bf410001a03e2fc002e08017770c7920802c08390d9000128811e0227f4013a080015105f5d881e608001cf019ce483d69c0ba0006c08000e508000ef07ac89001201b0b4000e080cce9001aa8803a08005810ece8c802a080817f005ac0800808032e90088908036085e94b0001c480dc3885e400d810000b326cd0c804a082d80b000058801808031a90038f880480804bb500129880280801645007b48805c,
  0x4995000840801343001278803204c28c0276080b6ef001618801005af7800660800f5b0aacdc804e0804a450013b080120802ccf00053480060819ad50000c0802402d6180008493a98002e1a5d64006008100e10001a4800c0810e47000b34802a08195130011a080122f3afc0042081120d00310880480800e5700106882c00802a6500e4b88102081088b00016480a80a24351000014805a08010c90046a0801c8861580024039a20003c0800f590011b8805408002b328b000801e080040f03534c80180211a4003808022b7072784802208002bd005760808a292fd400f008009ef02afe480cc02778c024008025e1009894803e2ea1e800581d3148005c01f670000a080013942e724802608000f10800595015b31003008024c501349080d60803901004ecc817a0812ac7001d1082b2080004708001c105d625000e05f6500012838d540012080018d1506088030080015b080024101379900060b182c00c6,
  0x80036d041c6480061e984000300256e0003803c1d00054193238000c3b4950000a0821c8300090c80381291840016080064d08c580807a0800fb51b5d94801c0e7ec4001a08002ef0b2220801e080759100032c807c08353e300009c805a06c34802b40800bc39bbf70804e073e940232082b26b000210806062115000140816171002a088016080025108006d90060e5009208008710a75e8803c02f32001f008002091140c080d8080011b1c287080440804bdf0026088064024840000201e974007008145d900063c801e314820001a1f1efc007c59082c003e12963800760802ecd005acc8020080148d03901480360800ed1007ca08046642294003e08039410004d882d0346778001e67640c017a3975b8006647773c001c2bcecc001a080380b000850805e26a92400fe080dc39002588803a08043f90101948002080625f025ba08028,
  0x7f57d402c008345a7000074800c080387d00edac80040800f4d64ef6c803e0805189007f58801e080a0610001cc80de08002235106e080a8093490000a08003b9012a5c80080805179000364804613c260002c080574d000f08801602e8b4003c11307c00a823e32c00c00801e1700204c80561ab918023e4a72f401e80800b9b002b3c81c00802a9d004ac4800e08005c907a7408054080230b00554880d2da204c009659bd0800400801f0101b5b8806008008f92694d880c80ae99930000088028080037731fed880ae0800dd509fb34806e054eb0001e0800611229024801607e738001208044bd000e04802a080074f004410801409f9bb9000008809a8436fc00a401d60c001c02286c0116085d3a30001d8800a08030b90652a4802c08030a3001cf480e40800233007c4c805a080115f000e6083ac05728800300803d73000918800c08084470002d0805008007e1d6781080761afa3c03fc,
  0x112cb0001e08182b10004d48008d60264007008193df0001448008063bfc001223f7d0007605052c000c080366b000b7c8090082d7310007ec800608000ad080030101f4a100500c7d80031008001250df1a080620519c4053a08002b300822880289816d8001225eb7c001a08008c3d09780801c080175d001998801a080ee810069d4802208182ed000210804208001f76b23a480660800869007f80802c0a6740f000008805e0a4f85900000c80420805117015378801403974000400808f3f0087c080140801c8b000db88028659bf8002ab2fa340012080021d0bf730800e0ebeac000c08010af01790c809a023ec8004808017090046c88008080046300677880180800061080042704d339005a08082f9009d8480b20357000054c4e9a80008dab8e80016080064d069984803808000bf08000ef371aa5005a08018b3009ad880f408017bf01ef90811c0811cb3000548818a0aec3c011608080c9000fc880b2,
  0x1789a40056072eb0003008553730000b081960e493c03660884935000108800208027170031c480ae0a0da8001c02f1000012082b0e100012c804a080ac930001888058049b78005c081ccd90002e0801c0801eef024c788008024bf8002a0803ba7004e64801208000a7080015b0ea2e10018037bd0004e080dc7b00047c80280453fc00480ed4bc001a080bae300014080122042e4001060cc24007808125030044c480060802dc7004b00802c08001af1153d881f22ec21c026a41ab90000c53b108008a08049e100067c807208000c708000d304582104c2028ed400300800ec300107c801608005f300b9108006080074f0026dc80242081940060080009708a8048032080002f080040f06e1b900340510f00020080926b0023b08058080d973001b0080302c646000180b4bd000140846219000478810808038dd0017088004080144d001830801208001919f117c805a0eef980054,
  0x26c700007e4f8c54002a384a500036080281f000aa480f62923680008080774b0146c88006167f840064080013700c00c80060505c800085172e8002204bd74002a020dc00068027430000c2fba98000408061390214b0803208034ff008c5480d0080153707eb4c803804855c0064080003b080008907fe8500d408002f5038374803a080095900187880aa0809f6100076480ca0825f0003e080455300212c81c8080a42700052c840c0c49a4001a2cb898000a08002831aa93c805c01f18c009622dcc0001c08003a961c30880180803edb000768801802c778007408001c122d2408030080029300e4a08082080044339d05c80260800acf004f10814202229c002408002f500690c800c08001cf9ec49c800cd6f56c01520da6b00018080003d0dd440800608000bf080030101c28d00284b16bc000c10bf24006c73bc8400f0080029314c88c833c,
  0x803ea100079880180800ffb2fb578802a316cd4007408000b508002b3013e5d00466e8e30001808008f90f102080500800b65b380c0801c0803aeb0072a8807e04bad4007444f99c00220800e9b00486080a20800035066a4480120808e51004d2880720b9b8c004201cbf0006e5bdd7c03de08327dd00005881ec0800c8900d2a0802a137fe40010080cf400480266c4000c08002e3016b3c8012080080f8041208032080017f0988dc80221b3cd800600800a8b2ebdc88066023814003e080079f0b43108004080121d1c6248802a0809fc100030c8012b652300006049974004e0801b6501db688030aaa258000ea976a4002208e4493000018801e0d1e74001a690bf8006c08ab0002fa192a340036080f8ef000760801008094b500048080060800d2d00e13c808a50bb60010408000952b2c98811e02307c03bc08003b9014bf480480fa97c000a,
  0x2ee10001e02b8c400240800185080026b084d95000608070ab000fa08034bf6598003808268610001888048095ef35000028801657d98c001e084cd1b00003080b40807e55001188809e08c62b700008c80640800c5b11dce4801808046810003cc80920800e21003d9080160ab9f1900000c800808007cd09662c803602d5f8003a08010a500161480780804bdf000e1c80620800cf7805840802a02983c00600811bfd00028c80060801b730138a0809c0800427004268807c0800a4901bc30802c08012bf008a5880d80dd07800580fcd38014c080179f0027e0826a080035fbcdfbc83a805e4bc001e0800c2f2df1c0801e05e1e4003c0879db700014c80040800035080004f0569c5003c080ed6b00207c803e08098cf003cb08028334ec0000602835c009608020ab007c3881760b87ec300000480782b8e2c005808008158d984c801208004bd01b648801849f578003008002dd39ff188042080125f004644800208045bb005b40801c,
  0x8000fb08001df14ec1100360811117001bdc800605c428006a026d0c010208005d508a720805608066e30014fc800a080010f0239a080ce0823e990000bc800401bdec00d2d0e7c80096081580f000fe4800e7faa50049e3702c4000408007f702403c800c08003fd08855480320806e9500b950801602b08c00080800aab002a1c80286c2c940020080421f0037948042080041b24eec0817403d10800a89250d8002a13f09c02ac06fa9c00180f40cc002a974cf8006603b824003007b64c0004049e3c000608003e50443b8801808081df0051a8806c080276d000ed0800809d58000280801f4b000c30814a0804a5d00639c805408009e3001cec804a08006ad1f5ee0804606df2c000c080002b10000a716dc1d006c080134900ad1c80b6080a931000488802a0bfeec90000048094076c14024c0877c2d00009c847a0800259172710804a08016a9001c7c8054089257500002c8042,
  0x6525e4002a08056e7000438800e0b5ea40022080e3c90045a8802003ced800180800c31004388808a425bcc0048181a2400240e1ab400340a5dec006c0813b6b00300c800c0800b2307c76480aa08256f9000110829295694c022408011c3000e44801e08004250037a8802208006230036b4803002b6ec006c08006410027b48426047f4000860802029000a5480225503b0000c04b708002c07ac00003a04c83c006e039430000c0818697000b488022155bec00b6102db8001208001e700cc14802e08013370010c88026302c74006c080cabb00044c80188a79fc005808008590adc04803c03d14c00780804faf0278f482d0080013308001f302979d002008000ad02a794804e08009e302ba8080281aedd0003282e94c004254627800040805d6d00b640801424dce80048080098f002c18809608004cf01c83480120804c330049188024,
  0x813b8f002ccc800c02d1c400c60801fff000a18808a079a54000404beac0152083afeb000148813c0800be11cdac0803819a9f000600805e270127f0802208002ef0b1d5c80561412200046080279d001464803e08059ff001318808a081144900229c8082237a8000120800a3d05741480f00ca4dc00180804b6d0009b4806e08c94a900007080c008021fb1364f0825208001a3009e24800a09ef88003c0afbc0004808022e5000ff08018080001308000c53cc901003807cd30003c10da38007208c3cc0004082250500057c806808015671dd0d48034cd7b1400120800959047cd080424b278400b40803db500291c80180f8c4c004467dbe40052293dd80038028da80240b23ac80256083a1ad00039c802a08095090004988074061d50008401e4780184b7462001920acc5c00440814e9d00094c814882200c000e080fe090018e8802e,
  0x80006b04737c841a08fc20500001880d8080062b0226c880180e1378001a0864897000064801c74b89c000e1714900060080221b00d09080420ea5540022106f98001408005650570a080347acda8001408010e7356470812408019a301a6e88104b9df40002acfe47c0072080006b08000837aa029009c0800c910021508004082529b000198803808466670004e8804e04120400a89d83d4001c080025f07e2f4800c3bd60c002a5051e800240d3380003e0801433034c4c800408015bb024cb480240802d07000c6c802608016eb000e0883b8080fe270008e882fa0591cc00740800e2101d1f48060042a84008a123958009c0801d2315aa30804c08007d36e263880142723500054080f67900158880640dc56000660800b5d02d12c805408000832cde1c804e2e2b70001208000d301e2948050080a6e7000bcc80722e5a8800220ff594003c0962cfb00000c8068,
  0x5f5bd000240809b1d0029d8831c18d8f0001e08000d308001c11a250d000c03af8c00066c0990007e0c2cac0080138be40094080162510a61c83903d229401b60800061330cc080a4636458003c03530000720804bf7014c0c803c4a45cc0090030f04001e0808405000458801008004d508dbb8801808007c30159d8801a0572bc002e08003a9715cf880260806e810007ac8016920d90004e080260501db7480420802add0113708374d427f8036c4416100028080024b011f40802a629814009822e1040046134f1000086ae32000340c4bd800440800ddb0ce9f0811808000131fe78080de080074502cf1c80b6238718000a0800cb530ec7c801a045d3000126a0afc000a08331b5000048801402e0d000160803d370066e4804822c0d40116080017f47628880120800d8500465480ca1ef2d0004408005b32500e8820e,
  0xbdbcec005a01be9802a403a950008c0827d25000238801c0e3700002a0800071047a3c80240805a01014424802008019a9009904806c08008cb01061c80405aea0c03321530980042cd1c24007c0802c7700cd5c80268a3d600054081c8350012288010080038b029928809603924c000813ab7c0016740c7000480800af3021d20803808029a1001c30808e080036d06345c814009112c00363ebaa80004080008306f2a080420807a15002ba4801a08016690138f8801258c07c007c080038f0047dc82f40e373c000c080268f002094803608001510ea2a080500800923045f80816c0eb8a80284035d200058080003d541f5080088b81a0003408001010151f8809808061e1010268800c08000f1080012502ed910024658df8007208003fb00608c807e08001a502d8488004080122b00c6008074666188000404b1b0008c074e48000a2d3f24004a,
  0x9bf8c50000088046230db4001e6216300060080002b08001e706e91100aa0801ae30058fc801c08012cd16532480840806fbb0005dc80660809ca300c3308012080205f0afd34807a0801feb024c58824601b8fc004c7e9f3c000804ab04005e0804787038958800608018c704184480025c19f8007602e3d40060095b2c00061c00200014080276d002af8801c08003375514c0801aa5e084003a080722f00ad888060bbf398019409dd7bd00001080f62dc95c008401eab400a243c29800ac055c200030080013d0165c0800c0800a9f0be068803c08019db0c2730802408002652daa28808c147ad002ac080111500dfd8809a0800757209f3481fa099bb47000010801c0800c0b006618803003aea8003209af01b00001480a008006530322bc8050080080508cec4803c02bcb400164de470001a2fb6b4001031c38c0036080244d0651f0800e3542fc0114,
  0x8008cb0126708004032f88001e080224f002dcc805434e1d40024080210d04f8cc802a0a02a80096c674c400900800287c73e0c805a01f038001408000e94d3260804e373604026208032b7002f40821208034570007dc811e086c977000060800c08306b3000168802a838b6c0038702a3c00900c7c94003408aa8bd00009c8008080169703aa9c80420800e2f0035f8807e080207700290c8082d721b80006080567501e30c806c087489d00014482a205f440001c142ff80014080163d000aa08016040f2c006008031d5009e4c801a08018b3000940812a7c38e40038080037140e97481ce08000593d21608382556e9c002c2a6fbc001c0800b23023154801e035f70002a08234430000e480080802ea5000604801e08000c506b3f08058080076d1dba4080c008016eb2aef4080da095266900002c818007b16400240865b4006429b46400720805cf90022c88020,
  0xbaac3c00a008028bd00107480080800d8723eccc8066080760f004aa8801cc7ddf000024631bc000a07cb480044081098b000230800a080007f41cdb480842a794400240db1ec00020815f530011a88016080abbb006984801a083c81500027880481da21800129b005c000a080105155290080361af93400de2a50880074080032b0516d08046081b1630000b4802a03d8300042080d0c10063b4808c08011a138c9ec80460f24d8016e08057890040d4806e0235900058080249b000d808026080006118748c84b43f66cc00181668fc00067c491000300886e850000308012080005902b9448044080368b000e14800c08018c1165814801804771c008a080298f0019888064023e20005a0800c2501eabc80060cc720002c30809800f608012470f0c1482ca080040f1bfe78801e0802b13008744800a08ad62d000018800c335a6000560800ae50048948072,
  0x8029f3001a808046080086908757c800e172d780040751ff8003208101f90030ec80be1d4d98001e080068505610c807e08003df8786408072080426101edec807e0803d1900246080960858fff0002f480380926d4b00001c804c0802af1000744806e08003d7331df0802802b200004e080ac3700428480029b9ce0001c08001fd0800463015c19012c04bed0027c1acd7800560801e2500bc84802a0887865000068804c0663c0000cb2e7380026080c0b30004dc80b40802acd002ee480b805daec007e0800d85007b7882fc0526f0000a0800aa903842480380a1764006a089053900004880142c351000c4b82b5800260ee024006608011470e515080660809f3700121c802a4cc2d0000408006a1005da88056081653d0002fc801c08012291b2ebc807461235c006a0234480032080229f02890481ae088aa870000a8831a0806fa30002a4802208000e308008830156f103a42877280012,
  0x58b88008a92c0b4004208015c50697f080ee08021c7007c14805a0a00e00012081ddd300012c8050080183b00e27c805a9aa03802d0080179f0015b88012080017f0800617010895008e0804c7f003f4880360216840012157518001403509000c4cdc548005408493010000608330080080504cc8080ec08368f900008880b80946f8004a757ef4002a0800abdb8f6d080be0209340030080701f011de481d601b3b8003c0802c2300259080ba0229cc004c0e8cbc004a0aead00088909ae00024080064912bda880200d05b8001c0804429032460806c393cd8000611f664018c089ded900003c80ea0806ef300a8f08006af5744001402d104006c3bf554000c06c214000c0801a69002234802e0803325001b18800e11012c06b8080397d0028a48026080632f00a1e0801e9d1b9c001c08019510029dc80500802467003c1c8006,
  0x8017ff000ba081bea0a26c0034080681100041480ec0ba368b00000481c8083457f0000ac8274080d82b00129c80747564b40004059724005c0a499c002259f94000200800251014c8080e4080072700c48880280802d61000c48806008010a53c9bb8800e08001f343b2248022a3546800086ac3b80028080243d0043088044021a60002a219cec015427fbdc00fe0801279000e188036083ebd50000c48028601104003c16b39c0002d1191000180800bb7105a00804c0800347038478803009d728f00001880b403a86002461000029063d4480ea080e77f000540816238e164023a080e41700352880ae080ef4d0008c48014086d0400120c6b60003c0800ad900174880301e9b9800d208000e304415c80ba034eb0002e66b21400360800f074efc48801408000b50c08808006630b140036020f680018176488000a081a8f900015c803e,
  0x84189700029c820409d6fc009a3fe8b000bc08000952d456880664820fc00401bbf9400180f114c001e0d0e0000388b04f00028080004303924080a4148198001c05e740004e01aed400060808f15000678804e080514900c92480ce198560000408016f9116748800208035dd002bb4803608071cb0164c880a6064cec00060801c99017f7080680800af3024ec08004080049d01cd58806819775800a2309de401da08077a700f770829e1f185c023007b0140100080b37d002cf480146d08a4000a046278001201eedc0020084154300025c80ba01cfc0001808000e92f533080106e1090011a0dd4cc0060024b7c00380802867000dcc816608929f90000c080140801d6900d658802a48dd6c007c0a5189700000c80320803ff10005a88028081978001808501eb0000d8801e080128f01356c8006040e600060,
  0x3a4b840034080302901968c801408a1ddf00004c8052274fe000180800a6108a0f0801a080472900376c803a080024b1593a880bc08004452ef63082ac080ad5300362881ae080002f08000bf0ff23500c20b5bf1b000008801e0381dc002a080e98300011882564b72fc00189c7e0c003202a038001023f0880036d81adc001e080041900d440807a08002691bc514812003f80c0066087ec310000408064080035f4a8308806211db44001c61e1bc00900e5f14003841b3c4001e080022322489080160801f850023f483a208044db01f44081980800737d9e45080300c6db0003c0800bb7001a28804a0800239016c6c802a080546b03635080be080010f0402b48114080002929d5c4802c080e4a900022c802e77f8f8008002d088001805b0a8003c4055f000c008000ad1df87080367210c400100800185009b34805008019930663748022080038f07fe60849408001a506e3488126,
  0x8000df06a2a080120801c81036e8483060801795034150805a09896c004e01c1e001ba6c6e6400128ab388000627378c003807ea3c00180802e37002524805208003a9005d488080080095f0153e8815608001a3080051700cced03540a2e4400161467a8001867021800140802231001d208016cdd73c001e0818ebd0011588008190aa800220802921034cd480d2037ec000660da6ac00a40803cbf002ffc82f4436b1c001001be7c00bc08004a36205f4801e08287f5000c108036080a0ab00019c804c0c9e340036080179f059400803e0298fc001c08001018fc34c80a8085044900003c82427591d8010009eda8006c080d5b5000ea08024043a8800506ae1780034082317f0000f0801202799c0146593ae000d82705b000640809031001ab882060802ddf0006dc800c083d9990003348040027aa40036080a6df0008288002,
  0x8189cb000a388054080083f5a2130806273b70c0126d5da0001980800b3f628b7084d8081aec10008a08020068c600018047f50000a08108f50013d4800c07f404001408211af000ba4803036bbfc002e0e3be0001a08003b30fc7c4800a0296580072080028112956480a8080da0f005d6c807408000e9020e24802e08003353bc160800e084880b00011c802a0d83b00004020ad800300800cb3004548800c08199bb001650803808003e502cd80816008009f505d3c082d224f5140030086984b00009480521d94780030174d08006c08000c50286e0801208004ff074c7c80c805962c00d6080074f03918080560803aa5000cdc831c273b9400ea168b88003ca62e10003e058ad40012c41fb000ba08004c70040348010082cc150007bc80120805ca7001f3880500a9396f00000880049745b000500803c43005f30807005f0d0003608011f51ecd2c80c2,
  0x8009ef006e308004080fbb1001c08801e0e8e0c003c85a01c00ce08016250029f8801c189060003e13af0c0262bd5b20009c08010e7003e5881160801af3028e448004336144000801f5a4001e08001b737d458800c05b970001c080069d00ab1880bc0595a000c00801a6b049de0803008005c9390e80805e08001df1a05ec81a00800b4703429480100804307000ef480365541a800060800511385e84803208000b30e9ba880780823c110012f8818a08001b10094bc852a080121f0b0db08004080010d04d388800802097800420802d6501101480420450d00004080067f006e888090080015b1cb318802467fce0000e080413b006f8c801e0800529009ed880580809ce9001ba880a40812c2f0004f0808808001f3007bc08036080006d3223448038100018d01ab1c80280ac9a400020800a750088f0801205b5a40046080201105172080aed6ec84000e08000e31d3cc880cc0885915000110804c,
  0x1864140006030840000c080a597001278806065acd8000c0e1690005421526800360801b6500777c80c8229d7400ae0a33f8d00001080c40800a7b0047288104080069d012440800c08001cd063f88808208004ff01dc7c806608008271b2d48803e4dec1c0058080121f0d7e1482f00c3d2cd0000048054254cb400e208177df001ce080b4080017fd96cf8801a0800049080029306b86500ea2d3b90009408052090005e8801e0828cbb000204824e1f68b00016085a99b00009c801e08002bd02b5a880560800059ab6a94806c08086c50008cc806010000a7422114806408001af5dcc24807408bcef7000064803a0739e0000cb76b28003608004e10d71b480680855ca90000ac800c0800a5700256c801655ba3801021eae24049a0c2d7000040814c75001638801e08066e300b604801e0800067080018d063ff1002608060cd000e7480222247c000426b1354000808016150805648060081025900257c801e,
  0x6d04f4001a0803ae10005f880300bd3c8003a3a625400023388700012351a2400400801ba705d774800804141c001e2a16c000063713d400700800ceb0059c4804a08005110031c0802208006ad003a7480242e7664002c0cc4dd1000004802e43740000ba21e4cc006c0801147000cfc805608013270673a8804223422c00221f6740001a5a59ec000c1deaec001203787000040801db711cf2880141663600040080045d2d61e0807a080037301511c8012051f280042100001f5b420c808298d480033e0800e870187ac82f408009710085fc802ab7198800dc08038d70549908014080091d876ef8803a06624c00327d2b70003c0800883003db8819e75d60c0012928a18002831dda800140805fa10002c080880800161048ed08068184ba0001c08000ef08001671bd8490098064d780010080b6570044b88006,
  0x8fa478023408044ad000d10802808000679d4100803608009eb05a5c48014080247d00121c80e20949380042080089b006d2c813208001bb08002e701be41000e494854007c0800301a161cc805a2268780014092ae9b0000108088087d1850000c08078080013703fe708036097af1300000c8002080023b04a1a080480800b7b01f07080460800d210011348012080472900ea608030080061f0888c0816a080003b080d048598bbad0c001413148c00340803cc7019a1c8018080063d2b8f2480320808fc900515880360831d8300046c801c081a17d00030c80260802ae30081b88006080d94001278e9a8005808028db0899b880180800de50785b8800e02846c000617f950009a080792b0047ac824608003470a2990802008002ef619930802e0800cf75d2934800e023768001eb8c06400160800ac10185d08012080096b0097bc8092069298003c0802b4b01967080480800595c4e1408106080a765005a6c85fa0629400042,
  0x83a2bb0000e0809608012710671d4801c0800a131932b4809e0800e17009bc083a20800b5700529c8066080001d0800517118911000a080079f0a170c80ae080147100f54080060805d0500029480840eae64002a0800397080067900715900140757d000b80645c000d40801223005f7880120802c2303fe84807831be54001608106730052f8802a082272d00008480780469a4004ea75b4800e669ee0c000a08001073ef6e88126080a6910002ac80ce24d970026208032a705094c81042df2bc023408002cf0c190c804e080135d120220801208005990228bc800c08005cf00277c8076304968009e3a25cc01c62c39d0003808108050001008082436ddc0042080a5a700b358800e14498c000a21e9e8001e95a59400180b2404001408027af04d59c80be19ee8801ac080023905c8a08096080827b00fc1c8004b66a5400182b620c00ba037f98001a08131290010cc828e,
  0x8001f70384b8818c08000670cad50801808020e70433c0803c080328d0577b8805a080027700c734816e080836f0042b88654080285b005870804006e850007801b36000060800527009984807808003df25f74c80084c8eb40034080997d000474800c0206c40006080631d003ca880147f5020007c05afd8001408001af243dc08010080018d009720805408110b10016388188080121d073fb8801008004b14a90e880501851c8004008011ef02e578800e02d904004608004ff05b9808056080153704b2b4807c08003fd097c2c8032080abdd003d28800a03581400180ac1c400062b0c38000c08002699befb0805408007f703bc2880d804a26800368d90cc00da0800ad9b50cd8820e0800d130286ec82480e2e04000a02d108002a5b9b0c002c0809f8f0022ac801e4ac2d0007c080006508003d708b2a9001408078a10006b080160808281004c7480300a5f6c001a08182a50001d08018,
  0xbf6e000700826a3d000240806c08001393c0a08808c0d5170060a0ac644018c9cd044000e4700d80040080caed000828803e0800b5d00253c801c0800ce50175ec803c080103d1f5aec80440801e4d015d4c80520808c890002708008080037300ad20801608029d500129c80662f16180086085ab3500002c80160802849000a5080320803ebf001d748016081656500066080300806d27001e008020089adc3000040801208105f10020bc800a3addd8002a0800fbb00126c80440e716c015c080521300b134802e08003df01efa8805008032f9002df882ec082559500006084a4080146b23de5880320802e850ad1c4803a8505000048081c703000690800cca4d78008a08015170427d48068167cd4005e01c4880002020d8c00120804c0f022fd080180801b55033920801c0800053057fa8c0720800133010e8480b00a6324001608010c9001728803208069a300e1f4801c08006850070bc803608000fb0168308014,
  0x2e2e4001a08b93ef00009880060801139001ae4800a0800d8b27e08880140389e0002e445a34003c0817a7d0000b48108080bfe10002048032081e515000098812a0804f85005f3480f2827fe0002208009072566a4806008009e38b03a4804a0557d8003c0339d0015a0807aed005e2c81d409c9cdb00000c8006080e07b0034c8806808016f70179788006082ce0f0005d4800604af000040082abe7000180805a081bd1b0008c482fc0839a2d00011c801c081ce1900029480126825780020114478004e08008dd01b62c80900815c73001d2c801235ccf8006c08000e91ea580812607ee84001008002e319dacc8024080160730e37c803608005cb007aa0805c7db5b8000c3f6050001608000290b5dac807408035090219948096080023307ad5080dc08008cb003f48800808004c7291fc8811808002f900b328800208034ff0114a4801217c750000c01b058005a15f28400940dc1ac000e,
  0x8051d3000ed080d802b6e0016408020a1001748801c24be20003e08065c5008d7c80360800e57161218806408002951ad270801a17776c001e08006cd8f200080645e0038007808ffe800305054b8003e042284003c31c25c02be11079802403f7ec80018082f81f000188803a0b0c34000802c57c008e080f11b003b888044331ca0004c3dc758002416134000144c0e28017e08004cd02685c803c0803e23001e6c8012080025908002a501a40100480886bfd00003080260806b2700283c80720d9c4000121a54a4006a1a1588000c3e337000960800107025ddc81707af164036a08000b32ea0708218080c70d0004a0819008023950bbb0080181005300012080004f04185c80020805383000cb8806c080332b0032f0801e08009f72faecc803c397b14004608012470149108032080016f0800241037065004608000e9015360804e0b50740054,
  0x800259007ba0800a097520d00000c8006080005908000830735010032080020bd977a4800c6811fc005a050b3000160800b3f065724803808003fd006e3c802a080f3410036e080165f47bc00d217685001680814237000fc080680805f000ba1a8e04000a61e3480090080a17500064881a6080092500260c801e080051502e7c0806c028e5800060801183000db4800401b5dc004201b2d0001801bde002820800013080017b0d4ea50242080045562c3c8801e08001df0706c4801808012470e811480066ba7a0000c080175d00296880700304c8009808058c100b55881a2080019100bc4c805a492d8002108404e000360804e05000684805a0800fb500edc080782cc0700008039d40002e01c7340048611994006808136ab0002b4802409507400400639e400f80801fd3000764801674ad2001ee7e57640006081262b0001d8806c4477600088,
  0x36fac003c08024f706be248016208c80005c14a698005a1efc74002408003d7089144801e0801a350290b080100800aa9d134f0804435799801f00801273003c4883ea6e2224000e08022750078888030059bd8002a081f60700007c8040080113949c494800c06b1fc00140541b4000a0800841a1bad080444e99f8004c08003d70076b0806ed3ada4001808038e103abf4802e091ea800500ec0f802d044477800ae0809343005d2c804c0bccf4002613b3c800100970f8001a139aa400be47deb800302744b80080080035500f3e881fe247ebc02460800313080043f014511003c02439800ee08207670003fc800c08024b500db3c802441bf440006080385f000ed08072084098500035480421d6fb8016e1accdc023008016091da13c807c72c7ec000e0af1f8001008027ef060708801808011d708f2988074,
  0x491748007e080823f0001d48068080033d0966d4803a0352c80002d05ed4002a080019105a940802808030ef00057080060800e870392c480260796e8005409dc453000010805a083b9050001848052080026b08004490189a901260802b270014c48066080005305f28080b4080047f2edbc8804e080059515fc6c800e0802159101660800a093ddc70000248008080711501b0bc801c080003b2c4abc803e080fe5f0004d8800a0802a6b0079a4802a080690d00432080440972e8003a080050b0c5cdc801e5563080042080048129784c802408005e7059754803e080427d0003e0804603810c01920800517004110804232feec012208001c90593f881c60803dbb00552c81c808007d300fce48108029f64005a05b93800440800a311b104080604af200004c08002ef1321c8801e08000a301634480860808047001960802a080109d00724c80540364c4000a08b9abf00003080ae08003b3005c64807a0801c13073dc0800c0804db30210388042,
  0x80001d080016f0b01c100600b3a00002408029470164b8803e080210d04c24c80060801ff3000c1080a0080263f0534f0805408047a5015138824c155130000e0809b5900087480283eb97400c208023d50863c080ae4f5cac01ce0804e1900d448800a080067949d79c805608001df07dc08802a43ce7404da08009f500490080600803167000dc0800a226a64006610eea000240847ae30000d88048370c08003026b9080036080014b012d7480380800e571118bc8046a0a4c000a20807b010006cc8050080154900dc64803ab6b878002c08018c700533080340b68f8003c08019a90e37f080300801fff001a10804e0f6504002a6be560003808006df07d210800a080077300246c80380805e21000bec812a080f13700157880b008006cd7a20a880d2080154306694c80e80823c830000b4800c13aa54067a0231b8001e5b3e5c0004118824003c2e70dc00068e4a90000c,
  0x183054008608069b50004a080640802cff00c078805c33b260001c083c5db000498802009663930000288030170308001808653270000588058080042d04c608800e1b796c00300bc86c000a026f88007808001070160c8804408003a1041aa0801666acbc001a080050b3efe008010080232702f9a080241be388000e2118ec008a031148004608047dd0047c4800808001619af54c82a008005e7624df4801605c16000180800cb90867f0800c080009702adc8802c7b9c400042080302902bc6480c6080075104313083ba286a6c00160852aff0000308054080385703ae4880ae080102b022ddc801208010bb016698803208165bf00238c805e1ea218002408000a375af8080500800095046d208022031b6c00180802ee704d154807e6708f000a808000d3080031d0250e101c8024150003808017e1032720801e080a5fb00e1d4807e080792b00f0c8803c0800593083770801c0800c31010788803c,
  0xf750800300800e35014a088046d52f3400680802c17002d048028080015133b394802608037d50730a080940801d69197b088050080011b08001e7012719000c08003fd011a8081fe080105104b6a480cc08001fd0e109480400801ac9137ba4802a6fbb98005a080151f008dcc8036235638000e0c944110000048042088754d00014880040b10f000720812f050018848066080283d04b36082401a112003a401f4a80136083219d000054800c080025119e0b4803c08208b7000084800e080012501e440801808147070031f080243387e8002a0800f2500512c803c0803551000974805803ef04005a61a388008c400000284efd8c00a08083b1001f44800c080c2110004ec802604fef8008299c4d40050750994001e080014b115988800405bda0007e08004092c03f4802008005ad0187cc812439a524004405d50c001c0800d0300122481ce0800119080021d0639c1005001aea002fa071cbc0340,
  0x803d790017888032031edc00420800061025ed080c00801357000d70805408182350002988058224808000c024000004e0800cbb00249c803240490000d093cba0017c081b18d000c08806c080164f01079082be0800059385e1482380742bc000608001af5de2f880364e042c0014466a8400c4080f4a900284481040801343027e2c8012080089b016c70812c0f5c4800840607300022080028101056c8084080b4c10002948012081192f000a80800608005a701967480129317d0014c7872b8004c0804451028aa0801401a24800840803eef000670801e0989fc0046ca1aa8001208008a500d2b48078080065b29d3e4859021c814000603c3e800580807d45011d188072080230b0006fc806c18000056e2e9cc02608098c9000790805a05a20c00100a60bc000808373510000d4801c02f2ec000c068c4c001247fec802a608009050a95b4816a,
  0x800265028708800408008ad09fd50801a0808cab006f0480a008006d91c73ac800e0800d850202c08088783b10026c08010c9000d4882b608000df1e5e4480060800cc7043620803e08020a100085480460e491801100820fa50004e8812c1cdde000e40810bf50003b880100814e1b0001088054238830002a08023950007d48018080311905e0bc806e27b6f0000a01c2e4007848d314002a08010a30ddb088044080099b006170801e080139d001c1c804808003d701223c80520800f0704e9608012080020b18fd44805c08030fd00319480be08000e5045228820a080050b20c54486b4145d340008071b7c004c0833aed00006c801408002514f75248004080312d00078c8002074770000a8920ec00026689c80012289e340030232e14000608021dd06474880120813f61001724801c0800359004d94809807d3cc001e12e380003008361150000a080a005bfe0000e22483c0076,
  0x8136f1000d4c80240831193000a0c800c02d94c003008001cd01055c80229b8470006c0800dc900787880680801c270020d8824c0801db30d4b90830408037ab004fc880bc02c630006012d9d00022080042701b1bc804810a6dc005008459c005e0f4d40001494d0c80052080a5a9003cb4801e08002950800683009d09001e03f3cc0054d3a04c01d6a4291801361e618c00060802da1023730802a18822c001208e2d8000808053630054f8803408000e3022740800c0819b6700010880840812a0002602295400060801fff0009f881682397f80040622e7800140cc170001c0245b8005c08061930007a0807808023ad000b5081f00802c6900a3b082b4082c8910002f88028080062b01105880300800ae5016818805a04cf5c00242a4c14000806a24400060764e0000c0809f910012e88016080c2a700141c800808006cd0082dc805a,
  0x80175d1b905480720805cdd000df880f84a9c4800128b660400040801613000c5480120819b970002b8803e01f5dc00462dd920001e04bc24000e080033706ecc8800a08042e3000ccc801401f06c004c0491ac001a080010103a340807608174c500011482cc5324e401ae080003d0485a0846e080045d084b4c803e0ebf28009031c0d8000abca39c006c08341470004a4801a08002d7009338803c01ba7000340800ceb0037c8804408021c100e7a080100824655000540801261458c0014055a0c002a1041a00064797058004471c47000120b926c003644f6c0006408007bb0c03d8801201e84c002a0ed180002c0234f80078092708002e0801af300741c8014a5c5fc002404270c003a0802719001a2880660683940078081244f001a7c80de080003d08002770e9881026a0800607265854805a08000b319ae388002,
  0x81208b000444809e080504701edd0804e0805273015dc48016080135d005598801208036d101179c805408068c50219b480d81ded7c00900d236c01f4023714001c35133c03a408008f50ab4f48024081c38d00044c8016080078d1096b080c817fd20007008038a7006c0080360800043081c0c802008196b7000154805e0800059080014b074c5900ae080900d00048c81f40452b40004080029302ee9c806208031ed006ab880340800125080016104e1e100200806929002de0800a1048a40008080015b0280ac80120816399000118809a0818ad9000f6c8056b9bd38001c0a42800138080018501d5b0802008001cf08003350278f1004e0803f8b00051480be899dd804d084a0e80076a4f57400260e612000360800ce300294480060801d350af388800a1cab2c007404b8bc00240801dc5002a9481fc0804e19000324804a080215b07431880a80947c8003608872090000448036c8ff90000a0800eed0451a48048,
  0x80003d514ba880445e01500012080238f0d70fc8550080003504773c808609fca00006266d3400a201e550004e0800d6902037480340800841081f9c8012050f880054080000b198600802608006fd0059ec80c008001eb012bfc803a0802231004ec0817a08095ad004dc480187591140008231cd400700800029080002f10803d0002080094d1c8a8880302be8d800120800745005654800c091bc400420254c8005488532000782d04700030218450004608058bd0011948026168ae80004080283f01c7d080320a7df40042080036d08645880ca0800a8b14391c812e12f1e8005a081cf690000ec800a0806a3d0007b0801e44ae34002ad5ca8000320800449017fa4831208287fb000c0883cc08003734fdc20802e0802b99014afc802008016191605bc807c0801a03000bac801208001f3080024b0874c9004e509cf400263e08400042330224001e069800000a,
  0x809b3500c824805a081f4dd00049082e81031c00550799b60004808000e3043cb08078081fbeb000960800e032b9c0090080b713005114801e45a4f80016080042700756c8002044ac80052098f9ad00000c800808045c700dfb4801c08aebdb00003c805008168ef000154801c0802bbd04b8c4801a0d1c8000120802c8700082480340808e75000ad48054024714002a08003e5037fc880180818f730015d88072032e2c002a080023b1f1490803c0816763000258802c0807385000d40826846bdb002a005d2d0012e08900c00580802a4f001df4801a4984d0009008001a3841ab0803408001bb7f33c8801a086e303000104808208000fb08002a5066d510018080041b01d28081d48041c80006098fe8700000c80426a7b6800740814a010006e0803a0801d2102496c812804e394008a080405d003788803c8f6cf0008208026b300162c80c0081449d002d8480503a24dc0024082112d0010548016,
  0xcb385c001e0800373009cd880060800f3147d174802a08011ef001c98807a01f27c000c0800af1085d74801c08324d700039c804205d330000e9549ac007602c268001e0354e4005a04477800804295d8009c5167000010468660002c1b92a80010080661d0004388032080017b03c42480480802593001e34802a08001bb0299208184080029593e0e88008848348000a08027d10105cc802008022e509a514806a080064788242085c0080e593000320825c17467800363a19640002089f4fd0000288016080041904b1148038416e0c0004022bfc00027de0d00088080001f080002b0bb081000205edd400820800977001b7880140bf8f0004c0800b51434a788018a37da8006c1d14b0000e0800dcd0013b480121811500046080263f014e5c800212682000120801a3f000f5c80760b2a70003213ecdc000c080a535000d948048,
  0x49bd04002a6cb3000012020c84001c08000b3036bdc8014080098f642a1c80460800ac16f6b7080720800aa904c2cc801e0800d550016b0804212cd5c000e09f914d0000108004c8f268002a08146990003fc800e0a82b59000008811e08538bb00003c85d008000b3021ef48162085dba500019880b606c51400420800f0b5ba4c88028080009d08860880660800a9f006624801a0800175043e98802802254800360584dc0060025d4c0072080060d382d8880120382d4003208003730405b0806c0801529077d3880ae0f9d3c001e0807159012280800c082d1910000e880720801e07001da48042031f00001c080064db1d2d88012080079f985ddc80c0084ea190000cc8008080728f01b1fc80360805e4900bea88036da9a7c000c0db4ac010e080098514f6188018080636701c928803a2f31e401f4080018502df9482e0081910b00045c812e0353e002b64d0cf400266bf728000a,
  0x80033b0f3ed080aa9ab974001e08002b3156580807c0800067029d48805a5f6b14001a0416e000700804fff0033c0800808032cb03d1308154080657100034882240810ae9002d40801030b160030c08001a303b2f882e808286d30006a8802acba44400020802ea50020208030080018d0d0c00803c129058004804b998002e0800a13b0376c8074bce7a4002e035ef8001e080385300308480481ee0f4000cc8f9dc00a4080d2fd0012dc80540800e090a4c14803a0919b0000e080cde50009bc80a6080055d00bec880080dc2c800a20821d91000dac803618ec980532080213509203481ee08000c7394688800401c920002008016c3003e60802e08002331fc7dc8090088fc2700002480260800c2f00210880520d8204004a08014b70059e082760800617014e34800c1788ec000a01d718001806d728004221a49400080800151080016f1406ed000a08003d10c5310800e,
  0x1b8994007808007cd009d2c80b608001c1035638805401b430001808001197c05a0800a0801fb5000e34800608650ab0000c0801a359bfc00be080c8930004b080480800ef922b180805a01d16c00120802a250029b8808a081c9330006e481801765d403000805cc300146482e2080074b00a950800201ae3c00040804c1b000fcc80320635e0001c143e6800121eeed40068080344501dec4807805e0fc003608112b10005188088568fc8004a2d96ac00040997b7300002481a44c6614001449f9cc003008007e1056f5480360335b000900802cb700289080de02a4cc050805c0c4002c0274f4004c0800679609dec80140c266c00180801fff066ab4801001bccc004aa6e328000c05d670000a159c84007224f168003202cfd4000a02a780009008000ef080035f025c210026080097106c76480540800565381844802e,
  0x7ef1c40018080be15004274803c75b254007e08048ef00036880281efdc800260e29e400120839005000668805a0b19a4006602dd78002e0802e39070e3c805004ed34001008032f9007d34809601d1c00006080044500d32c805c17f24c001043bc6c010a717e9800541cdf2002ca0801af310af6c81fc0353f4003208001510eb0f0819e08381cd0000f481120800c8900fab080061a04fc0024080008308000e9022c2d0044052f4c009c08000df023054811801b80400ba086e2250000788008080028105b3e88084049e8000161a6b7400088b56dc002801f98c006208011fb0071f08046d36614008c16b74c0028080044f011f34805008b6cc002430c2cc002208000e508000e920a151015e081edf900022c85e2c2cb70009002263000a272fa9c001e08851050000508022188dfc009e0e7110002e,
  0x902bc005e029f70007824b400003815161000281695c000b00806d0f007c6080cc03533805a0180ff80018028048016808023c9008258812c7b6a700060080041b08005cb0049f1000a0a806c003005717400480840d470001d4801a08001070656f8800ab91b1c000211cc2000460dee640006080183b0013c8802408002339f7d4080720804f67003564807e0800241080024b0129610018080011905df90803608001f7392dcc80260802717018c6880e88df528003c080051500d710806e080472f00179c801c07ad3c00480806b5f0004a48026120340003648340400040800c0b169ac4807e021f30001ad52e4c01484a7b3400669fe34002a00807d9f00798083b41628580026180f14007e04bb30003c295508002201c77c01c87131fc000876ba54003a080085983d600804408001cf0230a88006,
  0x7155c002c04505c007c41073c00606f4c5c00920800fd3002030802819fe6000b603290c01ea08002bd26c52085a208f880300001c80040800e7536e1cc808c021cf40006593fb0000408004fd02c6b8801808010c1001db8806c0800139063ba0806c08bbd83000018801a31ac0c0004080064900e5a4800e0803a6d000a30809c080366d0603b880520800959001e3c803e685e08005a08018d7003c94804803685c00060800907121d0880340801e95000f6080320588140046080029501e99080023ee3cc000a08000a30257e880620809a61009fdc8166088c80f000078809e0802a0100146c85e80804a6b000514803c024f2c01ce08003c7128098801e6a9894000c08001cd0800409014d45001c0801a6b226d1c801e0809c65000de0810e0817a1300240c80260801ff30360388016080033580a75c80301b52ec006c0757a40024080046300537c80140800e7d00130c802408000df11ca4c8018,
  0x80def100010c803008006cd00697c8028051a8c003c0819f5b0018fc80e40857efb0000b481fe0800065080030505b4a10062080fa3f000a3480340801247000dd4800c547e6c002408334f900009c801a08114610001a08060080009735d0e080360cc8ec0012080062b003530802a0848be100019c802e0956a000080820ce1000070801e01c30c00340801d7d00fdd4800e026270001c40f1580014066b3000e204d43c003208007270027988046080018d00c87c80980803a13062da4804e0dde70002a0a3ffc004e51440000d8080534102d49081c8080004f48044082a002a380031208003d715650c8010080010d08002a501b27d0014da42b40010080184d001dc4802a080011b05292080a8080002b053250805408000b5017f288072080f413000ad480063e8218000e18001c00180800c0701132c801c0806bdb000d5c80660235680044080476f0006e08046080028707b69c8068507f340010,
  0x2e52c00180800de5004a14803c08012370279148022021510005c080109d0094e8806604465c00060801b3b03c740801608000ad16f40480f2326ab000123b1ab4004008044f900126c806e07b5500004028518002a0803469000b7c803003a61403e00873d4000c080d2e9000a248058080146b2a44648018080042501074c801e1b0480003008f4511000060800808000ad0cbe30800a4f0d1c015c2a97a402be080002b180858807a080ff1d00145c8042253b7000b441d7a8001e080478701aaec80160804c0f037c80803e0c4b80500000480246ad74c011e08023ef013c80804208006f70148d4800e3318e0006008024af062b60804808022250007908010082350000c03d9c800081f967800220802d07035004802608031db007eb880d62c05bc05f4202c44003ed4a5a8004608216ef000744803e080011908002b3029e61001e0e0b7c000c,
  0x8006f717fa908006081a16500009c80660a0ed8006208001750596a4807208001e70ebf1080e208097c300135c805008010e743f384801e080089b002b1080700800557079b3080620b88a2f000004820491b59c00c408003d70b48ac802c0803d970091e484560805e2701a70880040802cdb0041d080a20800239da8af4801204cc38001e02130c000e085770f0000b0802e0e988c000e080112729c498801c021840002a08011450017648006080042d043020802a088bb5b00003c802a0800907004518804208002b300e1548020081bf2f0006a4801e02267800d20847869000424814a0800f4701ec808226080058f138bac808a080026b0f2a60800e08000b3221414801e0807d330021c880ba080062bb7cdcc807c025524000603d7d00048ceacc0000c20716800028d3244001008001af05ea4c803e07f958021cce0dd003820801da50295a480486b946c00060800083868f50806808035bd02a4a08012,
  0x800c6100510c802c080281f00545c803c080158f02dde4809606a820001208918950000dc80166061b002dc08007c30403c8801a2d841c00c00c2fbc000603305800420800fd301c01c806408006c50051fc807404a72c016c0800b6503d044800608012c127768080480871b00080080091d0019f0803a0805a0101605c8024031b2401b608002d7161c58814608048b9000b8c805a53ec48005a0271c4003608003a10d9e88813e080099b0506a4810c080203301023c800c080002f0719948008080217300218c80060812d2d00052080460801eef0357e480d808021a1027eac814c0da6a4003c080061f009b448046bf68f800a80803c85017598805a0800623002cc480200423bc006408004fd1e01ec81ca0800305030fe8810281baec004c51ecf400a813beac007e027fc0036008001510800209030781002601e9c4003c08001bb008d04800a0956280002080b467004d84800a,
  0x800509d3b55880320618640012050560002a080032b130eac8004080099b00612c804e09f5e80060306618001808010af0118f8801a39f5140010021c840038022c7c02bc08020b10cee1481b2a619d8006a080007169d05c803e01b2c8001c081e9bb0000f0803e08036f700d7d48028080d4dd003dbc817c091b2d100002c801050de64004a082f85d0001e882da0802e7f00068480d80801e0101215c8060080428500720c80140802e030007f4807e2db81000180d6220003a0debc40020423a340022226a88000e08538f10000748066080023b00bb4081ae21e874010a202c90000a082a64003c152bec0054085a4e50002ac80aa080031d02201880785e84a8000a080160f011e5c80783ca8b400542416a4000e080362301b250804e0801fe100303480220800151039690821c233f58008a804204006e033e980196,
  0x28d7600020080374f0006a0809408185e100013880560800ab5012dfc81860297800036080340f00604480c64505d800ca067704000208068ff01d5d0800a08102bf000174806008051df0349a48102429dc800660f4fec0026081ec910002008052592eb4017c080021d007ef482d408090c500cc548072025e48004818f858006c08000e5016830810a080179b2b838c802e056400002a08006f1002bbc8020080f0f70002a480100813447000474802c08040eb003bd480ba0800607538b80811a2b0bd4015a021558006e0801aff024a2480c40800ae70117e48012085d6370000308038080961f0007a0802a0800d810514648030080201b0a3114800450403c002a080020b017df0845206cdcc0072080229f032ea881e408000b31f1dc080200800713115d0080300801dd702fd20800a0800133458304804ab821d800160774b40062080c28f002c6880b213c3ec00a4c6335c015a,
  0x80708d000444803008003710042cc800c01aeec0030080c1c3000564800e23dba800400bde8800028abd44000c2df4dc00942dabcc004408516e300003480400464940032080f02b0000f884120310bc0096b045b8000e01a80c001e174fa0000a0433a40014080028307d39c8018081861f00016c800603ff68002813e7680056bae8dc01f8080252700131c825208020ef074db8804c080004708001330db1810038211870001cabb118000801fce80082168474000ec9acd8006a080a3e7000d5c80025a4b1000460800ad901c4ac805a118170000c0c82c80018190218001e222ad4006e13ea100534087488000a08005030d82348018027e7c003009e709f00000c8024037f44000c0800f7f046014805a080268f051630802a0800529708174803e0818f3b0010c0802408000a7017ae880ac,
  0x8003d700dcd4803c08c634000c049eb400320239c0006c08256310000f8813c0804e1700d0b0803e0800397089fe4810607219800b00802abb00f63881564392d4001611bf50002008007095275d0805408115f9002db88006085d6c004608000f11245908024080007f0fb3888084080055703b460803c08139bd001e48803e036f1400be088b657000030800e080002508000ad82b8a50048095d4dd00001480402f0f4c007482407402bc344acc01ac06d23400a642b7c000120803c4f03c09c8032dbcf08005208002831a13cc808c08011ab000f5c813203513801800800ce5255388818a5bf10400482342f4002035ccfc004c1c3e0c00200800595013664800a080052700ecb8801e080055109d7c4801808017b9053f048026080521b0008b08048080010d011380802e08043bd001dc4800e0800e711f6798824c08007dbd0be90823203ea3c01fe9674700012,
  0x8000890800107067d65004e0802195003f308038080006b0800071174b0100669a85e401862195f80018075268006a1520ac001e080248500c91880500801a690040d8803419fda00186663cb4006208005091b19d0800434f428001408002391d46208088188490030205657c034c38e19400140802ccb02f69c80040801ae301cd4c801e23c65800140d7b60007e1f7b7c004639559800145bbaf0001c7c5e28016a08022f70357348036212918007808d4491000088801608000bf01d6dc802c0808fc900173c803a0800cb90122708008080035b00a28080040807bb3008118801e0603cc0018082850d0002f4801a0810d89002308801c0805b49004da081520805fe30002bc8028080007f07a364817c270b3c024c4b8c74000a08b52a9000018802008001eb156d2880d008006472a592882d6323c04003cc630fc0014082f6350000a4809050941c0004,
  0x8023950013c4801c0800bb700411c805608004c71aba488006080026b03500c800408015bb0a5f54803c158cc4003c0826585000414806834d89c01ec04c1440216080cbe9000ee08006080135704c07c805808016b500bf64805a08009a900b490801a080146f00ef6c800a0801e2502dc18801201c3d4005a3b2dd00008080249b0008c0801c08000bf08001510bc2390006081f7ab00042c8012095605b000018803c098be000661b21cc00080803fcd00e65c804c111aec000e081b6d3001070804c080077302c238800e080052f2d0a9480340801aff175014807802582400a8082c09b00005480065f96b800f208019a9003e6c80cc0802e9d005a9480f4048d4402ae080063d0257a8803001a9f800a67702bc0020a04f9c014e08009056f34e08230dd7440015c03f268000a0800313190d4c80620801e950730f0800412ebc8000e08011ef004d548022080154100190880a8080e8e1002f588036,
  0x8765a10001a4800c17886c000208003470047f8803c0806caf003140803608bad400540afa24001608012bf021d8080382d0370001210000298ee7dc814e080189d002550812e15f26c006a0806965007620802a080018d08001cf04ba750164080d5c7007204804c0a1113900000c805608016d303dcc08022080002b080006d08139d001a0800c95017bd8806c08072cd01109082140801e071a920882660801693000d948010080161306a20c80840a1243b00000c803c08b014002a0919ad7000048805a080a6c9003594800801da6400dc08029030032ac8008080017f11687c805e023f40002c0803373002498802a08089d10003ac801e080009702aff880ea08ccd4005898e50c00260925eaf00002880dc08004bd00d2f0818808c27a7000040800a021ec4008c08141b900050c80240808e5100ae14802a0801ecb005168800403e97000a80800c73023ee0808c0800053037e08852608000b5466194801e0800089080050b05af01002ac3c8040008,
  0x8002f91a0b08802a08059f5009d74803208003a10076a0802a081d87300013c80c408000a30175d48012191760003808000a70bb55080b80804261001800804a0c8e4fb000004809608146b90004408052080032b0800623006e95013a080430f0008d880b408c0c00612575524008808082d50006e4804a08016b50888c8800a08003cb09156c802a080006502b8f0805008019330026908012080082100801480ca080276d00373880363b62a40002080b3c5000f28800a88e6cc00c046b0e4006225283000360803d0300829c80040800463007c5c802aa8c438001208008bd16e684800608289cf0002b8801801bfd8000c083a51d0000f0801e021444004a0c6d60001002f1c000b41f5f18002008011c30124788066080086900909480460a94400078ce5c500072080031d007674852490800c01480aca34005a0801bd915af208012081e4450014dc8080080e005000194800c027fec0028,
  0xae48c001e01e7500008080004703fd4080040893a970000d8804e081085f00015c801403f40400a8080900d000424802a07ca3000be1e063c00200822e370000c4836a214d40025408000c5bc1938827c08048a104a06081720201fc003e08002811afe408010080037101302080420802a010032c4803612b7f0000c08299cf00007880200811395000f08802e08004071952f48006ddd750002c51a9b8002a08001a3020a44801208005cf04f520809aa0743c00800799b4000c08383d5000584801c03d0a4006e080399102a940800c080f941000658806cce4eb000e8311100015008004eb0086a08068382d50001611217c04a60801727002e58823e08005f301df7c800e08000c756908080a808006cd233110801801c00000180cf1f000640996b7f000018800c08010e70026708066080116300207c805608079f700b1388004082050f0014d08024080ea5f0021788048,
  0x804c210008bc8022080089f027c4880141ea4c00046080079d0829bc804a72122001382ad750000a0802eeb001ca48398021e5c00b83c4b24024e0259a0019ed9fb0400100aa0940002023c80001603275400300a512c006202f77001ae2ede8c0002080003d08000fb06f1310016080f6eb00162c8006070bd8007ec3bae400081a102c000a090bb2d000018801a0892b0900002c800a08008f9967dd0803808005091c59408006072a2400660802c35003388803c08002b307e230808e080748d007f8c8024080006b0e3db483843277ec04aa07ce30003807ef4000480803bb9005ad0801c400000360b69880140a6090000c0872de50001d8801608004ff421164806215b9380034025920002c68fd3800547204a000160802947000eac80cc08014bd000f54803e0806187003f20801879151000902fbff00022,
  0x2d8ac006e09698800488b4308003a5538cc003e311108002402df40000a0800b8d038bec800c080156703a41c800c13e66c00aa08000bf104698801004df88000e08003fb1a1a0c801e18d1900078084ff81000040803008013ed1b206080120814be700140c802a1b06e800b408016f9026200800a080028104fac48066080065b0038a081280806c8f000a90806a15429c0006032370000c08007ed0539e880bc0f0320009a02c91c0026031c6002560240cc00aa08021f50092e0804e01b9d400040802777000d4482a84231e400e403235c00360428f800460f432c0072080007f0b8b1881500807267000498801e61a76c006c08073930028bc805a0e0be0000808007cf46bef0801e0800ce3009e0c8036080d643006ea88010080001708002d72dd2790044080021d009c80801e08002410cbfa4800c6f7afc00fa19def80086,
  0x801a2300136480c60731f000300802c9f0009b080b8840cc0006e08020e705f60c80100aed4401ec79239c0002080ceed0007888006081ec43000514803a080060705eff880ba081721b00045c80565adb38001e0811bc3000a3c805e26121000e4097332700001880a8a5304801b28393540006080017f51f068802a03973c0010080745d00a9a480920f9c10036a08002f50110f4800208025070374d880b806de78004a0492d400900817e870000ac81200291bc003608007510237b8806a0cf86400d40800649053f44803c3589f4006a2f3c400014085dcbb0002988016080363500b3c48072256ba8002c0209f0002803f720000c0234d8001801dc8800440802527049a5080a20801a110022dc802e080001f08000256deb1100540803ec3000408803608005c90848ac816e0ea000019e08018d70048fc80ce0840a570001e883160878c9d00015c818c,
  0x800de70057ec81f608004c101ed20805a11063402062b7f600036082b35d0000c480c40333fc003c0a452c004244dc300012101cac0030085d62f000294802c12a6dc012608041f9000638824a13f55400ce08c11b700002880660800e4b0010ac802e0801d1b039ff0802a08002a14962cc802a047a7800b6021e2c0004c05d24003804aa2c0030080033504db3c807608008ad0f8d1880120800edb059fdc808c0806b41000c14833a1a3b3801140801aad019500802a080fe1d003ef4800c080bf390002f48018084a7d900015c80200806f53014564803622ec3800540801445061ed08132067054004015ddf404b608004250800683007ec1001a08029230080fc805e0756300026c5cc0c0012223b20000a0809ef5002b5c801e080013705faf08014080305901650880220fe43c00540822b1100033c801e0804a7d0036c0802a08000ad08000b30369fd000e091ef8d000010805a,
  0x43d3c400fe080082700aa80802408002ab0a00e8808408008f50047908054024e98004c08069b50149108014093f0800a08817d8022a0482140220080296f001d6480542ba2bc0024080103f0131348020080003b0d30f4800c0814261000cdc80fa08013930198a88006095d0e500000c807a08003fb009038801e07eb440028080062307b87c8012080006db6f9e881a6080c99d0008fc82da0aefd8002004ce68001c04cef0002a0804e6700c564804802949c000608008e90e0a6080d402c788004265fdbc002a0800b1502a76080480800f25001c3080a0b09010003c08002870097988030080028d08008150073c900320800047080007f15c995019869d004007c080055100d794806e09961a5000010801c0849933000078804e0804e8b03d9ec800e080d265000fe0803408298cd000198800e94c4bc005207f5a8003e0cc79c00120f156800302d3968001607e5f40080,
  0x800a57003cb080b40947a63000038802e5e0224003e08001fd007f308018080594d001b408094080a28300cac880121e58d400020807a050030b080520828c4b0001ec80260800859005080808e0a368c009c080401b040d94803208043b502e83880120800239104af48018041cb400d803a36c00ca080858700429082001d395000c4080024190fe888092083d4570001ac80760800b11004c9882ea79f4ec002408078590006748018082b3570000a480220803611001f08801e0804a8f014d6c807e0818595002250807a80e06c002201a058002608259ab00007c80645c08a401320dffe0001a0ff9a400280e9604040e2cbf80006c086ac8b00007880141b6e80004e0816ab10000ec807e082422d000598803c080059f0800841002ed1001208192a700041c801c659514003008041770004bc800608002570145f8802c4b53f000420e3d5c006c2323340076080b9a100061880c6,
  0x80006b0368d08026900cec008408251050007948036082784d000d9080220804531022f8c80d208094010010c8801a020d2c00c608001fd3c7a38815c0800679079bd08030081f553000290804201bd24008208004813d7b08809e041a1c00c0063d7c015a080025f08002ab034969006808432070000f8802e0800b9b5e239c8048080009704caac80840803d7b00593480aa356180014a080561700061c813cd43fdc00440802a83001124815608024170035c0803a0800f29059a548006082925500024080120800199042aec806e081040b001dc08148942ff0010e0904a2f00003c801208068b10035d080a4081ce800102325480006569a0c000899f49c002420896c00e8080007108003970f48e5008402f49c0386080177b007040807c08034e10046f88006068f9400083b6c84000608003130510a080dc080059f1f3518804a2dbe9c004809406c007208025bd0007608006081cafb00038c8012,
  0x8001cd08003590302110018cff7200048438c30003064413001da0803983002b14831208a22710000488122080064100ba34801808000df0221d4803a080023928c8f0804408007bb30909880100833ceb0000a8801e08005c902f784805409ef640032423e8000f03ba8200072104bac01488c8b2400bc081e2630000ac801008010fd0dcb9c801e266a480024086010002a024c9c0026080346302fe90809a080543b000bdc80140342bc003608025cf00d76880240804ee90329e0800a080085f0147cc807201b108008605fb4c002a080300d089df8801204fb3400120809b59002440811202454c049a0943f15000038804613b78c001408003b9143654800609c76ff000008804c080003b1407908102080b1410055748020080a5c50035ec8036301c60004008067270130e08060061b6000fc08004550051188230137f68003475cea0008409d782d0000188024,
  0x1f0740036047ef8005c07de6000660801bd900364480300d69ac00640800cb3006504805a2e7c28009608001bb0ea36c833608270e900006080a229ebb4024009863400d20800df30052f8800208001bb022a6c806001ae04000c27ee94002a08032d1001528803008033cb024bf8807208039bf002024800a5e05f000500800f5300a510804eb6f68c004603da88013e6422c400540800eb101d784801e0242b8001a080022d00698c80360a2f71700000880600886580048080016703a238800608016d91d35c48010020c7c00860801a69003aa080360805b3d00e6bc80248cebc403222ed808009608183070000b4802043802c00a2080975b00522882b8d7912800b408009890f1ae0807008007d3056dc0804e0800d6927d29c800e080011902edf8800608011d1075ea480120800ffd001738804008000d38877d880380b432290000088034061f800018,
  0x80303b003098841a0470cc003a01b510001e08051250029dc805608128cb00186880540801ebb000d00804608092e700330c802c321df40016080669b01bf9080360a214e500000c800c0827adb000ce4802a0850a2f000378800608001918582c4800c08028d500a5b48072225e1000180801fe7004e60800613b7ec009c55dbec000e08000ad08001e701b281001c0800acf003828800c0925bcd00003080540804fcf0241688050080008908001df23ab4900100800a970259388062080026b0609d4801008016db0640d4800c08003df0e18ac800c080061f081624805a08024d907d700812e3839a4007c0802d070021b481e24759780454080004706abc0804208051470008c480445148440010c51324006012e6dc0042080026958c050800e080254f003f64805a02ce00002e0808843000ce4801801faac001a08008533f6740802a075a3c00960802ba502a74080a008003290dc380807a083763700041c802808006a300bc94803c,
  0xb107080012080125f008b74801408035e700611c8052080017f009a98808404ac10004e04bf2400147829bc00062b24a0000408027e300b2c880a8028578005405b920001408001af08003590274b9002e32931c000c08010f11b3c5480b496068400c638865000440a616800820802e330021e481380800eb7001c5c819e086699d0000a881d408df4110000308468029d60000c08adf71000018805c1057f00028100003d191100800808000ad020bf0c016080d9f1000234802405a56400141c2dac000ccec8940024063b2c005202fa300008081d3db0019c080540813163000548800c0868f03000080804e0a46e4001004d04c002a0816ab90000f080020800fad2072ec8070ba8a54001a08e8c8001e08001d300db4c805e08002cf200820800e133de400ae109018016e05a65c00480800e2701fe64806c080004920e1ec8336,
  0x8a9c97000020806c2750180346080006108003f50e946d010e065d60000808055ed0082908082081af650008f4818808004c7005e2480b208145cf00079881c4081a771000410804e086bc4011402f444005e6859b00066c91d640032080a74500302080180800cfb0c619080180810dd1001f00801608af0c0072094590004e2a4e84002a0809de70003008024092658002a08010790014c4806005118c005606d568006a141c0c016a080033b049eb0811a0a3e5c000408006f72c9d3c80de080007f03ce888002080917b007b8c801049e744002408015411512848012094e780066bfc16c026c08012731d013482b2080044f003640800aaa1354011c08002e300ec2480280809d27005f34801e080226300073880f2080050b00c83c80840e67ec000608c1b0002e08007570346bc8006080011904675880360d35b4001e0eda2000ba08002bd08004a90051cd00a2,
  0x801f490de17c8010178914000e080079f00ab7080d20845109000044800408020e303b2bc802a0828d35000e10818e08030d703f844809c08026f500437c809a08013df004788803641b344012e2f4a00031c083a9f1000078800806e378012c080c4eb000b20800c024568004020ab280038080ef9b004268805808043eb002e98802c1271b0000a132c9c0044020e54003ac573c0012808385b10005b080a00fea300026080955f00145c80101893b4002a0800a936b67f0803e0804fa5025c6481ea03f360012e173abc010c08000fb03c984818608016d327702082b42b45280010021318002a90393c003801f9fc007208126a70011f080420800cbb31e254801e081e07f001970801602349c00320800821bb26a08076080ce4d0050c4800c4e82d4003608000ef012870801a0802bcd006874800a080009523539880660805da300357c801e23b3e00020,
  0x948a0801880801b23061418803021039800b80887c950000a88026084633d00026c850e080386500228080ec190ca8003604ee5c00100511bc00540801c450bf85c802608016930023f8803c05edb000460800977004b24807e0227e8000607b3e4000603b3d000026e91ec004608090e9001f8080200826fc300074081da562e7400e808013eb005c1c80a47d50cc003066073c00be1924080012080213500de6c802a1aca600026080065b0534948004080864d0002ac803808009ef009a4c801244d028000409bdf00002928cc4002208007452fb99880c20800be101915c846842c9bc012406e3940026080045d042400806409d4b8002608002a500b984800408011a5011e74802a086c4c700015081940b16867000008808e080b9b7006dec800c0800607002f34801e0800f310015a8803023b428002a0810b89002c0480380a946c0024,
  0xb005240424080a75700039c802601bb98000a080158f011724800e0808281002018806c02b82000420eb7fc003c0803b39054b74805e08006df002cb8802a04e6fc00060816b77000e88801e4dc9ac003010002390283a48038080219506bb64803a0803109001ed88006794c0400ae04962000562591740034083703d0000b480480807af900fabc8002080016f0132e8801c0800e2f11100080140802513008f18802408098b1008ab080220802d1f0008f4811001f7cc027a08041ef04f15881380802b5500223885f008388450007a88034080127103558080120803d85001be4802008008f900227c80480226cc00460800097080012503d80100140801d411938c8801206b7d40010097344300000c801408020ed037c5480160684c00032080160712837480460806d930011d080200802ce3000710800a08000a70c945c806e08007c30455208016093a21b00002480442e111c00700810a7500339c80a45f046400be,
  0x8001a305948c80480800d7900766c80040803c1100ad4c80420df4700044080080f0153b88030081d27b000488800c03dd50012c0babc800340800f6b31d8b080780801115019c2080300d14000008457630002808001a34727a0801239b34c001e0826f5300084080020807a27000e7480d21c59f80030024098004045cd98002408028bb09297080681f486001500801bd90fbb0081728ecaf401be019ee00046080089f007254801208009d90091b082f408875801be0804d510050fc806a08a51f3000078803008030df017b08804a2fe22c007e2343b8003604624c00420f8798002203be140012038130009608045f50075e4802023dc4400282140ec008a0b67600036080353b0014ac808c080555102d7ac807e08009a301b9e0800a0809829004efc80aa080485b02d488803c0806443001f40800a94a6c40212160a080246,
  0x85fc110000548002043b20000c063068001e2b79d4001c0800419d8e42480540800fbb01fc8c803808047dd0006a480540802543000a5481c80800eed1bc9d48012081604f000620804c049c08004e080510d001c8c804208010a5090c48801806fd0800303c8b38000e18564400820b6da800360800f0d3b1984805408005b3009dd482040805d790048fc83300800377009a5c800e08093a7000da0802808000e326cbb0803e64b2d400283d75d4004e08017bf00af6880fc0800bb7015630808408000a708001c12156e9001a08066b50015bc809c1a356c00a8080bacb00019480c608012b5017020801208001c908003d100a025003c08021e501261c803c50093c00884de5240042080adc3000ca8801208178910006e48072019ef000984a14c0003adc818c007a0807c690037a8827c08004d500d8e083d60801f0f003ef480140a1654002e151950004208714400681774340018,
  0x75973000c63f84140012080fc730002e080ba2e0a1400460803c890106e0806c0810c8d00490880a21e804c000e080bdb3000278802e080052f004a7c806c3ea09c00129adc100126080003d080017591f7dd034e080010f092568830c0825dcb0000f082d2081387f0006bc8064051bac000208005e7004fa0801c1ff9680006099b4d5000024801a08233a1000db8802403d220000408000d30d5dc88026085eead00004c800ca3b3a4001208023590dbdf0801e039c7c00120cf3500130080006d0374d0802c08016bd005d28805277a09c006208011ef00cb5080101669b0006c08006cd152aa880600801a1718916885d8080881f0004a88006080059305689c8004035a9c005a14d420004e080028d44ce2c806c080028308002ef01df4d000c08006d90030e4807e0819d8f0000a88098080b6b100188880a00cf4680068087e080226080a41d0002f4800e0b8610003cbfa0f8000a,
  0xa1e84002422b9740046081a4dd0009d8808c50f00000120800acf2981cc80160800d811c2e10807808001af0d2b40805c05e1a804ba0800b1118cf9c8006080092f002538800228693c006c0e861c00220800dd5004758800c0f84f00018080654d000ba080500801a510c9c808052080359b009a748032168d4801b0080018500a9a8811e080416b000d14816208168fd000fd8800808071e1001b58802819561800445d21d0004c583c680012107d840062080292103fc50804e63826c003c22ee24000608000654bc830801008013d500861080120a9af40072080355106520881b0080a00d0063488122080bbb100090481e4c986ac008605fc90006c08002ef155f6880400858fa300004881222573ec005a08051f501012080420800e711d6c6c80820cd938005c0800a63009ca08076080f0ad000e4c80123d82d0000e0800fb5001d44804e08059ed0003e88084,
  0x3924c0072175a88000e0822ed7000b5c80240800e170e22a480180800bf505bef4803c08012733d7e6481a8087210900006c8014aefe6c00120801b73005c30800c0f5e48001601d03400d80802947009024806e0800509004d8081860800641547a2c8124beb4a401b008005771e7584801e0cbb50001a01c73c000a08023bf06e118803009c588000208006fb09750480227b5ee0007e0801f75138d14804e080006b38fd1883e00e4d18000c08048ef003eb080060802813004514800408145030011dc805002d68c002a29e508001008002a108006ad0059890140080015b079888800a080004715a55480201e4514001edb2cd8000c051ce0004608125ad0020c4804404399c00524081f8006215e6ec008a0918bbf00005081ec041278006408004698e4f10806608051e300bb2c8006080109301132880901e541800147344b0005808017f504c620807a,
  0x80024b007210800c080009712d118803c080035b067000815c726488055e08018eb01747c800a0800fa71fdb388060537ca80002086f97f00016c801c08007c905a8ac801e1b1d40003608000610800871026545000e9ff9b8000c080065301d920807c527ef800121ea524001e080023b00fd68800c080c99d000150804208001a5af15a480140801b830200bc801c12ba54003802bc8400880800d8b01fd4c8162080493701ef1880180235f8007208009a313137c80120b31f0003204c2ac003c080891b000514801e0805f770006b880366fc0940108029d7c0006a5bab00076080122b0010ec8198815f4c002a054fc005de0824e09000f4c805e083677b0001f8803c54e490000e0877cc004808380b900005c800a0801349019cb080aa2dbfe400060825001000190805a073c9400c601e13000106420f0007408c9f1900002880340800a3d0072008012,
  0x8031c7001e7c803c08040f900efcc8010080d9a9000a1481ec0806b890019448170080224b0010cc85701e121c002a080b417001790809601bd94006c080392501177c801c08006d309b94c801e084af05000258802a0801f670043d4802a08004555ecf5080061aa144004e080036d1c80488002055c6c002a0f0350003008050c902d7d0801e0830fbf00008c8036080095505cfd880780800053080006706a9d900180802b1301c9b8800c0e91b000340817c950013f8807e0803145047b14801e02c7f00060088dd004c4080044f9364188136080cb630010bc80d2080d36900088880300820ec90001c880b608cfe400d6025ec0004808000172c8e9080b608b324001e0803e5705fcc880060c4aca9000004804008031190088d4804814369400128336880026076dcc002a8c907800c4080177b05562080200ed260003408002e707ba0880020802965000f1c808a0800ab50017608058080e5cf000a508050,
  0x4dc40001100801051001ca080882e3a1000367a477400560801f510190788040138588000809ee2f3000008801635a09c00600705e4013808008bf5c456480c8385a8400960800ce30011f0800c14186800e408007f75242f080ac08093d70025c880300efce800621f8e0c00220806859000b10802408069a3010d888086040c6c00280856a1100009c80c20801e4f00e548811a0801c27052bd4813008000a705b71c80300a00740006037b7800860800f25106e3482c4080017f080030501093d00900808119008bf48240083353900033480be1b6a98002a14f13c004403c8fc00d20800095080024101dfd90030b0f618001608000670521ac802c1bccec009a08006fd002a0080060815e0300192c80440804847001f6c804608014cb05d1208030081a99f0007808012080010f047f648042085864b0003188014084dc5f000130809a0804243004cbc80180fef1c003e08166a50018d0801e,
  0x801f670012a0807e0800f43075ddc815c058a3c027c2b8e54021c3b308c006a2683380018080028d07b558804a91e7940078080e0b9002bf4802e0805a13002e08807208018b909744c80420721b0006061a85000020800bb900970c801c0800bf5001f2c800c08001b100a43480663ad2b0001201b57c0008085759b00008c806608029c30184d08028080135d0934808042080029352bdec807e0801cf900480083d8080004915a710810e9aa5d4000e0e3f78003c08024cb037160807e252e3c00b836d554029a08006a3284a00814c080cef50003e8800a0803173001cd480140d4a94000a08000ad07d4d88002080762100022c806601c358003608822b900009480060800a3d163f30804608000c7048b4c802c080df09004b348052043d28006603bb2c0026080010d08003a1044891009a080005930ff9c800802208400a817d4b402ec0c594c00f208000ef8186208070,
  0x804339009598800408064f702163080562250640034c90fcc006602259002ba080b21300373c82580809b8d006a7c822e028bd000240fbbe800180213c8000a0c0504004836720c002a080215f04374080a8033bd000020809199004cac800a08050fb002a18801e093234005a0811ccf0000d880560806dcf000c7c8040085d799000054819a94827800a60a17e6700000c802a04eb88003c0819939000e10803608042c5013194805a2ba85000380d0660004808e27a1000010802e08030c7003bac830e0807705000578827408004bd00d77080a2079dc4000e0ce930000a06a7c4006e0382a0000a01a21400243a5714002620a1d8004c08003fb29826080c20803ebf00115c800a080307d030858801ed661c4002c0800b2d06750480340ec4540026088e4cb0001008030032320000c0986d8005808000530f5a7882fc,
  0x1d358c001ab452a000180f9d900034084b1ff000048804a04f5dc00f40802e3f0036848038080279d000cdc809c01f93400c6028d3800a6080569b00059482b409acacb00001480041d2ee400120800c8905b578808008028db00b4c882460fab5c004608002f947a1e080c60518c4000c100ddc0012080281f01e8e880a40a6730025e0801093000fdc8070025cbc000208297d1000ad08018108a4000100ac1a000960822a530009fc80068518f80008080b2800181296280088b132280050080020b019c28817208047c3016dac818208007d38f263080121dbe2c00dc08135c500132c832609cb72100000880a2636d34001cb15ba4006603d4a0000e0667cc00c4a464240018044454007209c678003608051d3003eac813e08023c9001e00810408010fd013678800a0802395000834800e08000b308000b509fc890018,
  0x807f8700031880023bd5e400480e44c4000a09b7c0002401e8280042080391d01301481ac03acf400b208099cb000f7886f6200000735d834c02002410c004608002d70471008026c280340058356b8c002c08013370019e48058b5f62c00a24f7e68000e080db6700010c8006082ad85000950804c080b0b1000d98800266bf1400060801d1b033cb880240800139039fa080100806a690007808030080010d89c0a0804a0804f75020e64802808147310030e480b6082b71700007080d80802c5900262080ac167d18001480d0a0001622203c0068080268f03aed48106080091d03f048833e08002dd040b64804e08a3e7d000080805e0b7204004e080017f160878803c08001a500c03080a204fa04018e0800061029590803408056e7000f188026080082707222c8004080236b0a99448090081099900066c80240c17c4000e1bb7b0009a08003a10237b481522340880052,
  0x8096d300127c800a4dddc80020029548001c0eda5000e40808747000528800e0800cc702284c8006089a80b0000a08034080477d0031088012840f6c041a08000ad08001fd030a210018089fc670000908068c261a0012c031eb80072072b2c00060801d87009548803c0d742000241d3138001211473c008208646f300003081f2157fd4019808000c10190a48048080003d56430c805c7ba054002403986c00104cf134000808033a3019d8c801008001990168cc8078031f2c000e0800ae700cd9080483bafa000ae1468ac015001d31402941000059080009504681500f60800241018bf0814408007c9572938801c08000c7d3b33080080f17c0005e0f3b340024080001708000290a599d0020083d3d900031480105386d4004a076fb8003ca71b30003c0564e80028026f58006c04c590002c080358d00a918804208028d9002a948076,
  0x934521000030803e6a5c040120abb80c004c3d8d5c00020800f295b5fb8807c0ad10004ce28ef54004ad6c87000ae080cdf7000224800a0807663002e2080120804fb701c41c801408003977a06d48028082f12b000834802c09a7e400040af704003202d80000660801f4b0c0e54804e4fce580036080006137a96c804e0800101080063d01a2710096080316701007c805408030a306810480b208000672c4468818e080115900d78c80c6037250005eb06d6c009208003f11afcb080060813f990007348036080051b110ae8801604a39400a4097264016c080041b067614801e08002f9006150804a080222505dddc810e08028bb000d6081200800685008de080b8be13d001bc0800527003b588020b7c2a800823311340002080429d000e9081961e04d4022208000c108001eb017c41004a08008bf009e2c802a0801cf30a14c8803c080148d07882080160801ce100ba0c801e0800e8700ef28806e,
  0x344fc000240801421002af88004085445d0000308096030a14000608c8a4900007880141c8310000a4372a400320801a2f00192880120e4614002403f35c00360801e250f7fc0834e035a04016e080623b01f568802203b8740012357ea0004217685c00020802803001018801c30c360000c2399e8005008002dd2e5428805408000bf080013d045941009a03b1e400180802f0b00057c80260800af1348eb08028080089f033cc081ce04c2cc009c0331a40056030040000a082eb790002648030b68a340038035c44002410d29c002e57e38800bc128b4001a83e451000300d917001bc01b6d802220805c5102d924806e47cf98008408001517171d0800c080055732b238806c18328000467b8ea400740804e1d00040c8022282c480026080064d0065cc800c67b7fc00060a22080004,
  0x42ca3800020384140040097eced000024803627ddb800740805deb000380801c0825bf50001f885ac08007bb54135080f8b90e0000843ea488001e080019100d9c4809c37317400280811e990008348048080243d0161948026080151f02e9288040080444b00ad8880ce0b42e401620296380018472d7800780831271000148807204a3d4001c0800c253258fc804e08000e502b320806608003a90a7364800808007550043dc800a0821623000bd08014084a3b10000888054673760002a080239500205c809a0875007000138800c08019a308c64080680801c2b015670812ada5e540098493f3c025c081d5c01b002fa6c005a080008b049b608054029e68003008020650b7a388050080576d0024e880600808a790003f8804208015c5004c3c808809c234012e021f380358091c98000605ef14003c080682d00072c807408011ef007684800c08031ff0055ac802a,
  0x8008bd005858804608063c10077dc8002dce788001809b968000a7a52b4003e08040b100be78803008071c300bdb884d80467b800ec080078b00f1008060080010f017840815c1ae088027008176390015f8805808002a108003cb009679001e08010fd114c84802a088e180014a3b2c00034080002b07de08800e080062f0b2e0480043e6d9c0014080040f080041900416d00580249b40036bf6370005402a9a8005a1a325c00180811c230008dc805a080170f1cbe1080201f21d00006033f04001c080055d0aaae481320eafa801ca582b240276080062b00e4f8801e032d7c008a06dee800644df850002a0800f6701b54c80080801de10009ec80760801f4b000f60800608081bb002a3c801e08066eb0006d880120226bc00800800abd01a05480ca01afa000de0802e0100b4fc8060080006b0232bc80a408020c300098c800a91501800080800e8f18be588010,
  0x5c3a001c427c9f800526367d4050a0804553000360800e06997c003c0804b0d0033ec805407c6240046080f521002358802008012730056d8802808f95f500001880f608004a900650480a20800eb10153488060080c719003f78800e7421bc000603a97000240c77f8009c08003b916a7108012081f29500085481140800f2900abd480120807c930022c0800a080b3ed006024801e0809ce9000630807e6f60fc002008001510169f4800a03eb20004a0620b400eedc1d30000c3631f800389c899801f61ca39403020835821000298806421d410001409d618004808341c9000328801e065854007c0801fd300171c8222080010103f9c0809008dfbef000060813203a974004a75a228009c08000fb015890801c0804ed1001098802008014450f1c888006080283f00b5f48064081a2a30006cc802a0511b0004e08dd7400320c4db0000c,
  0x84950d00024080c608032e900594c801208004091c143080246934c801a004562800640326400302080199700a0dc80040807a1101203c80080811e87003c7c807e08007f7017e28800608013af03ef9c8028080511703a6a480a408006078c1ebc800a0800b5d12777080020801537000f64801c048804003654bec8001e06495c0024026eec000c21d11c001e0800b2d1f9050805445dc9800a848a518013e0804fdb017034829608060790060d0806008001a500a2b081ce080406d00e6b4817401aef400e2085fd910000a881ce04d9f4000e01e6100006080524300042480160818955000498800c08000490402c0800663ccfc00080800a3903856c802408088ed005e84802208000ad08004c1034819002c080067f0659c0801c01f608004801fd58002a0544a400321f51c00010081060006808023510858d080764e023400020804eb500caa080364c040c00ca,
  0x8028130013e08048080022d536d30802001f49000102c73f000327c5b24004c08002ef08004a900ca15003c153da400ec02dc4400640800b1508b704818608021e5038310814c2c44e802c408024b50061d0801c36ae1800380806f110072b8804c0d2ff0002008000a31203b0804c043818014a08035ef038604803c080df5b0001448084080292100d32c800e080025701886880640802e0705b02081d008174d1001dc0811e8417c40038083400700085c8004081444f00042c8008080221b117994803a08009fd0124f8803e0680d400280812f790037d4812e080035900b060804c10f7e80068092228001e0d231c00a60801223022830801e0805d67001824802c0803e6500118c84aa08006232644e8802a080158307c2a4800a0800e090286e08012043ca400020791a8005401fed0004c08005b300a4888008080431f009068801e1389d40088080151703faa4803c080c4c0012,
  0x485598002a3ea0fc009608143e10010988056080bd1d00701c813e0831c0d0001f08498080628300878081a808006bb08841080027349d4000c06041c00460383b800500801efd0bb4c88048056d5800100804c73000348800c08001150b8da0803201edc4006c4d1c64000a08000f103dd1080122c2d04014a0810d1b000cd8805c0806217002da0800a08023d500083480c80800b036c320c8016879570002408065f3020d48802a080003b08002231aee250050027b3c00d20800b8d001f908198080094d002c80812607bb8c029a08443e3000200823e0c684c00061d5848001e3d251c0036158a30000208100c1002804805408027c100469480240800a6300200c801c080085f00492c801a08092c50009d080d208d32c004608004a300ef40802408023dd003798800608004450c34ec80781d1a8c00e40836c2f00060c81100800a7532ee5c800c089d72300001c801c2062140012,
  0x11451c00060801d410246008054c20aa8002a85e8640048a29bdc00066ff7c8000c2cee3000140563d80036080042733df54812c083d5df00025480820800755115e6080ba08004d511e98c8072080fc9b000ee880900800a81326808800e08033b9000634800c080470f012274803608000250fe3c8c0521ff914007a0f11f0001e0cd1e400d89d37d4018a0800463c3edf082300800a67237130800c080145902b978803a7c2d2c002405b32c0042080b9800ea08c83f5000024804202202001040805c510026a880060800e351a6c2480466aef00005c0803ad5019598831ea4effc00b202f6280006080025f0b6d24804a6da2e8013612b01c00480b0f04005a080176304684880200b027e300000880a82cc4c800480809de7000da8800a1800007080009543c4c540e40fd76400e6a622f00102d6b07c0070173784002a,
  0x80003d0f5940802483377801980833a2b000198805c0800de500ec508064270eb800320800a210180a4806008373b70005b48016080016f01d7788006a647cc00020802bbd02ae1880a8d64618035e08abc403360800ab506f1b080e4080010f0423d880440cc220002a6e521c002ac71cd8003009eb88003608016eb023684801ea65410004216498c00126568d8000c0660d0002a0ce700100000480de0808ba9007d20800a086b9b10001bc80120800f6b070ab8806208001f300a7e480640800d1383915480120802f410049c8801849f4e8008a0805a77005064800e1bf0e8001e4f387c00240800509002cec803a222960002039aee0003a426fcc001a080011b09a478804025864800fe080551b0067e4816e0805a9d003560810808eee8900001083961b847401b002978c007604fe4800300809b6f006a3880480800d2b008fe8804e,
  0x8082df016ff88068080c89500119880dc1206f00134044c0801861574d4028008010910441548014109b5c0006080189b001468801816d378005804c51800780a79b8012008008c3003d98802408000d314c790803c1a8818027008166db00283880240802e570799b0804e080076d00318c801a08daa0002a08037d502bbc4804e08017e10053b0800a07f5cc004acbe3e800420803173007804800c08004cf018c7c81d40624a401d810f9140044080089f2340a480ea08badfd00006883360801f7b0103b480048f5b3c005615a028007c080750700c960800665b584001a01c2a000c0080050b0ab16080a20802b33002c5c800a06f9a8003c08000e501cb30804e20313c006066300c00920813843000790800a084a5c00060800551077b50808a08000ef08005db02b47d002c3dcc94003408148f300303c80962fe7d0000608111e5000a148012,
  0x8000ef01ebd0800c0804f81006f788038080009d08002b303fcc90036080010d1f74f4800a08008cb2366b88024dcabe000aa0d675400760808eaf0003608282080023b066c24808c04f36c013608002bd1cbd08813408000f108e9308016060fcc006e177fc800b40814d31000140829e08051b900468c8002080031d119000803c08038e3000ad88030080b2c70003e880a20801349001774800a036990004e5edf1c00480801639100d048062238160000c080753d000aa880060703e4002808000656a9fbc80680801c4f12a5a48034236c1c00cc01a1cc0270081544f000114802a08002ab01267880a4085460005408004810735988006027a6c002e08133d900027080540826c8000e70cd7400120807fcd00ed5882d0080076d148b8881b008000a308000e558f9e90034355740000e7e76e400100330fc002c286a14005e0800c0728a970802a0800e8f008d6c80300820bc70008f48012,
  0x826b9d0004348054030e14002a08e07df00001080cc08016cf0f4348806a080101f2c11ec823625d1b8006c08335b700010080640804b4900112880480cc588003c05c0d0001221486c000c064f14009e0800e4b064918801007c2d800060800da300173480da0841f890002388040080352d0032b8801a0806241000d948034047c34022808001071190dc800608005fb33606080360806e030085bc8002459e90001808003590800685004b41002a02d5b400b40d582c006425ff44000e2c37e0002203ee7400240337ec004208001f7080042d012ed10096157f5c012292bc600226080050303447c8032080020901e7d080b2065c1c001408000bf08001850518d500f003217401c80807d53000eb480c6080133700210882144e9b4000f808001b104f4b080160803bd700048c8006080083fde262880200803d1b0006c88046080061700453c803e0800101018610807e05396c0052,
  0x80010d44e968800c18fbd0003e080018d01501480d80ccd1c0516080bd8b0057e8802ea5f7740018080018d00c36c806608001010106208050154480003c08019ab0026d8801c080004f37863080780818df70001208030938280000c081ec430018488038080042500711880540af150001e069164002a418c4000901a4c2002c208009fd006d5c801a0e8aa800462408c4000e088bd77000040801c3b5968008404c5000008080150500e570804c0df8a8005006771800400802a6d000d3880121e21fc001201dc700036c89afc00080801d5d0d843c805408009ef076a2480461535400030080138b00f3608020020320006c01adc800283c7548009c08012290048c0801e08116b30008dc80360812d61002298818814add8038803e1180018350ce8008c080014b0196d0801c02c538000e09eeac0018,
  0x8039e501fef08198035d6000682984f00028080d06f006d8081a436ef2800c00801c1901b348812c0802669007ce0807e080009501836c805c1d629c000cac366c0030081b92b0003448016080195b01fc6880440801c55000880801c161ef80026086354003cd0af6c0042080563301c400800619dda400729562100126037574007c0802333001adc805c080acf900394c8058080259d000a4480500837cf900052c802e086c0830000d88032080bdeb001a84837c08062db02010c80180804bf700075c800e14c8c00024080067f00af1880e208004430142bc810237bb7002780800a999075408184045e88000e08000e909b464805835d57c00441dc894001608001010604c880480829eb1000888809835d208001e08074dd000fa4800a081cbcd0001988032392c8c00181fb26c032a191e40001008015c129b92080360800359049e0c804803b934001e,
  0x7bfaec02540b83195000004800601ca08007e105c5c0154028b54017c024e3c003408020e300341480060800a490816188014080009d06e300c01608029d50042cc8018332874007208002e3028d40800c1e5028003e023eb4001608045e300bd0080360820bc100014480f0083a9ed000444801a08001cf527180804e080254b00dd9c806a08012c11ce69081aa08000c538cb44827e092740007e18f08c004201dd40004208000df080030502a2ed0156080082700679080a208003e5007cdc815008002ab19652c81b636b2c00010030ae0004e033f9c001208006f1297de08012080621700a70480909bd7a4004207d8c80036080119b0a7d6c80120800ffd066198800c0802a830c90f0801a0803749000b24807e08003b900c2c0816e0823bb70003d4808e098edf100001880c80785980016080048b22ac1c80620800b7bb2818880580851e93000078806251b9b400420800cc78c1e308100,
  0x8028db000d40801056f0a0002a2e4f6400200e67ac00a808011f5008174801e04cb80001c0800b3f0207a8800e080011b63a96c800632a7a0001819f9900592b97b94005408001cf080022d00af7500440803401000ab480404bdc74001a080011bc6fae8801c1d94f00098080071f040880800445964800560db04c00fc199744012009ca54002206de300038227ea000ae080157f02947c81027d4080000a5ac81c001a0a29c80016080184d0058d4801264f4b800020800c8951a69480be46093800780800239015888808c08008bd2048608442080021d00d5fc8144080264b002d9c801436e62c009408003df0800593004a7d0026548ff80046081131d0024cc804e0840e5b000510805c080202d15c958805201a3dc00240e0e140018080023b3107c480480803c11004944802c0804bbb00083c8036080021d018fe88058026d180066,
  0x801cc90d69f48046080cdd900789080c0320af0002c0801b4f1190d88054080224b004f3080ac08001f30124f880260817929000a9c8054081bd3f00021480f008079ff0119fc801c08016af000dd4800e02e190003a0804799000cb4804208002cf014cb88126080037705eb9c82940800edb0ab53481a036e29c00460acc68003e180164009a080076100bcb880360800e2700c23480f20880b800360810ae9000f7480304ff03c001cb734140008087264d0001c48024080f96d00458c808a05ca280016080028703e4e4802c049b7c000c080f5830003ac802a0b7cf8003408028610a5c90801e08001f3027d2c80800803a15001564808e32e188018c080fae70005a083720800043080013380472d0002b340f8001208002d7008374802a0f5180001008077c50001e082e21a01fc002c081d401000a1c804e080017b080017f00c6e900225db874007408d4dc00363f33d00040019e900068,
  0x22c50000601b9cc00360800853002928800e0803dbb001e1c806001c9f400580c6aa40026080051141ea60802a0804207001d6c802a075358000a14da74005008c77ff00007480220d6500006ecdf5ac007208020ff002540801c08002778b0f3880f208155d700317c81c00867540090112e6c00d8080020b8fe38c84c20865da300009082040803db5033e5880260800e59117124800a0809917000228801e097fb9100002480020ec9d800960a3de4001e087504300004080220800cb900bfac802c3684ac0012080285d0557808004818b38004a36641c002408026cb000854804e02ff00001008001a508466080f22f5c4c005a402d88004802a458019c0800a6f0937808030080008308000972785210020026aa0003a080d837001fec809608015410240c0812e0ce256300000480e406e83c00a867483c02e2884bd8000a06768c008c,
  0x13f10400c62f27b8006c080279b081630824008001a3095af080140801a2d0010e880883c3408002a080036d0064bc81e618cd6802340801ef700b910802608006bb003764804e080017b040e8880b402b7e000460801675042c6c81a6400ad80028080003b08000a37032a90002080ab9d007924800c5b60f40012d124d8007608000ad18810c802c080033d4c66c481da37880000de080cf4d0028b480c00803653002bb4801c0800e2147951480080802fb30020ec801e0803841008440805208002ab2226e4803c080033b7db374808a1a9c100036080675b00063c803c0800c91003c2481100828e2f0001248006025d00001c0800f0b007728800c0800883006f90805a0800f59106ddc8140134bc403ba539bb80022080049d3f837c800c2dc24c0018080a27d00018c8006081fedf0004b0801e08008690104dc806808039dd0055948364a81c74006c1229c4006c080105137fb3c806008000e908001af014455001e,
  0x80009d20d3c0807a7ff1a402fa026068014808f418015208024170051f48022080092f07d5e08062109ae400a02987dc0278080030109302c8006182fe0001c080017f01e0488072080ca8d00708c804208069c50054c080540805e750013f8803878bff8006a081c8af001a4c80a45c483c00060801b2f00088080300894200012080127d0128cc800c092c72500001c800a1267b00006080061777fb44807e0801127061f38801a080049d04d24c8076035568003c0800eb716a5b080b6029fcc017408026dd0095a481920320d803a808009ef099ef8800476932000542b9d58002008126490003e8800c08001d31113208088080166d03663081560801a23009ccc8036050b380006084216d00012c800e01ce500022080181d000b1c800e0981b8500001080100835b69000210801a04a98c0040033c3c0014080015b767b4c806a0800a5703a1a0809208000e308000e5017b9d0034,
  0xb58000012080083f141504800c5961240002a244c00024b1a238001c1608c000420800c2f004854803608000e308002950f999100180806b930046e0803e085fdc700028c80060801fd3154348808a081cedd0001ac800a080b04b0015f080140806c190002988084034e400052027a5c00080800e8703f6c4802a0a0dd8055008e6ce100001882dc08000c1080016f3151e1000e024bd4006608000954c20e8807c36c0000072080009d017f4c801a5f1548000608000c1702b3c802a6cffc8002a080135d000f04800604aa38003a3b7f0c002408029a103e0dc80120800ceb0849d8804869a4580018056fe8003808004ff0053c88082080bc4500015c801a082d5db0000a0803a8f67b4000608e6ddd000060800e15bb6c00063349e8001018c1080008080e557005ea8801e08027d100febc80360803307000ca0800601a7c40024080ff2b00014c804e32f8d00058,
  0x2196580006023324000a08000491a17f8800693da4c00420282a800260c6ce1f000004805a0804b31006898804808586800280800b93071e0880300800d55169c6880425101ec00082aeb0c0042905e6000100800ffd042b40803c0803191008d78809e08072cb00275c836c080094303255480540800c4100502c808a05fc0800c68d031c0138081311500152c82700811d6700025c8030cdd9cc0006d0b2f000460259d400d403bdbc003a0813b61000c78800655f95c003808006d9007814807008520f10001bc80420800b7b1684c88018080316106ea4880080800bcf006c98800a08007db004d94804808023c9006264804e3bcce800140c87800022080b8c000803a774003408051f50386ac801a080082100feb0812a0802b970026f4855a73cda80160040a880050080013701268880224e18840024a2266401a67585900028,
  0x1d15a800a80255f80090081df810001d88004080568f001e3080e008000df010b50802a080158f0017bc803a6548580078033858001204fac4005a0800233030840806c0814fab00079880a25ecc5c003e021ad802800495a80470170018000a080119b0013a4803e080b7cb0004888018084c181000128806408000ef02e440809c0800c313d4028801e080ad5300495c81980802263015a14802009ccb05000014800a08006a1419088806e081df4d00024480180315940018b6d89c001608011c31559a0803008010c95112008020080031d07d3c0808a100026902334480e8060504007a0804dc9001448801c08074dd0004b0804408006830025d880482e7ea8001608021dd0006fc8026080cf7d005aa0808a06e32400480801367002fe480b461c36c041855ece402c008033a10006dc80760802e1f00142880140800107145eb0800a08000ad0800a3901539d001203f948006e0800b230068cc80ea,
  0x800a1f018440801201b8fc003c080038b005ac4808e08740800241d9ac0000c08e868700001880145a6700004e0800463004b14801c080a3ff0009cc80aa088536900006880185fcab800245761a000ba1ecba400c408003d12e1274826a080049dd864508018080009d51be2081b0080015b01050080720801231000c9c805608022250027d0801808bdcad000040812c068f9802324314e4018608032b300340880180817a0b00013880120801f390751bc80020306e0004208042f1003dcc803c0a77ec0078080009d08000bf1e2ef500289dfa1c002613ef68000408069d30104108008031d80001808961c300007080105617b0004a05d67c0414081f0bb000a9c8028042a7400060800029080022323dcd900ae0a254c009c01caf4001a0291d00018080038b2316e0801c08025ab00211880da2a35b4001803833c007208024fb0dece080a60802c41064e6c8026,
  0x80183b02338880300b605800120801f0d0378e4800e08086d70076588030080536300098880121b5564007208001510800287018a910066080e1590011a48090083b2ed00014c806a0821e0b00015081160801d9f0388fc801e08004630c3388802802a318006e08017b903c094810c0fa1f401565dd908018e20db2c03fa0801e2500f5b880500800d2b1a6048806a080ed6b00015c803008017c90015248002043150001c5c1588003e08031ff0054d48022080015d02aa68805608ac56b0000448010112434002a08001990800481018829000c080013909a20080440d2778002e08004190800883003a450146ad311000d20800293006e6c800608000670bf72080348d0708001a623e5400d6080bbc9001ae88060027648007e0802047014664800e08000970310c0800408003010dcd5880620804df900d19c800c4e25ac001e01d6e00226080021d08006fd00bebd00b6023378016c08033c1044b5080c0080184903cc308428,
  0xda7540032dcc118007e083171700085c800a9c3df8002a6a85ac0020080033500b944810201cd50046017dc90000601a9ac00504c4b6c0004d0329c00020825e49000068805808011f50195a8800608c3e89000024800237f988000c082aa91000160803c0a1b0a7000008800c09b44390000108018080a3090010a0807c0437b800120818b530006548036080031d0b0d18804408001070fec5082229cfadc026e427c50000c08000e5040e78802a7d36f400784387a4003c08000a708000bf044065000e081a2af001880803c080062b04287880c4083d9f1000180801e0831d1b0003b4813e080039700c0188114080084101c260808601ca24004e2b81a8001e080085d56c3a4803628c810001208003470e3b94800a0891e2f0000a880300800e5900cbe883b6080f23300678482925928180174bae640002c08b0efd000038801e08000fb08001df0fb29d001074412c002a,
  0x800cf726a30084aa01b204001e08066f50006308020080079f6e32f08016023cc400086baf44000478f7ec000e08011a5002e70801e0a7c84000accca80000c08009a96ad9e8800e08224bd0004dc800608006ad1a2340805e0234b40072080020b010aa082781bdeb00028394fe00008561910008207c374001a2306f800368b210c008230505802a208a85bd00009480247ba97c03d008072d901c0a480065fded00032104adc00583cd5b400540802bf900138c804e0800e871126c8805a03f8f400020fa3a000a00800c41005760804e03b5740008bad0cc004219ae30003c0800eed004798800a1530b4001808009c701029c801a021100000605ac1c000a19faa00014080663b006658804808035c304db58803008030fd0062488022081db2100072c8024d7e68c03ba08071db0001f88186,
  0xa599d300001080180a4a20002e08003130f324c800638a1080072081246d000b34815808029d5008b0c82c2a66020000608054fd00092480140d8b44001601cec000240800293008268801817b6f800560c085c000a0804bdd003a38802cda7290004c08cf2c3000018800c08001c123fa008054066c7800500c1e88001c66fd80001a08001bb2bc234859208041ab000be880501dd448001c08000c74f23f08020112bb0000a05ff7c00080b6fa4000a08233800920d38440018082b1e1000454804e0801f0d0d6bc8801c7b2df00018597a8000b6a9ebe400040425dc00a2080050b9f89b8813a0e998c00960488f8003a03495c015e080a939000a58803008007f722cfb88004080c18d00015080e6bb6454000a03b55000180800dab30ac808024472a880054081095b000810800c08123bf00025881bc,
  0x8131dd000314800a3630c00042d5111c003e08025ab00e9c080547b3de800180800f0d00161881ce080025f12a37c802807ae2c00200adfbc0088286014003c080028d007b248042080c47300051080da080008908e9fc862408029e9001814801e01e8c8001c080077900b94080480800e21077850802c0807a9b019358802e0840f6900015c80360803d85000d50801e09399c004a080195103f74080a0080040700f60080800800377005f00801c080007f50164880062ffc1c007209a48ef00001880241f0e30003c08004e12e564880d808000471ee62880500800043080009d3939890012080cd250006dc80160ff348003e034294001208003fd1678588094080004f08000610cb5b100c00817ce7000870802a08070ab0033b4802609dd500016080399500ff9c80120806641006cc0803008012b9003ae080420880d0b0000248042035a48004e036dec03080800fa10027f482a4aec0cc004415dae40006,
  0x65584800b408045ad00c7e080380803b1b006050813608da4b9000024802a0801237245130846408066d100198880040a1ee0003c080122b3d9548805a080517100c564800e070fe8004608106d9000b1c801e01a910000639677400780973ef300000c80660800191080026b064ed9006c08013870bf9d080480800805009060800e080017b080028d09b5fd0064080b4c1001c74802402d12c00800809a1b00460c800c0800fa70051f481900801d9f008afc8044080e6ad00014c80100803209009294801a1055e00048273b3001140801b730080d8800a080366100042c803e1e9038006c08003ad07b4c0805208002ef105a2c812608006d3a7b17083f20806b9300073482b008292c0006080052f1b93008006357b1c001a07cc40001e080085300f80c803008035b700155c800a0800511019830807a08012af130a24809432a5ac0006122e980012080048b034a4c808a08000472d2850806e08000e913c16c80ae080021d00b8288012,
  0x80335b0595d4803206683000041c2198001e08046df000534806e75a39000420801ce1000e54802826f544000626d57000800238d000760f012c0032080004908001e70427c100280800dd35b59f080a4080b9a70011488028087378044a08138eb00179480fc08038ff003d14805a10798800560809c2300017c808208286a5000078804a08014cb06cc2c805e08004431004b8806e08008db002824800c08076b7001c84801604222800e60801b3b007fc4804837358c0046080038f004d70804408025bd011d68813819a21800cc078580005a320ad400280801ab90055a4801a08080c90026a8801e08017bf08cfa4808a02256800280831603000048801208006a102dd5c802a031cb0010e0413f4006e2039c800100b6ec800863b11e4002e05e230000201ab6c0016080fbc300468080140809073002d98809608000df012dc481680803c35002f9c800a,
  0x81cfb500060080327d41e40072080253d00125882406e7f380004080fef50007508084050cb8001e01f8b40060080001d1c06ec806608006a30f1aa0801e080009d01c11c803c090ad400500804937000b3c802e4d589000421b666c02702df8f40002c441b800580802e5704e0a88018b2735800300e3508002c08018d1033890800409a7580024080009502da20813a04466c0004d597bc007e080d16b000b288020087cf80070080fb3f0007c880c608012730a62fc80c83bdb0c00223bc118004e08029a7000804838a0528a8006808003f1004dd8800608f20c0018c422e4000c080a699003644801c0801ca302c6048002080c70d0002d880180806ae7000358800408002e306e6a0833e0ecbac01500801a4d06448c80420800755027980805e06600c007a0800b930027b0800c080368f001d78800a0800e4b4485e4805a08004bd00aa10807e,
  0x800b8d002154812858802c001e08049df000c0880129ca2a40006096628004e01f5640010a17b04000eb2310000163ccf3c001a2c542000840351e80096080204d078fd4801c08000650bb22480de108e880074128e90003c081090300060881000852291000108803c0800eef00f42082d80803ab702411081920800b2380441c806c080ac930055c481548f8bcc000602b2c0003208c9ceb00002c800404965c00620800f471137d08034c27168007e1b2cac005a08e5381000018801a5b8944001c03b1540056080008908004eb01be21007c0802141077b98819a08011c30928fc808814b4340054219a74001a0800cc7003da880520841c0500021c80082eb5ec00be67cf0800240800337034fb081cab1d444010e0800955005920827c054ed8005a53407400100404940006082e18100016880140800883017a2080d0,
  0x84e1570001dc808407d50c0024074edc00480dab6400161a3670007e080033b01dcf4803c080085f53dedc80146887ec00220800dff00ff908032076c34001c16938c002601ede8003a32892c032609bc9800ae08340630001ac832e323a30001202754c000e02023000060824d63000adc800a19dbb0001e5151e4005015f16c005e08000430800581063b89001a1c393c0052080044f055da080740516c800c002a6e800cc021aa00114080760f000848800a031e8400620801f85002c20801608006b9065a54803208000a313b9b0801eab59b4001c1027a400360e74b0015e04475c001026d2dc006ea3a2a8001608002e394a82c80780c42fc0228080de61000f0c82d2080f0a3005f688022b894ac00924936c0001e0822d0f0010c481300a1552b00000c81380800dfd0711248090,
  0x805f0900783c803618154800180800283cf8fe8800c020df000324916b4000447af6c000608001f701f9c88036a75e3c001a0805aa90041c8801608000bf050acc801208024cb00c64880020d62dc00101da684008c082a23b0009bc802e080a40f0009f0807802448000540800fb5008ad880784942c8007a0800829004de4810c0bd3cc02a022a8440036469cb0001802730000c202cc9c02dc3d80dc01bc08063ef0002fc802e7e777000140fb6480018080a5dd000538804808286e1000cf88072414284000403e3ac001801c59c007402c8ac004008002b317ace4803e155d280010080229d005e38803e02e80400c608008bf0172a0805e0807a0f0028748056080069d1b929880160838ce90000e4809c1ebf6400d8080555b0009e480ba2e2ed000fc080047f037d58831208008cb0064a4802008000e302e9b4800c,
  0x89c6000163563f4000881e6ec003a0800977002eb0804801e960010408005cb1b9bf8804008006fd00e9b88008038dc8002a101fb400061e7eb8000c120950005a02688401fe02fae006b80d9a100134148318003a0812253003c54803608005db00ab4880ce029a74000a0acea8004208092a10003e480240cbcdc00120590b80006046ac4001409be940046174ac800380801169085048801e08001074cacfc800a0800e2108ab88801408043570024e0801208051cb00056c8004225504002a2456a0004a08186530004b4801008012230126e4804a080413500078880600806ffd004f58868a0801b410053148306082108000a088f140008090c7c0028080477100a7948014080314b007d148018080406d00cc5c800a37f998001e06d764002408005990c95f480480534840026d63238000a,
  0x812077000db8808801a1a80086080b713003c0480302e652c007e08002f94d58b0802e08047ed02ee9c8096080045d28f278806e01b8a40102082362d000f68802e76149c005c08122350003d4804602e248002a0800185080024101f5b5050c08035090008748166080238f004410810e09e3640038080319900fa9c802a332b10003a0833dc0038023cb4004008039a1000abc8024370e540008088d8e10000c4804804b2a4001208097eb0109c0802e08089f50005ac801e495d980024080181d006f608014d613f8001208051b9000c7480420800251204af08072080e97b004f84817e0c04b001aa71b77c024c0807b9b000324845c3a0b0c004e0802285000bd0800c18dae80032130c3c006a04f92000120273fc000e3a6ee00088080f599003db0800208006f70024f48018081a7af000184801e0800dab3392e0801e080166f300d6c801e08047c30224388024,
  0x8000c108001e7022581000a047d0c002a0b1eb8004a167a8c001c0800287541b3c8056087a52500002082b8080033dbb1dd086e809f720006c08015d70018d8801e08000a31a1d8c8066080006b2b9380801a0460f4005470bba400340800aed2e4034800e043960002495fdb8004205b0040004080394100c4d480183fe004003cbfb43400060a3848000889b858001208000b5020594802a804470006c07041800660f349c005a080de290023d8800c080ad81001420809a080015b00c87c80a408006790076b48066bb1be80042080060d0eb1cc801808b37c00dc094800d00000c80c674af60069c2f74f8006e08030ef00e24c801c080267b0006e480261ee308006c08001fd0c3d908078080289f000e00800c081578700039880048ba460001e36d2fc001add1670001238a71c0036080700f000220800a8e70dc0002,
  0xce7f8003a0847d3700012c805408021b300069c80381b7f9c013808107cb0000f4803a19f0c8002c08000710800151042d41007c095c88002a0800e9565af548002a641500070080002b1903b08018081d8610019e0801e0805a0d02f70c8048080074b001f2c80c208047dd001190809c021b380066080f4990003748010080e1970002dc802a080155f23e8a88030b14968002c080046902ea60802a080045d019b948058061074003e07f720002e080dae900083481c420908c00ca0804f6d000cd880300801d950e87b8863e080580d0178f48034080001d08d714800608060df0013c880c0080006b13a35880548b6ef0001228ed2c001a8ee308004008050e30040088020080051b002f48800a0800aab0b0124802408388b70000b4809e080013d01c6c0800408006b90b7b588044080107917a6b080360802ee70024948040150a74002c0872dd900011c80300800d0f00cc7480120288c8007c087d6bf0001508038,
  0x8c5ac002e08009ef003780803c080156b0028388068077288004808044c9048148805a7f687c002ab6aa60008e362c4c003c097227d00000c8036082eb430002a0805408001996575b880068aae3c005004e47c001e01e89000a60502d40134081e7f700061c80fc035b3c016808014e301ea9c8126cd43d800220802a73050ebc802a01aeb0008a081663f001bb4804e080069d5a6900802a10e984012803d76c00ac22af4c000c080692900024c808a3be7280014080013d0dd3b080160a07dc0074031edc0010084b5090001bc8018080013707fc8c807a08001d3080035f0323490040080062b012b58820c08054350023c082fa04031c0064093d3ed00003c800c08041f3000c3c800c3619d4001a081a91b0000a0803a08002811bb90480ce08002f507313081b60494d400520801e25002280801a08008db16aa948076086fdcf000060802008040f90375a0800c,
  0x80b069000230801c0801fd3025c68803808005fb01c2688100081d6e700025881760801f8500bfbc823408000c113177481ce01b968016004ee280014046250001c08001075b4988804e784fa4005008010e70027bc8054081a7d10000bc800a5abe800044061738021a2d6cb400c0080240500684c801208000c128aa60801e46a5bc001408008bf001eac8190033a44000c0800b7b1b0c24809e08078dd0096f8802e16514400320894e43000058808a08363af000224802802e7dc003008141670000b4800c082224001a0a691800280974e800140800925002b0080180800337022af080a8080033b034580841413de480022429ffc002081a984004e080686901c348807c08022b70d16408236a119dc000604ca9800222682e40018080094f3932048084080034701ee648030080048b045ef481342e426c0160acbf3c005a4c0bf0001a,
  0x80354100051c8036080025f176940804424dbc80030319c880006088f54f0000f4802408353e30007948004080bcb900015c80260802983005ab0801209b342d000014804608001150800185012c0100300800049080007f0523e100500b650000060800ce5002fec80360b7178001608002cf2ee56482a208014bd00c4488364080049d01f0b0801408010f30039b8801608010910c4a1c82e8dc059c003e080405d01f270800a1220dc003224ad3800663ca57400480b936c00042f37840014080026b0067dc803c0803a67005174800c0801223069a64800a05c32800546384600008039a1000a6080514900e97c802a8045d000a8080bfcf00036080243bb248002608370df0006ec804e,
]

theorem S0 : RSFrame.seg 52999993000000 52999993997146 0x410400000110510514000114514004514514514454154555400555555545155155545554545555145145555551555515555555555155555455555555545515555555545555555555555555555555555555155555555555155555555555555555555555555555555555555555545555555555515555555555555515555551555555545555555155515155555555555555555555555555555555555555555555555555555555555555555555545545555555555545555555555555555545555555555555555545545555555555555155555555555555555555555555555555555155555555555555555555555555555555555555555555545555555555555555555555555555555555555545555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999992991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52999993000000 52999994000000 52999993997146 0x410400000110510514000114514004514514514454154555400555555545155155545554545555145145555551555515555555555155555455555555545515555555545555555555555555555555555555155555555555155555555555555555555555555555555555555555545555555555515555555555555515555551555555545555555155515155555555555555555555555555555555555555555555555555555555555555555555545545555555555545555555555555555545555555555555555545545555555555555155555555555555555555555555555555555155555555555555555555555555555555555555555555545555555555555555555555555555555555555545555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999993 * 1000000 ≤ n → n < 52999994 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999993000000 52999992991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999993 <= b) (hhi : b < 52999994) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999993 52999994 RSData.cov b hb hlo hhi
