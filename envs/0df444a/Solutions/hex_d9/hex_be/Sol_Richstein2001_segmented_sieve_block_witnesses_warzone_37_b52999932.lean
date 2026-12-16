-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999932
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:34.680546+00:00
-- url     : https://prove2.me/submissions/80bb5d79-79b9-48bb-a3cb-9ee5cfd4228f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999932. Every even n in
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
  0x800d0f01b36080440a541fb000008803403cf30000e5340ec00100fae0c0078089252d00006c8012080107913c7a0807e08006d3032e1480420800d1f010560802601d954000c0870e9d00004c8088080063d0184d4801205eba8005a28b2c400ba082d2e70002a080a80dce90088a08c9e290000948010619164005a02ebd80008c46f1800420806fe9007ec4803c080298f001214800a08063c1003528800210a32400400805a67005694801808028610442d4802008006f106cb2480180800b15004f6c8022054de0000c08054eb010d8880020b6944004c08002650cef4c805608004b10137008024080020b08002a500eb29003c08000d301694080400801b310093c0801a01b4540030080187708031480240801f99004d148040142af40072080336b001c8080300800617004ce0804e0811b67004644804a08009ef0325308010044310001e637044006e0e9ab8004c080042d62b0e09614,
  0x1eeb4000c02cee400220807321000378800c080005308000a70686a100121ccc8c0078080019193d98c81ee0889c03000110801c08cd4800800ce998000403f090000605406c000e08001cd080074f00e369000c08277cf000070800625d12c003c0801a870008fc80400922bc00b0080880300026c80540802da104625c806a080022d2b395080125b64ac000603de60002c5a1f480010080922f0027a88014080069d03a90080240b40c800b20817eb5000fe4802408009712864948012080099b2ce39880263801bc004e0861d63000200805a08019a30012c4804208016cf002c088012961bac002e184de8001a3e1a4c00ae01db88022823a7a802e80800e09084ef884d4080c613000410802a080055d7ce22c80280806053006954803c0401c4001e089752300004880143723b00028081906300072080020802e3904fbd4809c0800fbb02b19c80120800067080021d2c0bc10010,
  0x8005bf002b8080480804fa9032250801a081174f00391c80c6080634100c4d080540801a23105ea880340ce8e000e623154400788a54040082451260035608001b70800397022bad00f408059d100252c810aab714802500800017ca7358804808013c33b2128800c1b69f00012080486d00294c80bc080086902ce84801808955a900004c800a4cfc5001520800b5d5d9eb4804208000c513a698808e1a886c00122554c8001a3fbd34005a61a240000a080b791001a348078070674000e08042230020608060d500a000c67f53d4001e0800d3d0ac748803a0800083023e74813e05434800600813fff00079880d808001c90b7c7880da4e155c01424c770000020800af3092f3c85140808747000bdc8020081fa330010c4804e0801eef0025788030085d187000208804808072a30038c880420b5c6400dc589f74002c0802b3100079c807808089090003a48052050d600026,
  0x7bed48001e0803d91008ae480081576240030086543500007c8010234c9c002486ffc400260e46f800100e7768005616d9ec001e228e90001e08008bd235e4c808a08006d300766080284e6030011a5dd98c063e01de60001808002bd09ed70806c08003a9005708805e0a25ac00188ec71c002c1d9dec000a183d80003e7b2644001209922000e4083e81300011880340800107080033b0123f1001e03b81400320800cb9003ad08028aa9dc0006260d11400725b7e48004e04ed6c001208001df0099e8801e080ecd70002448004080babf000eac801e025a88009e0800d2b00c7f4801208004cd0041c880540dd3f00166b97aa4002601f0b800300a95b800880856f800060802975015b94801e03de00001208001dfa5777c80060800fa10154b08038080015b00ad20801c0801d0900e6e88054,
  0x80856d0016a0804ec1197400a8c3f79400660851f7f000068804608001bb00e30480f60800481012ab080921a392400cc266464045a0802681003780805a08005ab024aec80800811fe30002bc803a3dc578002008ebe800940806f65001110803e0800025257bb480580561fc00840800a5704b21c809e08007b5001d8080dc0800c916ccd68802a1232ac003c0800f25093e04805a06010800805ee698002e093bf9700000c800e60e8100010075330000e0813429000184800c10663400f0326734006c08003a900aad48060051a0c005e080011908001fd04d1790084114540000873e8b00034187d88005003f90800be08b154100003c800208023e3007778865e08bf2c00300800db70d61648002182c08000c0846cf100013080100814ddd0000f0801e080026508002d7033fcd01b025f554007e0800a3901ff98801a30a4a4004e054dd80028,
  0x8e9c0019c08008690363a880de76ebdc014c080f8210001ac819608002c59482e881b608036af0004d4806608010fd26f07080360aa120d00000c800e0807f4b0003088006077d3400406b903400329c0958006608000a30b7f5c801242f7a800462431440092037fe801080826eaf000da88034080000b32c1c0c13805e050005008004cd0720d0811a048d54003c30522400220a6d4000480800d130190508044080220900e3188046080b73500081c80381306c40054069b7400a6607f680008094058006c08001b10194b080a0033bd000120800c0b0018b486ba080010f014f2880d4066fb000280801c8d016200801e03b3ac0030080023b2273c4803608044bf03cc18807203309c0050d1bf24000c080018d7934fc80720800047109238801208393dd0003ec802403058c00064a4a0000061b5954004603397800a4,
  0x37c44002cc71b34001cb7f33c005603d7f000040812f49000288800c083be03000210800e08000b5a45a8c800c0800a85036fec80040811be700132c804e080015d03d698802a096d8c00244f7784001201db08002a81cc0c005001dccc001c0800161074eec81ce0cb61003c02bcf50000c0476b8002408000c1080071f013171006808005f3009980801c08001af02d8e8816217b14c00ea08000430800071506791400e080013901b964805a0800cc70013a080dc08024f70140e880201647f80018081fd8f000658804608006230ba7a4802c08063430040f4806c08007b50024f48052b461980026080d6af006b44800c0801ad700280c802a096c09f00002080c608057610006ec80a208001af008ff0806008abb001baa688dc01700802327006cac8004080067f0073d4800e4f2938003c08002bd020660801602727c001e032a78006e48ecd40012080175d003308803c,
  0x80019101d544807a080037108006fb0045c900280bbf6800240972c000200802773002200804608052bb007d7c80020b5ed0007c080458f005688800642fbac001a0800b1b00287880580800e8744125882be08015970a7814802011590c069a02b0c8001a08000c708001e7016d850016080dbcb0007f8800e0808e8d0009348024579cac005a0308e000580803d3f006d508018080004907e9c0802403db18002a98097c004e0800d0f124278800208102df00024480160d24c8002401e3f00014084ab0d0000b880160d06ec003e020740000a08075d9000e3480080358f4003608039fb0120d0802e080004908005ab03a7dd0086080052fdab558802462908001020836e710000bc81380800f43001324813e01cf90040808003470d6d8082b20802a9d004d6c8012080058102dd7880103632b800420df5fc002a08000650f6000801a223ab4001e4c7b30000c085b3f90000c88046,
  0xcb51ec001e14db6000180808353004a9080580801efd1440c08038087cb000725520d4008a0817f090002088034080059f003810806e080ba17005e1c801e0800f6b00285880646799b000c08816d00008080052700ad0080704a1660002c0433a800240801ba7006c8080820632c4006c080285100063c810e02a5b80336b3579401460800151026570811808003710df3e0808605717c010c52845c000601b9f0002408119cb000738801408033b9001b4080063c1cfc0004139f1400440fe4dc00123c320000780800bdd76025080a8080008b20b6408024079cb80024080cce9000230803c1e5ed800a0085028b000078801e963f0c002c0208f40010080071f09432c80f808016db00a2c4813892d8e4032813da3c01c4080199325900480b80844ced00015c800e66c700004808002690ff9b0801608000e30e4654803c,
  0x809cf1001fec80261f2b60003a030f3c01be67beb00024075878003408007d30114c081e65fd54c03240800de500405c802a35f628016e2a6e1c00543196a40044084876100018480065e58c00066080004f163064801e0800f170023c8800c08399110000e080b2b7e88c014c080e9950001948006080012517b978802e0807e910017dc802c0807e29000e84801808005c9365d348042cc563000220a77f3900000c800861135400640800f4f000fb4801e0800283842268808c08001c921764080b40800db70189e8810c08001cf7db1408228080006d03147081800c8c700008087da0b000020800c18d108001c08045110240f0812e0800971008204804c0801c4502b3a484c4080007104a9fcc00c03068c0010080004f04a274803608011ab35af9080084f9ca0000c080023900b968803c05d29000120760fc005e080009d333930801a080132d0084bc805208000f108001a302d499009e,
  0x1d5e4005e01e798001208a69c0018210e04017011c82400480801b23005cd4805a0699500028080033d00d680800804af90000a13749c003801cec4000c059164007008048070091ec801e0805a2f0005e8801e0808fb70005f4801e080ff2b00324081523f3ff401e469ab9c000e080003d080035b1096290004080044507065080780800aed0426c080060800db70a631480328e0bd000460ad364001408006f10499cc8052383cb8005c0527c0001014c520000e0802303006c1481980ac06c062408005d500873480161df22000441b7dc8000a3851ac00060f9cd8003c080069d0759c0803606795c0020907c6c005a0801b2f00fb608022080158301ade4801802361c000802c68c00220800883013d2880060800175080059300b1e500549eb4940072080001d080036d09dc81000608031a9007d34809008729b50000e48054,
  0x800ceb5933a0804e040ecc00fcd9ffbc00180992dd500000c806008031db054ccc802026f51c002408f5255000034802e39202800260814999000a348010081a1400380801feb0bab5c803a0801733008ad880f607368c00b004f21c006c0f4c64008803ecac01828780b000a0c677700042082df710005dc840a0801bf7000db88006080166d0067fc804808003d701bc14808202ac18002608003c704586c8094099386700000c80600800b57106adc80080749cc002408024cd041fd480ca0851895000078809006847800602c55d8000208104b300037c803a08125d10030c080a201d52c0074112a44000c080022d08003a100724d00480801f510587d480160800665002c408038389870001e5561bc001218b2f00112044604039808008710331b4837c46e5040150183a44000e080a5530008788010080029503bf888008516068005a,
  0x2c9d4003028711400ae021de800100800823093a98800218a4fc008208000c11167008068080f91100011083e20800a750040d480aa024938005aa3ba6c00220801e170067e0800c4bbe380074080033d0116208064080017f0b9e38800e02578400a80b21cc05322feea80008ac65e80034032e500012040b3c001808016e10865a48012080060d017568801a259dfc001e0800c412ab4e8805408084e3000380804808004630834b080640819993001bd880300794b80096bfddec00122c82d8001e3734940002080004708000a704301900660496e40150124c240028039d8c003c0921a6300003c80320813747003020805e080214f0108548054252d2c00180802f57000b4c818e0b59f00576499fdc00ae0804bdd03ab98802e08199910000e48024180c9c00121ed4a0004407118800c60807f1300083c8016,
  0x8001671ab26080360802065016a648026083284b0008388024a3982000226ac83c00200802e2d019e7c801e0802ba30097a0801e080246b0016dc806c080f95f0032bc80a0080161300b2bc809e0c5350005a080071f0bbd8c82c408662ff000034803c05fd7c0040080076d1a907c807e08002ef01986080600800025166320807edc062c026a080041b052770800c08007f755b108801808149cf002748803208009fd426ff480069c6418002808006df1ac77880200815e3b0025d8801008025e100aba8808602445400e80d845c01340d6f0c024421f68400a20808ad70012188032080458f001684802e0803df300b0b880b6080022d0163ac802e0806ae7016fb0802008059ff000410805a0802b130043e480f003dd740070080081517bfbc820406a1dc012e0802c230025a880820800ae50542f4800e080017b01c9d88022916d7c001a5013200010080062b021fc080260829a530006c4802808111eb0011648020,
  0x80675b01503080020800d03003d7c8018097d6c00408d00240174080001d37a424808c080970d0001cc80ae08004c1003ec0806a0946ec00800803acd0007dc8196022d4001d60810a0f001394804c08003fd3c092480140800515005474802819ac1c001483962c0004080069d00e25c809e19de48005810a658005090eb88016c08058d50008108074080b5e70007a8803c078050009408005ad1713788002255a1c00363721d8003c036f8000c60936c9d0000348034030c9c009c08002e30482c4800c0b694c018e088865b0000a081b62269ac009071a3ac00820801025014c7080b4080008b08003a107d7d902d608030e5020424801a77d6c8004008020e7000c48800ea6df6c002a0806485000d888006028bf4002208001c9147f788006080015d06b9f480780804a4500030c81ce1dc7f000e6023e6c014208005bf074160820c027f580034,
  0x642c0003809419000305fb570003a0810f790043bc8102084a0d100028881380816f2d00034881560818bcb000e948062080011502f87880360905cc005e080090700a95080740800edb00510884c008199f9000708804408009ad006580802a046b7c00b8077ea400320806c190106188072080025f08002cf00895d00221e06f00002080c221000874803009514c001208027550645c88004030ea00050080b14d00920080580460b0007a093aa950000348024080721100b6448018c1fc1c001282d9c000e2b4a0d4020c08384fd00007c80060b4f2cd00000880480801a2d04c8888052d4a2dc002a9ffe10028e08000f1caecb4804a522d60003c46ae58002e24bd6c000209de68000c0814ccf00071080060cef74000408005930029ac80d23000003614808808407a010037e4247640014ba779c0006080018503de4080940a82e80024,
  0x49dd0c0098080452b000d0c8036080018d00c928800a9746c400440812dd300237480d8080011b2d173c805e0806971000b1081f22c2be4037e08002b311fe5080680800a9708204080062fd16c000a1e68a00038154e10003002cf5000c491d388010a0804087001bbc800a0800c9d87b5e0809608013c3006fcc804e08001250118088078080089f0071588056080b713000b4480300800fa3008254804c08000ad0a209c81940801cb715ccd480c0289c2400060809f91005a508004056a78001a08081bb000dac813e081b18d0000988156056edc0360080138b226cfc8046080b6b1001da080602fd1e000146d346800460880a400188a24cc004e77832000080a0190006604a6ec000a080011903fbd0803e054bcc006cd8af84000a0218e80030c68568004e3107340048080f1ed0004ec80d236d1e800180801ae3002c288054,
  0x36ef1000300800265014550801e080247f00f924805a0802e5b000780802c08006ad6ccbd8805a24037c00180800137080015100be35001e0add1ed000008807e0802d4d05957c8060080010f0154b480ea0800f43005f3881b408000350a4970815255eeec00c43df344001a08001c973d2f0803008018b900da90802a083c067000334801608145070033f08062080b25b0071d4803a07d8c800f00805dc70002b8802408005fb00a2f0808008001e708006fb00cbf10016080013d089664801a08006cd014d70807008955003e009e41ab00001080240234880022080dae90018fc8050080028301040c8028143274017aa164000348080014b080016f0eae110014082cac50000b8801021fe280050080023905e598808408004e1a6f180801c08156f1000eb88084080005308000650738c1006e1bf364001804707400040827c400140dae0400520800377024ea080c2a52b040024bd563c00c008978c00be08010e705e8488042,
  0x64fcbc001870958400360803059000ea08024081d23f0000d8812001c2d80026081d84300015480640804f7500fec480325a316000520803a270026f483a4080090500bc8c83587ef9b400626800002764c68c028080040f1333b08056080cc8b002354805a0fef300004080c4b700163880660804307022f74801e448a40008c08083690003e880160802755004b5480501955a400283c711c0026080031306f040800a0b1a440054278e7400b008011ab00cddc80300807bef00515c800a0806d39000390805c080110b0295b8814e08014750096e4803606db90003e08277e1000b5480a805059c016c08444400420801ef7070548805a0804207009e1c8042036b70033809aa401000020800cbd4e080016093649f000024800606c270004202d8940008099822100001c804c0809c97000684814609d5fdf000008804c0807901008700828e082107300011480440810da7002aec8046,
  0x48a900016081710d0005ac812c597ad4000e0800e750035f0813c23e638007408002ab01f4f0806c2c0698004c95d1800036080002f080014b945055003c08010c93ad76c800c08045af00c15c80360800859346cf8804a0800c7700271c8040de1c4402060c73a800540588d000f408007e1007338801808294dd0005e8809e08052eb00224c8052b1d03800ec08011fb0050808298080413f000570802619be1400d210001cd1f946080340802e93003e28800605cd84002a0800d1f061b4880329d448c000cbc040400160800b990093908018080003d0d10408006092bea9000024801428f5ec00b80805b4b002afc8090080246b015774808c075b2c01987f22540090080f4bd00019c804c08041f900c6fc802a0803f3701b8e8809c061fb0001886c1c0028a08111bf0026bc80c008650c00c608006414977e081f20807d0900427c8036080010108004fd022b11001e08001a5008cec804c,
  0x3e66d4002808027c5098f34805004c09c000a0fb5c8003808003c70350c8801607b9e400202937bc00a0046b24006005e74c00020807b9b00048880a838a84800d60828e400bc681bcc001c52e4ec002c04c0dc001608013af000e5880301c61b8002a55b86400c20437f00016080009502d924807a080022d068210805a17eb0401f0080037313e8dc829a02248800aa08020e300112c8198080539f00604480120800aab572f60800408005d5004548801808002b30412988042138b1c001a0800e350884f0803c6aa158002808061930029b8808a080215b025ac48050472c240022080513500dfb080f20800e270358dc818427867c00020800551018e8080181fd390000a1c7a8400060800d8d047c108060275970002a08078ad0027b4803e080048102a02081663371f4007401e0d40192082874500011881ec,
  0x3742ec005410bbc400440800bdd0020448022bf5e1800ae081e1f10002348006088290001e080143b003144803031b75c009e0807c73009448804e0807e6b000374802206481801e00800c735db0288024080006dbf13908056026a7400b208bd535000060819808000172c5290803c080fdeb00304880507f7c68005808004b1041cb8803803e498002408050ef002350817a08056f300041c834e03ef600064099e8800360cecdc00ea08018b9000f1880fc1642e000265cf3a400100807b19003e7c8032080274d0043708006080a2af0040f480120800407187ca08024c76b880022080044900dcbc8074cd6e34018c083efe7000184815a0828e610001e0805a01c0d400d40800cc700dfe4802e0d3fc8000608091450003cc80f0080c881004df481440213e40372bd35d0004a081eb510001fc80400800a490c351c802008089d100080c8034241fd4008c,
  0x80009d07ffe08210080009575b04081be08b590900001c80062c5a7800120cbb94003c09b2c5d00001c801e02f7a0001608004bd003b7c80320800dd5009b308022080038b272c4c800e080006d140030810c084db8d000078806212674c041224ccf0001e02e2840020080b66f00014c802e080a459001458800e0800049032c8c800c0801163000d24804c0df14c00fc080052701f6d4800c08001250ac89c802c0838d6b000194802208003a12e1520c03e34ff0c000a0804d8301e510802c080099b002728807c08003350048c0823008006bb13b26080160802975000da4804ab66060002e0801a8900ee8c80422b3a400062080153d001c9480840c2164000407d304004a080962f003da880c003bee800d60800f170077648176080adf9008e40832406971800103fd548002056beb80016082c75b0000cc8038045c14005a877ec801ea3f4524005002a9140064,
  0x800e7100a5fc80920801343076b808028080946d00039080064dac84001e1c384800502f58b8006408035650058808008080136700b030801c3c64c80014080496900bd1080288b59c0008a6dbaa401040801c5500425c8348080157f1f4204812408010030079a4800e0bcef0001008150b50004b080e00e6b70004e1539dc030c0807ead00eaac80060404500100781fb000122bdb8c000608014e7007e60800208121b10024f4800a08002650065b8802a01fa4c000c33de54001ed80a20001a0801223000cbc800444a054009c085d1cd00012c801427a934001e6e57a8002a08d191d00007480061ea858004808b056f0000288078425d38012a03885c00d220d09003c20802f4b0048bc801e081fa690005508046037d34002c157ea4004001b39c0006080144d0258c0806008005fb026e80801e08001915e70f48072,
  0x96b4c00c8026d9400a048261c01f8059e74019a0a1c38000408001c9017a008002080099b002c2c801808171130002fc802211ca18004e19475400e6811960000a080009508000df2f1f8500bca96364000c0804e3501f61c805a080094f26e5f88004080013d150fc08012080a6f100051c80a8080071f5bf37481041480fc026a0804b0b01841081243673380086080ff2f00037c80120800955003a1880120803b9f013dbc810c0800fef081744808c1b330403ae21b58800280800445080048b0038b900180cb1180096080160f013ecc803c08083e7001fd4801a025b70001222759c000a0800757003588800608011c544421c806c080004f0405fc802aa0d2800054283d28001808001910145f8802a238824030605bff8006608002511c46ac80360803d730038d0800826d2000012080cf9b0003d48004080010101223480f809ccbc001e67c2880082,
  0x809f8900e31c80260610100046080315d030fb480245bd34c0008080333500089c80421950e80022080024b0682d4800c08156bb0001bc806828d56400fc0e20cc0022c6e5e00008bb8df0002e08010bb01173c802a08003fb0e8260803e48f854003cc88814003a073fc8002a36b8ec001e1e484800140801df9000e8080600808bf70002c084080ff410025008009357cb3308014080207d003008815408097f7000540807e0601ec00020800517115940801e08031a9032974803a0800287c592b08018035b200026080063d08dcd4807c071d0c00082862c4003408004d501968c805608006fd70e298804010001cf013c98801208000c101a10c80020801dc50035908042080085351c32c801c080bdbb001f8c800e071fc8008e97f434001e08001e7037c208080080103d006160808e080068592ad8c80b40800371007ac48086080050b0178708108543c800142,
  0x80bfe300099080320870ec003a08001a58cd3788008080040f00462880127156ac000a08005f30df7d080ba08006fb0036cc801a0916029000028804e3539e4000c0aba7c000c0828667000aac800a08021c1043f9880b6150e5c001e080003d08000d304796100c60802a9d05931481a208000e3505d708122dc59ec004e080349d003c1081ae080298300510c8036080add5001db8804e0e95d4000e1c1e90003601a3bc00a00803e5700129c81dc0801f97002cd4804e08000df080056502cc51000cb73b4800120da9540030080f1b70029548022080098500d950801e08bf5550000248026a31fc800be1489a40012169f6800b60909f1300001c80c0080634101037c833a08001e7938988802cac6a3000580803d1b0008408024085b7ad0002e8846408005ad016810801e0868b970000bc8066204448004008016152d2688805a0802b7b00801c80361552c80062020ddc00161df4a8004e,
  0x8000ad18b04080421d8b0c007a04ff1800a202630c007608001e7014b98800611cd9c0018080144d029334801e08001a307a2e08008080184d009010801e0835f95000244803a050e200014080b9f9000698800608038b70431b4801008003b901faf48090097bff9000024819e222a5000980e65000322ab6a7400ce08000fb0138a082648f9eb8005809e4480038080094900569880041dae1000ba64040400800800d8118b19480e8025b6c000e8566d00084080134f00435880045b3bc00024329178000e1aa424004e080df13003140801c0803fdd0282a8809008013f3001a288024080357b0005a0800e02b3fc018a073ef001880809e51000aa08054025da8007c08008f50126c0837210000711f197c801208052bb01c6c880540808e63008490803e0245d4009408000530503f480380806929015d3c802208279d100064880ba0ed264038a,
  0x8061c90010b881181bf0a8001e02be6c000e081386b0008e0807e96062c0142029be001042e665800a8080157f00ed58823a082f64100015482e2080564d0059308004035bf8009e08138cd0031c480120801139251e788028358c38002c0800c5f003a40801c080002bcbf958c018080016f673d28803c7426e000180801ae30114f080060802aeb09bea4802426e1ac00181cec0c00860802add018520806a0723cc002c67367c00a6080006d08001af13ddd9003206802c004c03e18400bc0803aa902863c851608650ab0000c8803008002c504e7b8803408002bd17cdc080ae0809c2b00096c8036081933f00082880aa084010b00005c804c2731a4004e08020b901689080240803821001b488014080012539578080f40801e6d00be9880440c7c90005408001610132f8806ad2738c0008080006d080020904de95009c08ac8c50000348004993eac001e080474d025bd8801e0efebc0006,
  0x84e7330000548006080013905c2b080200ab190001e08002e7012d9c802a2096c0007208036f701222c802a0ab83800347c992000780801525000b1081f208b85e300003c83720800d3f003f18800609990b100000c80320803095005b88811e08056ff002fdc8068081b49700013c8118096594000608003fb013050803808004d50feec0801201ac240028081889500159c801a8c12f8002e0808f3f00030c805a0832501000258800e0a2fec0036b44f00007203461c00d80de794002a0a6ce80036085117300005c804eae6ef002640c72380120478bb802740800265080036d008ca100122bed5c0024098d82b000024806cd6395c00120806fd3008e088012068a6c0074228ab4004208011f510fdd8803c3b91b0002208012790d81ec802408001b700a71c804828fe3c000c07dd54001a214558001c08130b7000cf0805c0801c81070fa88078,
  0x80082762fdc08048b78c70006c08069b5001bd8801408034c9000b50804008001a5080022301ef31005608601b100028480ae05fea8006a08001990f3b1c802a080006b4b7800803c0800c9500e71880480800565015078805a0801693171e048056031658008e080fb7d00111c8198080066505991c81b0080000b6e1fcc804803d524001a0801aab0012c8802a080329902506c804e0823147000ad880541a39b0001608002cf00daf4800e061ce80054082924f000d608052080004706a884804208063f5003b88803c08016ed09510080cc3ed1380054080a9bb009b40800608008c308132481fa08c14003540819229001408803a53703c000e0d9df800180800139015578800c31c040000401e918001a0800265426e2c805a08014e702d7d0801c0245580014447fd00066022844005206d9800048090981d00003081200800b230096908056080079d0127248072029660012408009ef006eb8801e,
  0x8034d301d334802a08006411cd2988176079ffc00060801e3d0ce81080400867f000060608c4000c051d2c004208006fb0dc5d8803c08055000720800e1d00114c816461e77c007c08016d9009b4c803c080269b000c3c817021d16c0334115404000c08003fd005d54801e080169700d6f8800644ea04002cb2cc24012a0815c4100078080620802a83052244802e04b1200014cb68880028030ac8000806a6480196080032b00462c805a48fa98003201b914001e313c4800c00801069003bd881360801a7d0013ec80d408a0a4001c7a50bc006808004ff0262cc80640800b8d00771c8044080ad5f00014c801608025e100f9c080180949b97000030805c081810d0000c8801c08087b3005d60803cc80e6800c80bddd800a608a52ed00008481a08640ac009a08000ef036f48838c9a58c00066080202d001b04805a080033d229cc08040,
  0x8002e32d6ba08140087d600024117c98001e0327c400360458b0001c0ecfb800c008007bb93c438802a6e3db4004208004270d9da08002493cc40006080014b07a450800c0c2858000445c0f0005408148630012a8810a080153d0065ec81d406100c0030b239b4004608004e108f520801e28986c002a080162500a470800c0800fa309b1a8801e0801b31002b2c81be1a464001d40a7b64b0000088318080023302208880fc0a23e89000010801608000c508001df0249250012142ce0003208040f90302a4801608006b9002c708030080080f00981080120825def0001a4806c7af934001e086778002a03bc0400124c470000786c7cb000d8080016f045c6080741af888002a03d93400d80765c4003c1c6f7c003408003c708004bd010a0500da0800b5d2e922080220a2d44002a57e35800240800a7b003c00800e1468b40004,
  0x800aab005e20803c0265c800ec59021000960800407006a6c83480801d990100b4804c08003735c81f4801408005290111d480820800e5d078a50802c0afd6800641183500068c57020002e21defc003850a9ec007838282c000a03f1b0006279da04010008160330006b480300802a2f09dbb4804482b374003a0802be70006f080560812f97003cbc8120080228702cc5c812408226430001bc824c08000e90800223016af500e4085b64b0001a4803c0388ec014c045adc00fa085dfc10002b88014080009502fa10801e01dcb4007e0c6b68002a080925700af3c8090080061f00e8cc80d2737d20003a08007c30987cc80a8083e51300003c803c08002f5018bdc80c602c1a800d208051a701f8cc80020800c2500bf908012085e00f000044802a081bb810002f8808208001e70363e4800c01ca94023c08116f500028c82b804c70c005803a92c003204e1a00040,
  0x65e4c004c08096a900ed0c801802a81c023c080250101880c823e080011b08006ad00dc9900500842eb7000188809c02c4b000d234ba3c00183b13bc0112151cf800b0739fb8000a647754002a08001eb052350801407a738002821b268008a02f1cc000c08001f708006850103750020080ee7b0004b480e4080078d00b0cc800a080044508133080a805d300000c056658009e0a249c0016ce478000080800b152f171080540800fbb0a146882c40801cf9003ac081ce037864003a080d0ab000690800e0f0904001c0cb01c002a0804a6b000dc88060924bb802521a2d1c002c4159640034081d9b7000ce48026297788001008043bd02c418803808c9d800a0045768004e080683f011c7c81ec081dc21000fb48050080028303ba74803608004496a3bb88088080015b00ccd88020081b6eb0010e8800a03138c0032251b000010,
  0x8001a30500d08012529d4c0020080031d080040700478d001e144170007808020270e8420801c035ef800680b66bd7000008802808021e50015d88044080187f05a10080ba02755c004c08000bf3e63c4c0300801f510023f4800208325df00049080040804ccd031f0880681ab388006c08004cf0119e080124d110c007008008694a183481ac0802c35000a04845a1092900282080c091001c7480801d10a4001c3b5ca4007a080139f03a060801211c07400a2080970f000478801e04cdb4002a08201bf0004288028080169f00d4e88008080048100a4088084378dc000120800755002284801603ed30003015ebb0001e0a2c0c0042463e90001a0e3d4c00040a4309100000c800e08061c7006db8802e0801a89000c3c80900e4234000606c9f0002a0800f0b0016448044535c7c01800800859005edc81a215d470004408016f9139aa88028185328004a,
  0x804fff005658802c23bb40000a0801afb030aec802447613c00069175f80018082ca890006a8805412df80005c2db608001808870800040800cb5001b908066c739a401200802f45006e04800e0808fb9008248846208020ed055324800608137530002088016080010d116f7c806e0532d00052080014b02f46c801e0806fa3000f90806e66341c000a08007512c10c080060cc81c00140faab4005208b8675000018800c08014cb025a708096d95b4c009007d5d400428b26000092084154300035c800408022db0020ac806c02e3140026d1e570002846b720005c08232c90000e88046080199701053c803e0802e9709a120807e08000f10d8acc805a02959001c2080065300efec8142020ad801fa03e45c051a138cc000060800ed1148aac800c0801ead00786c802acf3fd8002c1327300010036210000808098f900e5c08028,
  0x810fd9002324800a08388af000330802a08049e1014c1c804808d77e300005480501146f4004285bc3800660800dff1c087c80161c9e3000500701500010098e50001a080844700cd8480ba1c69e8003a080144d000da48086d0c22800101dc9b800360803bc303171c839e03e840017417829801683eaff80028080036d621588817614581c00600a292c00160804ac30139e0801a91d954002823ada4000236f7b8000a0ec5a4002c0248cc0004094c7a700002480780800c6d001404803c08000e912e94c8054598e9c002a0802185001b0080360800dd50513cc8098080642101165c800c0ffb3c01a22d1f6800260800e7502fa14804008043cf0006e480420801ec100d8a8804a080187d1479948132042ac00118180e100104080037102d68883b808026b3001608803208000c5065f54801808144ad001a8480a01c21140096,
  0xada40c02c2029b38007e0800ae51ffb6c802a1000067910f68802008018df062f0880040ee4100144982968006002e278002008007795d54f880280cb958002001a16800242274100084080047f17847880901559d80018080023b0e5888802a08070ff01a57c801808048cd00f7248040081181f0005c4805008007090d08ac808255ecf00174080033b05fc5880f01cbb2801ec08005150bde1080de08005a700f7d48468081470700033c80f2080907300a9c080180800971099550803c08d2977000038800a0801a2d0c66cc8020080001f08003c70adbc5001c080026b08e4dc802c053054000c080002f050704802e0a794000080831223000170806008016d32a1010803c0802cdb057368803c08094b500020080361243cc000c06b4a40048965434000a09394800020822f9f000134800608002a501b0f88004126e4000123d98b4006e0805cbf00a5408172080030501f32c80ec,
  0x1d903400180809311000894800e0800a8110b75880d60800c950019ec80e46b1444002626cfd8007257e7140012088f0870000a080665d54d4003a08000e9010fe081a602daf401000728dc005a080766f00daa0802c08005ad9210c8808e08014bd00101484d6080016100bf00807e887374000c39191c00160801feb00084080080838d7300005080960811821003124801c080307d05030480240f4884007e0802e2d05ff28802c0803d6f0067f0801e0800a970094dc80040881dc700002480b008023270d5824806a08001eb31db9880a8090ea1b00004880b6082665700017c80340e988c00502ad84c00100b71d4002a0800013396c0080aa17005c004832266c00b4169f3c0012da3f9000f40803b1b041928805608b21cf00008c805201a088008c100fc0002a0258d4001c0801f8501bcfc80300555b40104080404501efdc8046305ac002ba,
  0x8383d50001b080060801505004d94805c08000a7023a4c802a08003fd04a37887867d73dc00282e5504005a080015b01399880480805107017c888048083fb0900055880900804109018d68805a0812a8500033c802ca129f4000a0800ce3007428801418ab80004c35953800240801b91000f60810a080489700bbe4806635b840003a2bf14c00200800059050d64802e08005fb099e70802a0801b6b022434803c0801247037f1480320800455053480801608000b3079d34801a0800b89003da080060219140012080127102d7708016083e6a10002f480260802c0f0832d8801623eaf400144cbc64010c0800c2f066564801e0818d3d000bd0807a08172450025548112080160f000a6880e62931c4051a02b8480042080006107641c801e04b8e800080649b8000a09366eb00000c8002105a900018080dbcd005a208022080038b003edc80840803cf70005dc802c0806845020654802e08008e943c5608096,
  0x204a48014802c358002678ecb402161b12e000580ca8f00008080005308003ad04a3e1005208000f1018c54800e13a260000a080169309c03c801492d1c4001010dc7c008a08029e9002af080907a241000260803db5002224801203a8a000400800dbd00ebe08002080197900225480300831d400160bab10000601ed5c000e05c66800284bfa08005002991800f40800aed00a1d08056078c0402ee08005fb0992a881a408001cf01bac080760c24cc00c0080fed70016748060080c6590004ec81ca080021d0c5d80818c371548000a0e56740008086b4910001ac8016039e8800440d48d0006a21417c002408003d700753c800808000c111969c801c027b64010804605c005608ba9a7000050802808003a9247f2080782b0110006e08087cb001004803c54ee1c007c0804ffd00138c804e63f828000c,
  0x800a7fa140008050080009508002a1118d2100540801b230b9368805a0212ec008208003f10beb0082060804b0b0003c480ca0870dbf0001208042286fa40020023d9400160e2d70001412317800105b56a8000c0a95f0002a0800a9f04ee7c800e01ab60001608b00d500003c801e07b048008a464cc4001404abc4009a08000c101cb78813201fc4404ac54a97c00d808162b300141480120813987000ef8800c19b86000281617f0001e90ba3c008a0801231005b8080020801aa701758480de0329c0003a1003ec01160c95600066080317f00247c803c08004c700afb4800c01b974003408098c900207c8012a10448000c088d98f000060801e080597b0026048036049ba801400804639032df8802e1a937c001e08089450013e08044159b78004608009f70342e4803220432802c80800115080022d03a4290018080001f786be882c0,
  0x800125058f3880722f2f8c001e08017cb00be08800c080221b0055b0802608001f712040480420383c000060224ec00120801b7300a6f08094080cb650003488048810d38004202bcec000c08018e51610348078b5fb6c0018bf538c00560bcc50000449e76800d206378c001a080285101c7f0827408167d700028880fe0ccb82f00000480343f53ac00060873927000078804a437b7c00727180c000400800115022440815e080933d000274812c1887f400e424f20c026a080298300ad308028092340004a080373f06376480460802965001da080240ffa68002a0801b4f030e9480680804ecd0009dc802808000b505f904801e080015b02fce8801a0803b5900080c80169a79e8013208003e50a82ac80480800199195e4c8152080096b23d0b08354080079d009628802208003df080058100402d003608443e3000138801a3d69ac0088ab64a40122bf78900028,
  0x11bb90002408f36d9000018803c0801025001110804a08013190067c4812c0820e2b0006bc83ae080016f00e4288178082988b000258803c0800557577ec080127798bc001804916400260800083047fe08028080023b17787080b60804eb3000ac4801c08033410761c4801e0843fe50002d0800e08022f70775b4803a08001d35ac720808008006239a25e0804008052c7010020805a1b32ac01260803f410044a080f219f834001608003a901d730806608071f50002dc802608001cd023188801c7e1f80006e080055100d64c8004b00394002c02451400480daf5c021427b4e400060800067080006d033a81007410001390246b880720800a9f008924804601b22800de0803d6f00c51c800e317a500040080010704da908218373b200010cffa80004808274a5000210807803f60001040b2108007808007550068c88106021b0401ee080023b1039a08042080043f0c1bac8324241b740046,
  0x3cbdf800666493b400180816ab100151480040573e40026080034701d3f8804008453d1000108806208167410010c4801211be8000340b9718003808031f7000748805408018a718260081fc084bbd70000788054080125f0047a080f008115e70001808008c5f6f0000602a50c000c04bc94000408001b108006f700ec95002c08a893d00003480d20800e8f0a78188034080049d026ca080840802cad022c3880448004d002802f2a1000a8080164500810080541cb1f8001a67daac0088080076d004a1c803c080410b02a474816408008cb00709480120536f000ba08abe40306099dd0001e0808bd5005c148066080952d002eb880840805ea5000760801c08f0e8001e08007d3004d1c801e08000c1023550804e594924004a08026ad011d40800c3a2928001c08014b704b81080240803c11061188805008083ff0004b8808e0fa014005c0265e4002e0b72b80054,
  0xc00480056322e1401da080501d000598800a080374f005ff4804e08000a7066a08806c0c60f0001a77f0bc00041767b40072759330001a081407700016480d85bfe5c001ebd6170001e0802d8906d1bc801c0801a1700cfb48002124ec8001e08a45d900004480360802dc7000a70800a080032b00f8f4800c02295c00860830031000608809c080a5dd000e60802808087c70130b080680800223863d80812014efc000a20221fc04ce0802807001160806c080341300347880120800029aa09ec8046080cb9f006b58806c040e00005008001f3610520800a0811c770000cc80729609a800aa1bb2cc003a080139302526080c008000530c4620801e09f228100000c802402463c00660c47700188b5484000340a2c180026081f8a3001264804c0801a2f0020dc801e080022d02d678805602dd4c05a6021340004608022250551f48030080085901158c800e,
  0x8027a7005620802a03accc0072a06f78002a24d6b40052667cb0000239e12c00f4066eac006611cf8800f80875f800281ae0f8008c0251e0000411cc58000203b89c00b40805761000a9c80040dbfe40024034aac0062064d6800a608309c50007148414082b373000234835408057ef0120cc8024030c3c0078026124000808079390003bc8048d4fd1400f4585744009008307090008c48014ac395400280800a13796074803889bae4007c0822da700015c8038080f0e9001204803c080032b00b954802e4990f8000e8e6e340006374510000c08003f11e9968801e082ca13000c4c8006109f70001e2d72140034b7cdd4008608000b308002f501e1c10012073934004208380ad000478803c527fe0000a6e244c00029d37a8000c0801c450031d080a8080f87700212084e4,
  0x716164005208018550160508056080602f00028481240801723002a6c808609dbd00004803da8003e087806b0000dc84c2735ad800d62f29bc01501bf714005a08016a90016c8811008015c51593988064703320001407dac800300808bbb000d78800c028640004008006235316c0803c761e08005a08164ad0009fc800e08055b1005db8803408004ff23cc10800847140000647d26380068521e7801aa6e2124000422fa3400200a5c6400360d41e0002a1d42b40034099430500000c80f0080127d01896c80aa0804067006f10801005e89001b80478a005ec0801fff0780d88038080164f2add98801c0bcd6000183dc5f000020807159001dcc807c3f0eac00060802d6502d948808c08010a5009a908058080042d01d160806608000ef0581ac805407935c003c07698c00203d9ab4000a0490200020,
  0x80014b02cf30801c315a38000e813dc400540802969086a048040087d5490000cc801412610c027401b9cc05f00801391006824803a08d7b0009c0800065062ce8801a0312040022d8456000320801c81002654803c645034001c08001013b5af480c608005ad017340805a081918d0000b480b6081a9450005e0800a0808d5f0012548044080283d0058fc800a1b25b0003e06c61c0012081ebe10003708018038e6000420801f9d0026fc801c4f3ac400240800305648d8c803008021350010d4805690acd002020580a406eacf559800b6080100f00f304804c440994003e0806a8d000f58802408039830006d0807e080f08f000f7c80b8083304100063c80063a97b80030080051701a8c880084162e8000a0800dff00bb44800e10abd8001020e8d80030080582b0099a88002080137b07a5e4805ab316e000180290b00054080118d005518802a,
  0x80030100ad708008353d40006a6c338400bc040b94017e0852d8007e0c1e6c00480a33ba500000c809e082c8ab00005082620801e7100dd7c800c08041f901d994801e08011ab03dcf8804207ebf4009608002dd006138821c08007452cb11080d80803edb003780808a08ff9f70000248024262524002c0a759c003a08001df007b48802c4dd8000006069c1c000a0800119dbd6208012087ffe1000024803e080179b120d4080120807357001364807e08206270013a080360849c6f00004c8096080701f00161880180dea48049011c8080002a577a4001695cad800b008025730013d881e0080099b03dc488172080226700182480200812211003104802e08055e7006918808c0fef5000840f8228001c080595d01d850803608002e300fbac80a808004e10056f48012b6ca30002c3e22e8000c08010251de3c0805e0800dfd05d54c80180803d19005ebc801e080a3e70003a88014,
  0x209a180134ba3730001002181000cc1fcf680060059d18000e0c022c00060802e1f00209080b85430c0007a080010d0184ac801282f888003c01c1900004041fe80006081c46f0001ec808c08020e305752c8124081000f0041dc837439df84000408026dd018b04800e080205f000b3080ac081447f00049880180802b4b002da8814608001a301715c80ea0365680006080560f00077c827a095c869000018802408000b30145808006080833300738c800804e6dc00540802d65003d2480061272b0000c0b3038007c01ef600060081295b002760800e94364c004c0312cc00ea080018d16dad8822e08980bd0000fc8206037190003608001f701c7e4809c0800c6d0090ec811aa65898006a8d8eec00780800ef901dd54800c080047f79fe3c803c3dd0c400e00805a9500273480ae0bc978005a081a4c70022dc8048860d1c000a,
  0x7172000b8080b2130097b0825403a79805b608030d106bae4806608005c900fcf0805a09a038f00000c801e025c20001a080800f007cf480100800b5d0015e48008309b8c001e08069c5006200804803a210000a080013704dcf480c80800b6500180480280800fd900f08480120802beb00a5d8800608039a7000c548074082e8af0006ac801e508bc800040c222000600814cdd0026a080080800455b7fc708006079f4c00dc080002908005290afbb500c8082155d000094805a0a7206b0000088004080025905c34080149ffba801c80800f6b01cb98812c0a21225000010827015395000602a2b3001f81940e000160ed8f400ec080415900535c805e0802065004c20809008024dd074340800c0801a2f16bc7880480812c5300028880321c25a4001c0800257031d948012806f580078080067900c138804206f3fc004e080004728b0a880800800e590106a88034be7d60003e0800d8b078b5c8196,
  0x8024af0575e8802a646dc400260756880052085da010001a4801e0800061080008b463189004821f4c80014023cc0003c572f480058021c78007a096307f00001c80dc1b954c0056051c40004c6e596800540800dd5141a80801e1b1fec006e08007eb003808806a05ee9c028a08003379b3f808114080013302d7588324140b1000040803aeb037788802c0958f000244b86f8004602afb4002a0801a7b1065a88018080bf0b000c4880a80800edb007ba8801208c1d7b00003c80140875f5b000154802a126068004808008bf001f48801008006a300340880f808039e5000e1880ca0801445011454804e080252700790880ae63eea4001e137700002a0800e590183b480361662c0000e116e0c001e0cc05800060432f40046afe9f000063d76f400080cbd340024080020b0e9aec815608003b9539e4080160817f51001a34801a,
  0x8b21480054080c827004270817409135800b8080009d032568802c08000c7077320845408584b300007882280800c950816188074080013d330580802a080068302c2cc80580ba294003e1bcb000072080307d014f74801e96c020000a0f7d7c01800801855155934800c08003b905eca48012064cb0000c4ec7f800a44ac510004c080059900a48881d60823bb7000c948028080008308002b304ebc5003c0801a111ecf6c800c080493d00270c80060800281075600804208009f500f6e480384d874400720800161080046901007900a875e6c80060085155300009880240800d01187910801208006ad003cec803006e74400581d313c00e096280400780f5c3c011a038c38024c08285c1000f2082223fe924000408000c104caac80240811f4b000b6483080806b890045bc802e8b4ca0009608003a90142bc805036a1b4007c0800a31008ea4802608003d100aa30803a64adfc0012,
  0x8020fb00744c817608000bf015808800408001bb3614d0800806ec8000e4085f431000038807c08013f300264082d808003d700bf9080b803ed60001a0801693000c44801c1b798c00a20802335000a50803008000df12e130800e08000b308001eb0e6945001e08059ff005eb880a008001cd67e768808408ccbd5000090803206703c00460a8f000038ca477000780d246000460800869452b44803e085fc45000248802a0825f6d00019c802e08017f5130128813a080a7ab000634803608005d50077a8800c08009a3005410800c08ca08000a02514c000c49773c04c808017270fc23481e6080bf5f0006f082de080a9c1000a6c8022224eb000020805cc3000bfc806a08038c5003e58800208039410005bc80100dad84000e08027b30026f8801605a59400560800f5b2d082080220800b3f01cd6481160956f4d0000108006080ce4d0002cc801e080079f77da78802208001b1080037300e88d0002080314502d6a0802e0209040026,
  0x80013d3663a080ee080003d080052703de3d00081273dc0004080c18d0006fc813408005d52baad4809402d6fc002a08001fd04e7c880120288b400ae0ffdc800443c2f80023e0800aab18cffc80504a5094004c9ef55c001419222400120b2d80006016acc000a0034680008a080015d080023b04e5f50038080047f04ef14804608001150bce5080ea198f240014182cb403ae08016f70027088004080177b014c10805608f884004612bec8006c08006a3010800801e080038f01eb34800cd76304001e01b270007202487c01be34f070033c0f4108001c3bf6a000200800d8700202080061a22c4003c0800bcf0308ec8070084396700003c80540804273013b0c803208084950001f0807208246050004f48010081a663000c24803c080349101394480060800761019ed880c00802047113dd8800c080051702a870807208005bf031b548036080257300204080de,
  0xa4a9002d0090493f00003080aa082d2e700005c802e08000e303ac208056122d34005402bba400123657e8003c08049b5030fb0800a08061390018b4806cd0337400448f5db40016111390005416984800b0086172f0001b880820804cf300099c830e09e018003c0a6510000c081f5b50004e8800a15fd8c004e082d1fd000198806c0287d000021b6bd400060e7580001e0800c89181ea484c80800c9d04b3a4801e08405fd0000688024080463d00c550809a080f8ff00207c8012080006108001eb02a46900020801aff005ccc801608026cb0159d8805a080047f031884800e87591800062c5234001e49faf000c4080028d0ba6a8802a2e9cec00aa49fea00070ab708000805f888000460800287014d2480060800af107d178807408183b30007008006caf2ec002a0804429003be080ba042eec0106084c6003d2081ebe70003e4800e,
  0x800223212aac80103e77a4003208006ad051e0080660aaeb4003408030cb053e8c819a01ded800720c59edd000004818a0802ecd000ea08594080615b000528801e0654b4003208049ab004718806608012bf002cfc804c08013eb004b9c8056a9f34800100800305043788802a7c4b44002a09990000141e3b48000601ee9c001e0801b4104e1108064081d27900061880b4080006b0800347112ce1002ca79f08001e632c4400420800745011fa880300800bcb027568800608013ff01ef44804e080109d293e40805a0800565b4efbc80de0210b0001028000054eb1f08020080270004201e2b4017208001856737b88002080152509914c8076080872f000228800cc49500002c0808ce30003c88010a70c8800aa0a2476d00001480a2084dfc900011081ea080067f01f1dc817019d0fc0064078ec4001201cd70000e049964002a2813e001e4d30b1800b4,
  0x20518005a06d82c00820801f4900ef708038084e0ef00008080b208006cd003924801e08004cf163da0809808019a904d4b085f80804ffd000540802a080085f00d254807e02067000d20800517008b74803e08000c1a16ed0802e01e2f400181aff1c002439eeec003e08000c5035c00804e3ab944001e071a68001e20ae44002a0287f80036ae1694005808043eb009d14800c080083f00d2e48050080080f06454c80180807edf00c0f4800a080033d03fd8080c00807271000f0081a44cadd805ae757cb4006cc1268c0030080205f08efe4800c0800287d875a4801008103f900096c8020080bd8b0037648022d1032800360a79ac00ae08002cf2af660801e082609500041480260800e8f007738805808011c303949880cc080748900c0908098080abf50005e0801038fb80002c08050c9000ab880600aebc80030058a18000a08029f300098480060802737000ee88032,
  0x818f9b00265c8054081c07900064c806c20b054002e0a4e38001e08001910b1c6c806816c244003a42466802f006ffe80028080e005000dc8801e0801f1b059b44808a2d142801703362a8031c0800fad00f150801e084391b00042c80eaaa6e2000481ae9b0006c0800d8101b6d8805608015b531c33c801c080090700c1ec803e07f2f800280800a5718ec5880060802f2906fc0c803c08000130c56348050b13f14003c081dca500008c800c0800083040ff4805804acf4000205dc20008eb8fd7c003208001d30f466080720382040070065ff403f230fcc802520ab38c006c32a75402500e69dc00c803cb5c00360805ed90011208010080000b151a40803001b060001a16363c005a8413a800640822555000210803e08050d5000c44800a08008db0fbd608030090540002a041064002a080ba0d0016c88038,
  0x6a4c400600444fc016e08a27cd00004882c4287010033c084b001000078803cc3d0200002080707501775c81200800065158f748030084edbb0001e480600804bb3041134803608a55000460827cf500039c80360801ab9010bd88024086caa90000308018088320002408005d113e2e8809208000e3024794803a0af2000002080015b03bf4480363029500034080332f0024188026084814500004480700664a400b60800653bb547080e2080013908002d701074d019408587830000ec814808001330ad19c800808204890003f48072033be0008409f8829000008819e8a3a24000401be6401409942ac01ce1beac800221e72cc0054080040700f06c802a080477101b228803608015f70316ec800e081ff190010f08088080008b15bfa080380217100028080b76d001620801208010510340d480480e2524008608002c53f0aa0800403dae8002433b8b0001e58821c0098,
  0x8004d50073e0804208000c5017ba4803049551c004e08000970441608026030a7c05b00801e3d0b0c7c81bc08000ad36b4e4800e0fa3a0001629d84c008c08006f100b5ac80a808004d508009d9002eb500303a3b1c00120256280034080229f11a4e0805008000b308000d30c6341000a13608c001408002872e61fc80483d109c00be0802a13016ae8801236f6b400487b165c003c0800b9b006294801e0805713000b108074080032b08005c9009659002408002cf008da0801206c07400120800301010298808e1dea4c01880811e99000734858005f4cc008a306d08009e063e2c006603133000840c72e80012534cc4001c080be93006ef4802a471468000208167270002cc806c0da714002808000e908004eb042c85003e36cbf000760eea34012e08004cd004f288010081cbaf000138802a16407c000e080de4d0007e8800402ee3000681709c00046,
  0x80c17b000134802acdeec00012081131d00014c8006080008b0800161051411001c0800409041a18801202af6c006c5c7f0c0066080092f9c09f0810e083f6f500038482b4064f4c00e20574f8005c04d35000340802467071da88002080038b8b00dc80640866c4003208000a305fbe8803a05d45c003228c5a0003c058c58007604c1940044059c8400de142be8030c05a32000f0080008b080059f01fb8100303caa200022b33154004881caec0012050538000610f974004a080064100504883840800cb900ec8081b01390a000cc05f31800060803cb50038bc806a30cd98001808013eb000e5880181f1868005c08098a7000190802211c49c0036024420006015c96000080b1af0006c080055d005e8880287a08c8001808002f501297880266f401c006a0821b5f0000a8803608003590a65fc8006,
  0x800ec3004a84801008851e9000024803c05672400fe0e1b50007e08042b5002c3c81500c66bc005a0d1480000408347b70000a8800616070400900801b7f001674802a0801a170879d880660833cf1000054801a08028130009c8805208008410071ac82f6028b8802440ce820007805e050002c70ad0800c0a00a9800b29f651c00120800241063c9081a608076850013dc8010080006106cf54805001a54c008411bcdc001c5407bc001a60b4d000300d5e50004603ee44000c0801e490158f4801413a26c00e48cb034006401fc2c00120573f0004a08027b30795ac801850b594007008016a90065f4808408037ab0604a4803e087548024c082e8b900049083b203a8b40086080f0ad0001008006175484001e2e05380010026928001808000bf08000fb03a8a9002408073c1018ea080060800293040bb48080,
  0x8001a30441d880260c1dcef000004830602f6b000601025f0003c08036070056088016081e97700021c801408004b1002fbc80640344f4004408011470c598480f034f424000c0801d8901acfc80220f6ee800e4080135d09d4108050095b30002e0801bef00285c800605578800380812fb3000398821c0800fad167d8080d605250c005631b93800180ceee8000a08193c003c09570ab00000c800e079c100024c555c800400a7c28000c080023b008bb080181ed8c00014080006d6efa08804c282a80006c0800be140b67880200800dcd009b7885200428280008c490280084102bf000300800a3d0b0db08022080222b00261c80da0804f7b0057288024033d90000a08193790011f480320808699000298801608005652afe7c8026afb98000360262c4001c545a9c00de08031270047a080140802b3d00f27880940800a610310b080b6,
  0x800595b29c8c808a080377f04528880060703440050080b213000754802e168ae0005a08012410a9dc486080f118c006034414c001012dfa4002c019fcc0012080048b0083c0800a080025f015bdc80420800bb7002658805a0800083043dac802c057be40256080018dbcf9d0804e08002c506e9f4802a195f00006808005ab06d6d080540800313015db88034080020939b8e080c8aeee30007808006410060e080340804d8d0352f8800c6d002000240800e17003a98808404599000243bfe68000209f2cc007608012b303e028805408013910026d0805c133388000408059d10006f0805a1075bc007a063218017e0800259080042501220501d4087765300003c8072229500002609acd7d00001c800a0800355046020803808016a921dfd08172080e5370028a4826408024df000bf4800e08548ed000248803044d6e8000c080452b001b10803621d124001e0820f830003f88070,
  0x800617002a0c8096082aa81000060807e01f104005408448c000c0814a4700032480ae170bf800364f809c0096024c9000740844d9b000038804608000e509a5cc80c80f2474016030339c005c08031030023fc805208009770081908054080472303dff88002037d0c00300806efb00054480e804950c009608003b9022b788138046d580020084b8bd0000688006080edd7000e74802a184948001639a50c004435f5cc00c40687b400780a4e59300000c802a23449801ceb1cbc400921fafc800240819f150015d0803c4ffac80030236ff801cc294cc000ec08024bb0006f8810008028610055688104038620005a505a74005e44dd500002080259f02e7fc8102548528003c0316900222a449a400040801b590029948002080159709c4a080288bc3b0005a29d90c003e01aba00052,
  0x80018d134c00802a080cee700168480164f5780008c045428003ca49630001c080064d2a72a8810e080266500ae3c80e6080028d00fdf0801608000ad6237e4801a0800d8716b6b0801e0493f4003c41380400beaaa3c001d0080315d0025a0803009fbc0004c33b1d8000208002ef037334801e1e1a18010e08002d700fcbc811201d9280018080f93b0003188144080cd1f0025b0809e08018f50139fc800c09889bf00001c8010084509500011481440674dc001a020740013c08075b5006c788026080041902020c808a08009c786eef880340803491003f00803008001512d8520823c02c7e801740800355046cc080281cafd0001808005110051c080205aa780002208069430011c4803613edb00014080055d0512d8827c080290300083080100801d3f0020d0828a0801181003a3480160801b470ee7708062080008b08001cf08acdd0004080441701d094808a08004277d8d70805003b7700082,
  0x80035f004ce08098080657100053085a008014e7108770804672f39c004e198e580008081313b0011c8804008004cd137bc8803c0841b7b0000c08012080326301bd8c802008058b500586c801608000ad016830800632fc1c00123c8a00002c2642a80010081878d00010880146f3d600040080099b004fe0802ad0506c003001f794001208032f90009d880840804357003300800808000bf0800295014a5100d2085f34009a08002930a2ca8804208040bd000564802008004256329d480b249b150001208005db0148748050083693b000094801e080024b0cceb0802e080f367004e9c801a080e3690038e08004387df8001e01bb7c00860801cf3001ab0804608411bb000054847a080ec1b00045080c2080013904756c803408008516ce36480ae041d78016e080002f080043f07abd5017c080010d0100cc8046080283f05827881620800647340f8c80060fbce8000208006490074ec805a080035b04dfe0800c080e2870040788024,
  0x80143300206480602782740012d90860007201ae5c01c40824540046081ec5900166881580801c3d00b7288006868e1c0072087c62500009881540a2360005048000027214f8c13608004c1005ae4803e689278000a0801b25000a148018155e740060087ea2b00003c800e0800e27232ec8800408003d103c750802c08d28330000588034058bf00080084088b000070803a01bbac000c087bae7000054806008024190c38c482ae0a530800ba080425b000d34806408051a100a10482a8080014b0172b482e8080060700f944800a08000c103cdc8804a21547400484bab7c0040127bfc000807a0540006036bd8000a23fe5c00660804325001c98802050ac680028081d6330001988066080d82f000264803608001cd2aa6b0803808003cb063a4080a81c18f00060080042d01ff108004037998001e08004a9304d1c80246a51ec003c08056d50022bc8066,
  0x800b3f30e63080100800ad904a250800e0540f4001c08008ad002bd4802602581000a60800209007d1c8014080294703d36480040255cc000c080006b040e0c807801a4b400082578c40046041070003212115c002e08009eb01a670801a0475040064080026504142480440804f490044bc80820800067080028d14ad690018080006d080018d3c62290042aa910c00d40822fe10002bc805a0801bbf004448801208016eb1fcd0c8088080e2c10007148456080076d0064f88240080025703694882a0094f38003208f7340042081399f0006b0800ac2ecbc000e1fc0a000120841fa10001048012080016100a298800609191f1000044803a87628800b6095a97b00001c8004255474000e08002a11f8e7880780f11d8000c0800d3d010280803ad4544c001e01dc7000fc08004a938e2d8806e0800c11227344802817d12c00e60807e610008e082f4a37488009008023510008c8800a,
  0x1756ec00506cad2c003002b8dc0082063e880018080074b151a888030082bb9b000078801e080048b00c33c803608001fd011340801e73aafc001a08003fd018d30801219cda4000a024dc8000c0800989afe600806256537c00460823f7700009080660802e0702952c8030080991700630c802a080079d00af508098082d7e70002008538080ebb1000b708024080052f4801c8807808a2a3d000048802c0804771000e00803c7348e800100810dff000fa8806202c2c400301ffbbc010c7ad87c002030f584000a080003d6617288054080060d0114f0800e081242d003e3c807c02273401c803864c000c01feb4007a0800c9d079d8080280a0ef00002163b1c000a09bef800382c7658005e080036d009e4c801a687e780028080d195002e68805c0938e050000108012080004303c8848108c29ef402ee01b9a0043c08030e5008448802c,
  0x81262b000e88803c08001af00a5f0805c0800f95001bc8807e08165c015008000fb3a32148036095f571000010804008260530008d0800c08008ad001a2880ea0802e0d0094a4813a0a3af0025eadf914002e08014212305088056080b639005b0480b8080fb4700237c801a731e28039c9ba950000408006b90b8368806608001e7013f7480320800649005a28800a0e4264001e080004f2bac28806c080560b0007b0800e02db0c003008029e30006a4808e090218b0000188024080014b07299080a4080999b00b66880640606c000840806d3f02029880060807d4d000d5c80300ddb2c003202edc80048080013708007cd00c5a9001c080004f2de4608020080031d51a9a080725c8f4c00b808126410015e4807a01a338007c1a6ca00030080fa5b0042c080127d5adc00f0080085906de84806203ec08045008000c501949884681bd078000a01d394000c089116b0000cc801469955c001c,
  0x8015f704a1148058080a3a5001f7480a20808ac70089588066551ed403d20f29b8032a0811da100012c800e08026d500792880062b46d40016601fe0001a66da240066080011b0150e0801e08001c90d95bc8052080003b6cc6008074080044304c168804208021f108341c800a1fe480012c0ed438004206912c0020083a0030000ec800c034fc40006080011900f140800c0a010801420801b470008f480540397d4000677f8b00026080d18100013c80d20800425083000800c0803d37060fc88072096da3b00002c8036064538000c5fe280002802c0d001d04f40f0009a08040a900081c82b20800727368d48812c08001cf00b4608240080013d01faa08002080164f0374ec800c0670640084080106903b734800a0800b47009048801a02d8fc001824c8d4000a094cccf00003080082db1e000664ecf2c006008015c50aa3d4803c255db4000a,
  0x887fd90000cc800608b128000e08429f70001ac801c08029690171b4803e0803167000b388024309ad0004608019990597cc803e11c9d8004c0800abd020cd0805a08331db00018c80480800623070fbc8030080125f026e14804a0804e05005ba8800a14ff4c00020225e000c6297f440060080260b00238481c88e3bbc0300cc57bc004e080245f03cd48834810f108002804ea9800aa39c2a4005222053000660800e3544f574801e0499380090080b23f000a388020080022d525698803c024c7000a0080042d5822d08066042084002408008530283ec800e0800ad9001840803a080253d101d3c802ac1a9880006080037701a19c80720804285045468801421ca60004c080a29b002ec880020801a17049ffc80460802851013e48800202dc5c006653b4680154394bc00012107ff4003808076f100182c81860fb2a000d648aaac0044,
  0xba2cf000e40800c83254258804808273c70000c8802209e88c001808000fb01c38c802469786c004a02007800160801169008034812c059f4c00bc37e19c010e0800ae700245082583ce720007c2effc8006608056f3001ddc807e02d1e0002a080003b04020c8048058164003608041f3004050802c08025270291b880780329f80010046f98002408001997502a0801a08001e7183fbc804e080344501565080ae0802a650034b4817410537c014808c949d00002481b808020b104bb6c80826582d80012080007108002930610bd0078089e77100003c80800802b970cb05480180b2d8c002a08ebbe3000010807e03a0ac0064080022d008124808a02c5c80308180488000a615a8c002c03bcb400180363d4000a08c748002605ccec0046091500001204e924000605bad0009e0803bf50075dc800c08008a500365c8244,
  0x80094f00e93880100800061080014b0bca19000e08000e501682c80b808046d3019a34802601abd000300c6ad0000608005297955ec804208259870010408016081fa390002f4802635ecd8004e25273c00360736c000100807b17003f60807a080033d006f04801209d225f00000881f008022db0019f8803808590cf0000288096080474b03d75c80160263a000120805c330003fc808a03a8d800fc0202b0020a08533b10001d48114080033b0cc2ac813806f14402000e1be40052084d281000060800e08007bb176044802a080037720ee50803c0800d0f02ea68801e0802605000794803408007ed00231c8014080055d02a8cc8024098bc400043e6844004408005b307a51c801ecc72980036080041b30817c800a082604b000d3880e6083935b00004c800a0800c073d7d78805044e958004c20c88000da08002810065bc81ce08001eb0075d08016080595702607c804401d524006c591bbc002a,
  0x3036801800802dd305c018811e529a7c00b64e3920044808000f13408908006036b04000808035e70603ac8006551d28003c861ad000ea064dbc00a208043e10003b8807c0d2a20002008763370000a080120a87340060031b2c0006080042745be10800a4740b4009675d050008a3a0dc4000eaf508000281caa90001e020cac02f602e928004e0835df700073c80221835b8002408008830428a0805008040f90004c08016080003d08001070f5c950066080980b00019881b0441348026a174ffc00ce2555d800dc11b8c0002a08206170000b4804808003370048b48006080019902031080920346e400ba080f4030067e8800a080056500936c80200d699c001e08003fb01260880481489d800180801069001a7880360804021007f54801208a2d850000288036080417700346480b805565c02540801a510009a48216,
  0x800065027fb0802a08402250001b480c40964fad0000248174080305b0275c4824812f76c02b65b9290001451b39800281828680024a66230000e8bc654000c27284c0046111ed00032081d765001a2c80b206640800200c6278003408072d7003c6080260804d1b000e74803c081c97f00008c81bc0bedbc005a0811a730008b08004044268002a080252702d99c809e60087800be01f41c007a080009708002dd0f557901b60801085000e3c81960802a4f067b3082520ff2ac002a0219a8003e08a13c003c080033d00bee4806a07d6d0003608047e10363b4809805ec9400be080063d004b48807803fc18001e94f8fc001e113130002c0476c8000a057234005401c5cc007e035280007211bb6c002604a47000cc05bf7800180802a6b01b9e8805e0379a400380804369056174802a,
  0x800611c866d080f21ea994001e08003cb003eb08084083ac7b00006880300ab6e79000008802ed6a304003c08025cd01c074800e080037302333880a208002390882c480be08054eb00172881d0080023b03341880d80bfa9800cc08000b301fa308168780620004c080017b68989880180800653004338800e5788cc0028d6a3ac002608018d700dde0800c026a28001c104190003008000432f66d08014412748000a06a77c0072593970002a080008302a78c80ae06312001100c788000a0080082107ddc080aa080005908002e318aa75019c0800bcf0fc12c8138080076d01df0482b82c8cec019e989808003608114c500011480020800f594fe36880360808fef000cdc80b40801c2b05425c8042082d5dd0000508022021abc001411d7040004d81f74002c3e089c0028100002b080006711baf5008022390400540b54ec001e080110503d070802299507c003e,
  0x1051540018580acc0070a435bc011c080f1750026a4801e0802c09008c688006082fc9300076c8244080211310719c81520802a83001b7083220c786c003e080052700a3f08096080035901669480240e1b5c01920817d0b0002a8805ed6b26400606d1d0c001816afc40054080091d001fec80369417a800c60823c570012fc808459a99c00440801b3b018a9c802a1baee8000608006170245b480160809da9006db080140800cb928ab18805e21c594000e026ad0009c0ce758001c08002239507c08060030780000606a5b400180800c950127a4816a06cbb000f00803631068dd0806622b52c0264081244b00151c805a080dc7b001508800408009eb63dd40801e08002b3459fe480364d74c8003c62eb6002a608045a300a88481fe08010e71f3308803e0828d5d000d6c803a0800abd0018d8806e9b7224005e080c96b0009308056c7162c000a,
  0x89cc41000038818004af780118080061f00a518804e0817a5300083480442dcebc008e080002f080010107f5a900503007280022081ba4b0003e48018080831b00147c8020080562f0006f4837c3d5a8c003801e7f40046080a7b10068a0805a5efcbc011a100004340a718804e7f08cc004a37daf800600eafb80024507b00007e2bf46c00a20841a13000040804802f7d001084c042002c208095e9000e04802c4ee6a40022080000d080011b2d6001002a080289700072c804208015c11bedd880fe0809535006dfc81980aa674001c52fb84003e08021fb01e9e8809408001a5c4b4e08054080a3e5002d1880540812a5b0030f080422d0954001e080296500dfb0804e0851c7d00015c80d8bfd9e400f07098e400242bd0ac00300800f53002c64802608031ff01b35080481542a0005208006532389ec80300e29bc001201dcb8005008007130023788036,
  0x333aa8003608002ef0442fc8054081f5dd0008248190080089b00b13c803002916c006ecd84a80058080263b00661880427b1974017c08094e1001a84812022e01c002e08017b900ae90803e3d723c000aa2f6c000fe0811bc7000224803608009d9001f78802e09b6ac00860800d3d049db0800408039cd02d2288038083d19b000088800a0802beb008634809808013eb001fcc809a08132f1004200826601d62c0130080201100f6e480142d4f04006a08008a548490881681fdd4800de0801ee3047e14800c0801ebb110844806e08029e30afdd8804208009070214ac8004080f7ff0018fc8096080015b085e60803008007cf051cc080680804b6501aad08060069b90005208000f1080010f437acd008c080078b06320c811e080185501be2881ee02166401960c4290012205b5d4000c091b96d00001480280800b11008a0c80020801bd7196f00802408005d501dcc88072034154000a0eae400074,
  0x69e18000a9d40940042038d60000c044f280084d8444004826a010c0004080040f00411c801e101b0801d40800cb587717080020c7351300000480160818cfb000a2080540d7838005008024190008688054080094942a3908024080148d1051b880420fafe400880822cff000654821c026e44029c01ff940028080004307b3e4802c05bae4001208000350a15b8802208065390009cc80624aa370004603e844000808038e3055c6c8066080006d1fd90880063899b400a2081bd6f000578808e080101f001674825a080655700155880120801cb70038d480060b08a8003608005150094b4803a0800a750434b880020332e40064202b24007a5366d8000408001010531308054080c7570010f8801e06f63c007807b36c002428d1b400de080033b11050880860805aa900e5fc816e0801c3d00cfd081c00845f950003f08048080055100ae60802c,
  0x41bae400a80e91ec003cb5589c003a0ec340025ad8ab4400300800e570078d480421251c8001c0da490001e099b3b900000c800c0832ec1000054800e3d5880005e13f32c003217252000d009eac0008a02c1240048082490b00030c83987ba304021408147e3003114816aae3d9000542bb968002e0554040026108ca0007808e150001e08059db0004ac80167559280044080d0e7001b408010a3f86000180804fdb000750806c0f3b88007a01cb94008e080ea19000be880563265cc001c080266f036da4800c08003a12d936c80d408066070046ac804224416000280800b99004d70823429971801e808121750000c8803c0800959cf6520804e541084002ed53af80008065b18002e080035f007a7c808c057b24007218bc00000c0800dc700c86880723b980c0006,
  0x80c0d9000548803408000e5227550802c083345b00005880b82ba8f801a0080276b07925883a8080465d000f3880d80b1b9800be08083e700021c803c038e140032034f3001900800617111750801e0800d037db284801850727c002c250a24001e1276d0002208004812f825480480f9ce40012080144519bee88042620c9400421c8cf000261a01f4005a0819dd70002f0802e0800fad008fc4800c0800065080052903dd4d005a080021d128fb8803c1f5bd000f20800b892154ac8052087df8022a08060790024bc80ea080634f00098080100800fa7158520807e730c5c002cb93a2c0016080031306b760828a08004fdc8b1e482f208003e5108108803008021af0009a88012080003d21e88c802a0801bf701515080060de56400866c1e38000c0820e550002e08072080410b008f2c803c3bd49c00340800ab596300c808a080181d01ea68800e080d9f700023c802408003010800329009ae50054,
  0x80567500ddcc80360810c190008088040082c9630000d880b60ae16400a80801b83003adc800406a59c0012080099b087f00802a29bfa40066081bdc10004e08008080316d000610801e0ead040028080030508004eb01389d000202df4000460801e2b00261c803c0826413000174806c0803f0d003a2c80242904fc003812e16400640812d2d001c4480c2080014b0454a082da021d5c059c080141b022c94803a08004491d2b008002082a35300032c804c08001fd0159b4807a08055790089b0800c01c1f8000408008cb003a50800208001c9080036d00975500343c633c002041c7bc0028031b54006e1bcaa800402916780006080187d115f748024080098500623480020837c450007a0800607958c007208013f3271850802808025b1039f6080ce0800407080057700716d000a2c6df0007408039a102f7b880040ad1c0000c08285c500007880260955cc000c8540bc005a09925001ec,
  0x48bba000180830300006080580d0016548012335240001c023d48000c0479d0003808001cfab5600803408003d70112388002080534500493c80100809ba100c7d4800e08004c116121880764d79fc000cc7a694005071a56c001c0800593018eac80a815ef3401b8080028101933c800c03c58c0612310780004c055578009008017cb260f58800619e4d4005038e6cc00b409301c000a0c3960012678f0540080081b6790000d4805a080048100e4a080169f0f8400060213180008087bdb5000178801e94b6ec0082168fd8001808000e30605888066112eb4000608002efc5c97080a4775918004e0801f01000e54805a08006b901b928801c08005b3007bc0806c080110b01c3f8809c5aef700018080002f08000b3052b0100140831c510007e8803408246f7000e1080ea0800b1100bb2c848e02af80018608007d311f59482d0,
  0x1ee6f001c00803cdf004530803e0804c5700053c80040800c112943cc806c05fbec000806505400581202ac007a5fa640000a0b9d0c00d2080010f080023905476901d02a879802ca080037100dd5c80a0028b0c004a0bb400001c08000df1d6a78808008062ff000808807c08002771a3190801e9c36fc00020a3b843000010801e08027d103536c80960e3428014e081d5c003c0806193004374807a883060014e466c44001409e2840054bef61c0078054b5c0024a8ba9400ee0801f4905292080b49115f800260996ec002808043a9006e64800c08004b19a24448078712b84012e080ec5d0009b88252086ebf100007481900803577004fa4800e083e15b000058802e0800a6701a6ac802a0800119cab9a8802608009c71b2e9480160800089041af08008080193112cd6080060800257080048b007b6500822a285004f409fde03000008804608001670126cc803e,
  0x81152d0001cc806cc9a0e4006a080002508001bb077d19003c080017f080048b018811000e088e75f000094802a04bc800022087ebab00002480d208003fd1020a8800e080276d04de9c807c44295c004205b200000ebc13c400820832e190007e08038080021d0088f08034080326f002328805c080116f002570800a08024d706b46c80b6081239d0004d08180080abdd000970800406bad800923f3ae400420810567000520815c0804c01002248853408014b72a40008006200b0c009a0803f91020dc0801a02c8e4007c0315cc00ae0801e8f0f1cc8803c0815511000e40802c34fef8009408021c70012c0808a0804d0502befc803e0803299006590800404d3b80018080015b01bca8801e033384002c08000430800059a9d89d004608001610377e88006083fac70000e4805c07680400841df80c0016088560004208005514dd4ec8062116be8002a21b59c002a08008dd00863081660bf43c00aa,
  0x8a20050000e0806603707c009608121b10034b881006f943800360800923003564804adc9be80022026454001208005cbc759c080aa42881c004e07d93000be080100300141c829008c27c00603ed08c0046080132d06a33880121fd7fc000e04fc88002e077ff4005c03523c0046081d471000ca881b8080044549ba88830c09f88000a80804109020470800c0498b8002260ac8c00540819a4700081c80c00801d630026ac80f825873c00ba141218001c046830002a0717540012100006b1b07088038195ab800040310e0000626f49c0006081e967000318801e0833ebf00005480265e74800048096b8ad00001080100800047078ff0805a021354006c08000a72b257c801808002f900bc4c80f60800db7002b3885d808014d50118b8804c12b2e0004a080013308b5d480041557cc006e83bec8002a,
  0x801cc91246308022080043f313434802608000df0b8600808a087598300013480960800287205540801e162a340010080112701c284803008011d1001764807a08131cb0000d08178080004331ae2082600800edb007de0816c0807f87000a68803c080f6cb0009f0803c08001b1147588809808002a50061b8811208083410039b482ae080071f0059a880882d71e8002609646c002e0815fcb000b10804408011a51a58b8801e08029870446e48016081fd2d0000c080120806c67000444808008182710000dc80040896dc0032669e9000640804f2d00094880c6080239500e67c80085257c4001e08006bb0157708004080157d00a278801825c1e8012801e128006008027b3050bb88084081196b003c4080ca3a038c00aa0803c8903c638812c091d8001540807f3d0017588360080078d79912880380925e80060080136d23f75880280dcfc8000c08072a300b280801410a9080030080535d029ab8803a1d604c01b2,
  0x806c5b002aec801c0800de701c1c4800801fafc006a080597502dc18801e096b340038080096b09e1ec801c080191514259c80a208029030c6ed0802c080004708001b10376d9001e08010c9002ec480361ef6d002ca0f27d4007801a78c001008590ad0000e4801a0801d63003178807e3fe15c001e101800000408001cf22354880560d4b840064080d2a30005dc80120802c9f003360800e1cf75c0010080326b0788f480782d0a5c00380800443007564800408002a10800611006bdd00060800dcd006f30804e20a4bc002a0806ffd001440819e08008a500c30c80420801a2d02a000800e075a0400340d6614001e08005cf0d23c0808a0800151012aa480ba19b5880402089831b0000b48122052fd0007c01ec78007e080062f0092f4800e019f60006a0c3654004a01a5d800a027e4180038080006d08001c11ffe2900b2d5444c004802e3ec00442bb674001e,
  0x605c80004322470001e0b931c002666339800360803d0302ad2481d40920947000034804e837fe8002a612dc4002808fb59d000024807a0bf5c0009a08002238321f48006080138700d68080a80844c1b0001b0801e06f36c002a08030e5060f6080600a0320003608003d101e33c80922ee37002100a7290017465673803426cd92400ae0250b8002290a674004e4b35e8001208038210006b4801808004a3009d5c808a080c24b0001e0805008003b3597b8080760935e3300000c800c08032a706ba6c802c08005990b6374800aa44f9000120806c7d001044804e231810001408ae33d0000288028100001d34c308808c7c81c001920802acd00cdf48010080565f00134481a008042d3002c0c8076081577b0012f0800608008330038648048080a4c300021c802c08002230d511c80040801df90ad3c4808c0510d40112080133722ee8880e401bb7003fe,
  0x8006fb1069a48066088aa210000d880500800c251b2ea8802e080f9a3000414800c0800d6900a08c802a05ee30002002c69000540801bd7000e488268081ff0d000138824c08298e5000cc080421ddf540060068724004407c7fc00240742e400340878c970000b4801e0697f800801315e8000c095e7000400800515007b308186022e3c02b2080001170f500c04408013df24c538807e080f7eb00054480641700dc003e080160f2416488018080042d02aa18801e0804627001844807e08002ab007df0803a68555400b0080050b00fe84818a080015d03dd58823a182eec00060800d2b006eb8801408096a1010e40801e40f50400240228440078aa611c0052b455f800780800943cd49b882000f37480292080580300044480c602d7f8000e0801a3f0e9054801e08127d30046308036080395b007c6c800c1281940018180f6400240814ffb00067c804e,
  0x70c84002a0b6a7b900000880040804fb70048c0800e083cc370002a4806616206800240800f430011308028080041950d0c080440811da1000188814408019db01b290805808056f300078080b40800925017e088084081cbc5000090818808001c901a600801808011811a39f0800c08008cb2236e88016080152900c1a4808401ac0404c8062ff40020080623b01237c80c60800c110012f88016080bd9b001dc4802608009eb0048b080180d7380006c0693e80016081700b0002ac803e080006d080007f0e0f01002e0800b9300648c801208002ef1d838081ce02736c010408008bf0433b4806608505a30001308030080300d0018b0801c42dc080090080031300b718805a05dfb400140398e40066c578f00018080073707c1808004384a08000201a92c002806f87c00f8148dbc02a00828fd3000224801e08abe1b00003882b20800de703058c8042080057702d41080120800f4716da34801008027c50041048024,
  0x1b3714004208c51d3000018802a080c029003c3c80080800c5b00b09c80d28b6e40000a01a994000e0889179000070807eaabc54001805b514004ebeddb8003a18380400145970dc00781f634c003408001c1047b44806e0801e0b01ed4882140800397229cb080c608187af00056483fe04167800600800b113d116882521fb2bc00580810c1f002bd4803008006d3d961f480020802635000eb0801802fa20000a08c66bb00002480182f26a4007808033f100f714800c0805435003da48014080357700076c80300800fbb18e234804008001fd3f543c801e0889bcd00003080620801d2300427c8034081876f0004148026111368008a0c6e2c001eb138d806b808062ad001368801e037764002408012b3018084801a10ca2000ea51464c000414a894002c2b11ac0070032cf4009208007d307f198802808004b1a1ecf8802c0800175010dc08012,
  0x9cb8780028080022d73c00880260800233080024b03f4dd005e0439b0005c0800a99009b9880e40802e0d005390813e08001b112f3a482ca0813799001100804c082b04f000078800c02a930000c35359800560801ddb09761c805888ef8401b2083b63f0001a881cc0861789000120800207fbdc00f603c410000c52c2c8000a0268ec00240e9f940018080080f003bdc8008992924001c0805e1b000d2c801e08270bb000e58809008023ef0d963880a808008c30095888084086be9300021080ec3a3508003608262930000d4800c09cf8c00100cab0c00320769d000d208006170216ec81a24f2a9801ec30903004681fe66000385da850001033f9f000200802b690076d0805a0389d400104d931c004a0829c7b000178806a0802e7f00402c801e1d128800741aed50006a08001333bed048002080107312ccb8802a08e664001c,
  0x8002c51132108046080300d088b0c802408043ed000a2c81b611c07000262d772400d2080636701e14080ac77c2f802e403d820002404622800820800ffd0027b480360801565006f48807e080708d000c9c8054061194011008003f100ea5c80760802d4d0008b8804208002a106209480140800b15085db4800c08001c90095ec80c60a0bb49000008807008013d90045d8800201bd7c002e08043e100091880140800869852d008096d3b20c003c0bbc1c0160081d7010016bc800208027af001a78800a3669fc004e0800dab21d158832a080154901c8cc817a080056500462080d4393d480112c023dc004a080486d004ac0815413a02800ae1298ac0092dc24880048081fab70002a880300809da500c5d880522518a4003251bc6001301a10c0000edda29c0036080321d006c6880060816af9000ea4802208012231d19a8801e08052c90004a4800208050770009688060,
  0x80f0bb00189880d8971638004077974800308676a8001ea1223c00e62453b0012c0900ba100002880f03404680534088490001c08000c70607988036080035b013aac806ea9b590001008021dd000690805a36aefc004a283a08001008331070000788084080038b01d700800208190f7000404801c090e1c003808291370004ac8078049384000a081adf50002708018080132d0309608024080546b0083e8800c01eb40006e08007db2c22d4802a0806443003050800a08008c30066fc81a00800833019a8483c608018fd0f0fd0800408b9f71000018800c08425ab0004b0803034e87000060804283002a2480080bc0ead000004801e0800e6b005c7880820801a69002244804e0806745006978803c080004708002a1050641007a38d99401c8dd6824015008001390319dc80dc08a3e8900005480380800907a84814800a61b660001808003fd0fa3b0801806de00007a0800223080041b022de5004e,
  0x91b52b000024807403aad4004004656c000608045af0092b880d208073ab00102c804808002cf048da4829a0800cf1434fa0803c080155f0286f88014080010d53c180804208015bb0f6eec807202223800109bfc8800a808038800f808039bf0006b880760801a4d00d3ec80ae17001000f0080028717a510802a4826040240026dcc005a08001af039af880140802ed3006c20801e789c0400180802e9d025f7c8096024f080018080027707be38801e080684d00befc801e080040f8ef660800a08002590374ac80d4081698700085c807c082d04053c08001611800d4805410eb3c001608001cf03c1e080680809bbd003e50802497ecf8005e093a7ad0000248008d4ae2400160807bfd00027080360805c8902ab64800208000df206a20801c0220f800380801efd0096f8800608072ef0067ac803ca4e5d4001e08009eb006608807208086a50002248022080092501b87080180800277007fe0808c,
  0x801ead014dec8010081ce470000b481049cc85402460b6b95d000008802a37e43c0022080233300240080200800f6b0094c0811808006cd1781d08066080183b0174cc801a07c61000183fafa0000c08007092395e880240805171039800801c0803085001fc8800cc29d9000781de5c0015608022e50dbda480aa08021d7001e4083000801c7300f140813e08001f7080030500862d008e0800ae500a758801808000970487c880180807d4d00e5f8812c0934b0006609f36c01ac0800425014bdc804801f504001208008dd003e6880481ca228004017cda800324b476c002817058c001a05f5a00328273630003c0808ce300028880380803599016da8807c06a1100018252840003208060e9001fe4825608000bf080010f0da9d1006208079b1011a148010080031d015d5c80120803f67023568824208006f70343b48192080207d1689808060021bc0000c7b2938008a08016070072f4804c,
  0x8000fb173a60800e08050450003bc8004083bc2d0000848042355f08001a0ca6941000004800a080065b21699080c20578bc000c08007f70b6c74806c01dbcc0004598e84002a0a6ce0005a063e04001808004c101008c8098096abc1000014800408142a9003774801e07e3180012080014b01bb1c81f208000df12a9808116080202700494c826e0821bcf000528843208020630030e48054d58754000608000ef08004b1010561003609f95b500000c800c7d6694003208b6f2700002880640800ffd0298b0800208003fd0247f48012403b9800940803b5f001620804a08025f70046e4800c0f35a400306f8d640024041c840048080026502a184800c0807c31008ddc800c02dbfc003c02c05400d605bae801220752540016080c9d900016880720802ab90d40ac80141544a400181800017590a148142c245e8030008212a100040880200ed3c8002a144734000c,
  0x5ab7e4009608009a9002040800608005db01b144801405a9ac000a3f42480018096df800145493a0007e1c088c00120877039000100804c05b69800c83673a8009a0a164c004802f5d400a4080016701a09c84f808866c0004089874300006c801a080096b022ba080040806d250002288038172f780028080085f00fbb880360800d0307d91c8060065b4400320302c8017a0cb08ff00000480f6021a5801000801da5103e48801408034a50832c0801e08345b30000dc803a081b10000c06d30800300803bff05e638802408058f9002f70807892ad200014080018d0092d88010080cd25001d88807a08207e9000374803a489090009025d7f001400801c19048d10818a0b58fc00782c024402b4080078b00a5648052080187d0b5c80803cae7c08011008013930112a8825c08032cf00c6f0800e0bf0373000004812c30ed04008e,
  0x80a7ed000ff0803608004490800595008bd50038081b6d100049c806c0801645000d9c8024080187d050414804c083bcdd00021c800e09d240002801c95000180800eb1008c4080367235dc001aa8bea0005e0800b03c9d0a480c6080025f09f588830608106c70005c481503f2d0c00681fd314008202827801d00206180018d162d8000608005110562dc804084339c0002d4e08800b40801fbb00e5d080049b71c8001a0806a0700d0248136140b08023a08008cb0178ec80060800409080061f004f39001408017bf0161c0803a080059909dca4801a080028103e48880ea080282100718c80060804c9300725880aea40d04000c080078d1a45b4808a0802a4f031af0800a373704005402ae64000808009e30b389482700ce7015000004811e080001d0a3bd880021a170c01fc080e5570020948078a5c51c0080dd0cb40222080046301a188804c08012d106bd00800e05e594007c,
  0xb4a7400603cc7bc00f6080161902d0f082703b505003f0080e73d0018f0806e0800c2f002aa4803c12fdb4007008007e101b8948012080701901e9188014080ef2f00035080242290280018241c18007808020c500648880e4081387f001ea08054032ae80028788aa8008c0700f000245a40d80034080bb61001da08044080084100b6a880340800ddb03153081020800745329484800e080110b005e30803c080080f071d98803643bfdc000c08008f500256c803c09f31c004e08002f91a8b40807c4d7b880024082487b000180801a080027704e52c80640801fe707eaec8024080022d00f7bc801e067200004a0801591009724806c080146f0045a4861e080ee810018b8822201d20c0022080060d094d708018400620004808001cf128c1080060811c1d0008ac800e078e08005808002e7080035f01da79001a10934c00240b20cc006a8c07a8001e080410b01269c801e,
  0x80ac5b005620802e08000a7116ba48044136f94003c0df2f401f60800137319a288152080042dd6099480b20800305ddd15080c2081b64f001cdc8030023084001608000430c7e00807e08170e70023648014083eb400b20800083022e78814c0800d131d5420804037eea0004208052db00d3a480020809d2700074880e20806415000e048024cf19d401e009416b900000c807e08000d3029310804eda5dc4001803df8c0026035ae800365d959c0258d74f5c0072721588001e188824001e01d78000220800d3f008a3c8206080739f00889083180800b15002b00800c08004a90c581880042ed160001808053ef0169b0804408100b7005ac8803408002ef011c408032022f1c006003d7ec002808001d3617cdc819a08d8a8000c07fd0000520801655085efc8066306ff0000608004d508005a7005515003c08013f3003cb48020093302d000034801008001e70c4c2c8078,
  0x527fc00101a663400620209b000ac01ff68006203374c006a08000c50837608024081459d000d988026110dec005e0800e710a7f108008149b0000220800d1f00b2148014081fbd300088c808a175d80003408011c31a2c388006080d7bd005334803cb2535400f208013370e8630833a58a5ec004808002bd01944c803ec36610016037f1d0006c08406930000d8801e080119b1e12e480c608005510075308008080072701b040802a32a3ac001e03a930000a01b7ec01040803f4102948c831003189c00600804b6d001b6c803e0801c4f000ba8802a0803b9b055d54801e033e48001c07e750001204b1a40096080908b0001e0801e0800829430a94815e08008db4993788070080040f43b438818e0800aab1957e481ae4dd870000c04eca800060800b47042ccc802a0800eed07d6b880200803cbf0007b880120804c010027ec8084082244b00068c8006,
  0x80004fa2fc60805a080351d00dc8c82de9ca2b00040080011b15a290809804768001b0083acfd0003a082042676280070080048b1d4318800c0802fd102b0e08008137f90005e0823cf90001bc81ca08347630004c080660b3da4001c0903fe5000024807e2f2bc000020820ba50007e480ae08724cd0001a08010080028302ea408008081f8a9001430800a080a3010018cc801e0801565012d2080180820335000930806615d7c4021208030ef0010c08154961fc8000e081426300014c805e0a29c00024080332f027348801e0800593002c64806e18d220000a0800b65731c1c80420341b8001a08010510605a4803454981c01d42eaf04014408020c5000fe482c49a4ba4000c080116905f1b480c80800ab50f0194800608000df075440800c0801db300231880060800233021514802a065f18002a08081430009a4801e08188a50001d88070c5c778001408110b1000b3081a21167e4005c,
  0x55392c000e080cc9b000db8804821da38032a08058b500e44c8028081735700042c806c53049c002608009a90026208046208a6401f4426cec01240801b3b00834c803cd36164006607bea001160800bcb018aac806a6e29200048a78f50011c080dc3f00059880727d22d40010114474007e08001150708788062038ef4000a0801ec5072cc0807a080ae4d0001cc80040808acd000edc804a08054d1000f10800a078e7c006e080008308000fb05374100040b5308003e019eac00e22ca2b80152024a24017e90fd0800500800125054d58803a08006551bb8d482c60800b290097d880a0062ad8001a06f71c00b28c1c6000440803dc10078c8803a08009ad004ee48180080028308169c80b008fd57100003480102fe0740074080009d02cf9c8046045330004408672800900ae2149000008800c08016751576308064080008b0800125059e390024,
  0x83747b000390801808001150d8c00807ea0b96c001808006d900888c801a080e8a90004a0806408000c7026dd880320bc3d1f00000480f4080eeab0007ec82ee109530000e0804973000644809601f868006408003d7003f6080140800c310416d881d435b33002e64d9b5c0012080002907242080140803c4300a168802209a92c008057d75c0034080081500b8a4801a08002957fb0e8807c0800bcb0013e080600c0120003e08028bb000c4c8042032da000400800745002460818e37337c00b408138eb00157c802a0cad3800767181940176080cff1000250803008e524900001080160817b8700045c807201ae80010a0bc60c001c08108c1002eec801e0471d80032080493d00034c80e408037f3002a1c80a00804207044bec81220800445005d9880be01c50c00186490d4018e084feef000080801008001c108af608068400c700066080332b0124c48012674b6000a6,
  0x3900d800bc03a4800018080336b002e30800a0800049080025f05bd7d00120fc6d800f80940b570000288016080010701305c80ba08120d30001f884520800c5f07ea9c805e0c50e800482af828000c08002e7080036d004f810038080a6f700053080461969ec002a0800577003930804808023d50829e08006728afc00320804e1700059080729f0e3c00060800c2500d6c08016bcce740002b5d4d0002a0979e4006a3b81e801f80806db7004de8802602201c004e080040f0092908036173d7c004608040210105788038246008001e080b0bf008c8c8028080064101e21c817c0c344c012a04bb10017601b794008408013c30030bc80cc0494d400ea22f390005a5d0c2c017a7b6f38003a046d640042082db29000150801e0800251229e0c8044080aabf0039a4813608011390022e0804808094e700fb70801e080438b000f8480ceb1a9b80004,
  0x7ce550004e03aafc00f068df1c00360863b950000388012080403f05836c80340800097021e64806c08dc24002a0802beb0005d08008080dd890001a0830a080004f0800107066f6d003c66ecac00201e2eb4004c55775400cc0a3ed2300000c84560803199001db8800633f96c000236be88001c03ae900098080094d2f5e4080040802a5500dc38801a080030507966c80c68de6d800180a1b095000008805284c03c00740966a2700001480ea0d2658009a08000df01ad8480020803db5001e50801208000c504c4cc80162752e0007a8021fc012c082abe70002fc83f401be64000892b00c002808004a9007a7c801a08013bb02448880400800c9500418880780808eeb00019880e4080a5a70001e0809608067cd000294801e08003710423d8801e4218b4000e0816200012181874004608000950234f0802017123000ba080352d00c10c830c080031d020d648016,
  0x8001af0a574480120800161080019913e601001402db38009c06aba001660803f3b0008c4814a09f54000440800bf50075f880460800bdd0085d4800845062c000c3fa1ec00460800257009b2880da08008f50d81cc8060433c64006008016090cda8c8084088f85700002c805a0322b8001c8f27d0008a080033b20ccdc833608021b3000a5080080fcc400028504f300032080cc8b00856480280a6fc5300000c80148d880400dca9bbac00240800e8f198e7c80380331940052086580013208c323b0000848474080b2c7000624801a0800043080024105b701000a08005e701761c8026048a60000608000a70455b480062517e8003608018df0015ac80284aaedc002c457e44002ab98fa0004e0f1534003a08003df08ccd08080062e70000c01ec580082080032900c864803608000ef611b68800e21685c00481be0cc00040b36940062,
  0x8588c50002e48016080bbf90002a080ce0805bfd0034cc805407ee5c0070080266901cecc80561330300028080013399ad408096080060d002724803008007b53f0bac80600cfdbc0068177d6c00603a5044000a080496900225080082361400010029520006008030cb0004e080146def3800420808f6900710c800c0d80c40024028a0c011a0800dc903c6e082ce082dc550001ec81a00444c4009622dcf8006a08033a30100a48014d8b8b400663cd5b0022e080aac900058c812a080194901e660802c08003ad006218801cbdef70001e0806f610076d480267006180004080223900a0808084080013308003b304450900440808eab0002f0800a0801633000c3c801401ea7c00600447340022080051b00a590801e080e01d00018c8096080b5a3000498802a0561cc00740818cfb0000dc8076080103905ec2083121de134007e08047bf02580082d20800511004354801c,
  0x8017f50eaf54803813bc5c00040956ce300000c801a0813931000b5080160840c7900021c803090762c001e0800d01006f78802403ee8000b0080033536f92080400801855002ca080380ab95000360879b250000ec80ae08000d3080017f02351900be35bd3406ea0800509004ae8803634644c013e080046300a05080021ed154001c080051b03cce480140809feb003f5c80302d4c84000c80bb64000418000135a1b8480060807d03016bc080501b4d60001c1000025d17168802c0d765000160801087011c9480d8080010101665c80960808ce900034880140802c230a3a20800a0bad74005c2a7244000618ecf8004808045310034a880280813427000168802c0c6190000a08000fb08001150180e500060813c750000f0803e0805c0b01786482ee020f18013e080345700076c817e0d82a00042080028d08009a90064d5002a29fb08005008006230d6ad8803c17197000640805213000528824e,
  0x8001fd00b3b880245682300066080010f2ba4e480ea485f7000440800c07069bf8804275e0e4000c52a7c400360805615008080801208013bb00326c802839f45c00320808495005d288256080002f080004728a6f504e6080100f29c31080ea0802b4f0078e4802a0827d7900043880200805e2101ac388012081f4ed0006048012080005908006df02a981006436ac98003208010855332b480661100f800300436880006152bf40004af0b2400540c90b400060a33200060a775a000240800d0f0fbb08806808035ef001438800608029bf0037dc800446479c007401b9a4001c080165509bf7c8032080048179c8108052c68acc01766efa2000304800002b6b2dac39a5012dc0032100004f5075c883e40841d5f0000a08108ce4830007e034ef4000471def4000e0817455000a10800c0803f0b0006688022080010f08003b903c09d0006036fd8003c080006d08001193d30b1002a,
  0x695940048080dc610002348054080075702db1c8158682084016003180c00862d2b28029e08043f9012c54831a3cbeb8000a080025700fa74801416c93c00a808007db0f79cc8018080446f0094b48004080bb91002c9480500800821001fdc807c4668cc0012796b480050271ca8003a0802363064734802008014e3098d648082080037303354080200806d3100f800803a0800bcf028bcc801e080068500555080026a7404002808006fbbd3c0c8002052b5800540801e6d007330804808018430067c0806c080300d00050880040800fb300a0e080565a16dc005209501000bc25fbb801420800305086664821c08004d50096b4848608000710f0ed08060080762d001d708014305ed8004e0973e4006608071cb002000801c01ce18004e080063d020e2c800e07b0d000180221e000360802531001b34804291add0000c080134f0c47988030080094d0365a88040,
  0xc7832c009c15fd9c00cc08041bf02ef34805801b17401980802897020c4c81f208385eb000288803c153c60000e0800ceb01150c803c02d20c008408026d50247dc8094080010108005930210550050092351100001c803a250008004801a778005c082218d000080803c2dad78009c080006d153f10805404f118003a080ec0b0035c481ac0a4704027408a163900009c80140ac93c0018bba44c003a0425b800200803b390052888016080091d1d57c480d8080011508001fd102e1d00661b30c0021e08004bd00f36482c208000b303de008020080fe03000d40804608002810101ac801e0800083d878488002a83c0400427960d0000c08b0e800300dde78002808169e1002d788054080003b04b90080240829ed5000078801208014cb0ca0ec802c18bcfc00300803fad0046b480341b65dc001a0800c9d067dc0800a0803a4b047b74804804068c01400909d40070,
  0x2bee00018080305b01caf080280800e4b2ed760801e080d19500024c8048964eb40074080191502434c802208001a302bf68802c58e9d00052081cf5d00021c800216080800340800329024b4080fe244784022008008ef1dbaac821811fa6400d85741740004080b915000174803c084129100039c801e2edaa8000e1c8fbc003c08012290384ac81b00801da50016b480d20f385000641a9e08003c0801421079e3080120b8c1400440225ec007c0806f1f006d2c809c09e46c00723ea810001213962c009602d480006216222c01024e93b801bc08002cf5db440800a15fa4400080bc8cc0078080025908002770355ad000c0436e4004e0802519055d9880fa06f93c0030dc5ccc0072612e4000080818985001f9081c608078bf00027c8072516540007e0294840026081b8cb000088800a0f5d54005c,
  0x4573bc028a08000d301add0803c080017503d3188016bcbf5c000e080075700e23080a008000c7234930804a77d5a400248db974001e03a738000a041ebc00380c26fc013013a46c02000b9fb400161bb17800840227a0000e0808c6f001924801608007cd014b6880a40816903000a30805408049d30105388004080069d05dae0800c0800025118e1880380801e4f00b79880e8080068509a48881ca082f10d0007e48232080329900153081400800043108590805803a7a0008ab644ec0006080872f00c48080060803277001914805002d44c002aa5c2800016dd907c000e0806661000a888016080194901746c806808001df06c7f4804e1cf420003008010bb056a408306080224b00aa54801208188830026f0800a903aa40066555e7002840e5b3801b40800199050f40806c087018007807ce7800062868e400b608021850cb9808030,
  0x4c7340008080004f1b1a6c80820800db71623f080020803a13034cc4804008001f708002ef011c7d003608026150df500800c08acd81000078814c08000f103ce30808408006cd4233e880540352600040098d600044080fd2b00084880641000013408030801208019db028b84801408002236e9e04865a080033b0223f080280801091001980807408f3cfd000028800c2043800052080a5e300027c806cd5c624001408012730023a481069bab70000e08034e1008b3c802a158ce000b80800a630079b080120801aad00206480120805639016b48801e0c1d7c001408002333e24fc80220800871033c008024080024102203880140800abd00e65080040800599173a48803008024fb09268880b06446180228080139301b418811808012410506b8812208018c71b083c80340800e27001fec801e080431f002ca0806608005510a533c801a1b03a0009008005cf027940807c04aaa80006080c635007be480ce0564a0000408007511e4008817a,
  0x8001a30111d8801a08283e50006c4800a08446b3000180801a08005bf06e91480106e661c0066051960002408010bb001b78801e0800295069a44802403675c0032080266f000d90802e09ba3c000c086262f000084803c0802d6101b11480060add48003c02dcc000a202709c00a21840680458049748000a080242909591c8092182b30001e0800191093b0c801c02a05400381034b4041e080158f000b7080ae08151ed000114801408003b90800527009fad002e6c867000063a27ec00060800c5f7793b8805008024cd001298801e080050bbae8ac801e080010f08004630489e100480804645000b3080580299a00026055954000a08004a31c1b808024080221b00d968802c0801a7b00a9a08054058ce80028080b281001f08805002cc4800d0081a2f3001338814008b2937000028855e0804f2d00cacc81320800b47005de8801c0800577006930805008008dd0478d0801008004ff02cdf08006,
  0x81b9fb00009c800602f508000e0844e7f00007480760aca70001415fc2800940477c002d88af2b00006080063d002f548030c226ac00424213600060080143b0045a0804665c2740074080007f050f8c808e0292b0002008040bd0008b08004080187703d8188024cb5ec00014080a03f003a588040bde298012e0b1f1c0142566568012808c9d6900003882aa0a97040012080048b0077708056315eb4002e12031800cc080005302b650c0c85cd94000400848c3b0002408056082657b0000c480640807dbf00b33480c8754844016c3f42b40036060d080006028824000e08100330004f0803008cd53500005080640803ad502c3588014100008b6e9600804e08006f18552ec807209e78001ba3bb31401340845d403c60804333001a7880fc03296000046a3068002c08fa40004641b47c0036,
  0x80eabb00188480aa080156502660885220800257d3e5e4824609b468002408002f91f51308076080c2e300042c80180855f450002ac803c1f6104001208007c30026e880083e43c8002a08004e107637c8034080a5a90006e48048036c3c001e080023b3f42c080080211f0008208065ad0002c4804e0803991002c10801e248394000c4f06bc009c05c25c000201c700005a0800b11003994800412153c005a080291107683080ea0ce45401a6080260f10e910804608001b775e34c80e606c1d80124082b517000210803008169fd0002d0803e080015d080021d04578500a808003e55ec6e4814203a9e0024c1017d8003c08305050000f0803609c27db00000c802608001f352df088006081e241000b24805a4b8678002401a6f000121f001c0010027e04003cb68f44000208028810e3530805a08067c10003ac81120800107071508813e046fa402780803acd001f1c8154,
  0x800d69023eec800208003a9003d5880066ba034002808057af00080480840802db5067584803608016d3003fa88072624d2c0096084d039000048800e0375c40052081ae03000108800ed7a344006625ffd000b201c79400660800043335220801e08001df08e83c80084cf42c000a080038b00c180803e080464300611c805a05429000f0080894d001130813e082ed2700007c808223847002540206a80180080049d07db28809a114d1402b40800a630139c4803a080017504b5888012030da40014080e2c9000424806608000c108001c1047ce10010100001f129900806e08023090023fc802258c620000602c09400320800971127d90800a04a82c000220be0800460800d4f001dc4801808000490fb13c8012090a903000048802a445d4c0038080899b00053c8052080014b08002e700f15100c60577ec000e26a24800603e78f801ce080292103096480162f84a00072,
  0xd6617c0020080f7870014a4800a389298002408008cb34392080a40a10d800463fec340012429ca8007a4b17b4004c0800f5b24f6fc8048080027700666c801e98a5d000180800e5d0449a080780800a750017d0801e1001085000dec800e0b4b05b000008802808015670056e880a4c14fc0007008012531540e080b04b32000018093b90001c048a680032080b8550008bc837c824ae402d80810c4f00021480280801147025bb4803c080235305345480420800eb703f240802008a700002808029f3039d50804a0800f251754cc816608002e30128708024081b08b001fc8800c0393f0003608000df08000e503ecdd00240636b400081436e400349af16400500908a7300001481620800101080010f035361001c18ca980020024d58007259407402b802df74024a2d8700000c0800125a35d38802a0414b400b008027af0121c481b608083d700c1888016,
  0x80010f019578800c0801b73039e108020080011b24b23080460803ea1043ee480262c5b08040c7b81c000720912b40048080563f00516c803602baa00024104d7800b41605f00294d35828010a4669dc0028204cfc001403109c005208004c71b949880560800d870011ec806408218dd000714803e081c45f0001b8802a04efc400f61434e8000c0aa870006655459400600814287000614814408016970026e48016080009708000a70317714242080c1090005ec8034080158f000ad4803c024b3400140852f6d0000d480760bafa80020aa7158005ed244dc001e053a6000140800e3b23a428800406c0900006085974003208b58000600c7fc0000693dec40094080049d00687c81a608031610008c082ce082227d00011484160806c9100c748803c0b120000640806efb005838806227bdc4000662a9e80016,
  0x21147400040dfecc002001f30c001c081154300108c807a080bdeb0001c080e40bda5800b208009ef9171fc820c264a5402ee5681600004080095915ab188018366a3800381ba538001008005d50076088060080448300034880ea03faec00c608006b901129880020215a40022080089b16df70801807b9c000320c8a4c000a107c88004e146964005a0801723000e88805c0800df30016c080e20805dad0004bc805c84bda4005a0f6a90021c08014d52a0328871208048cd0470f480120c5310005c0ab56800160abbc4000608043bd0055e0800e78f784001e2c3c78000a08032b700e37c804e08039af075dc8809808043b5008f08802a7e5e540058032664002a080003d072db0801404a978001c0810c190009f0803c0800503031f0880020e0804005a082babd0002008096080035b0064ac805e337f380048,
  0x7744c0022a4c3b8007e080bedb00015c809602e530001276512c00da0804451000938805a0802e0d0346ac80401b67d4009608095e300073880120566f4001a08db6000607dc720003620db14002416a0fc00c4091f4d300003c818e01f77800a2080422f0014b480180800cf112622481cc3370a4001a08005fb196298803c185ab0000c08e441f000038803408e5d110000308012032394003e1327d000a60dbeac03ec0800649002f2480600922189000014810c3e30f40002080af09005c3080400802ccb0b2470800808045c7005720800a02a63c0030080008b08002d709f5c50026108d60002e08009f70e1054803039e1840110a1828c011e42952800c604902c00e60801f0f008e7080dc0800cf7003918802c0267e0003a81bc9400260555e0002a319d2c001808012af1f3454802408026dd0020bc8030,
  0x800cf70042d080dc08a0c1500001881165f729c01680800209afcd14800a069ac8001206033c001a097076d000010804623ab340030080f6eb0061d4803008009590d70dc802c080353b00073c80b803db540002082dcb5000a2882b6080076d23d5c4823003efd40024828b9c02c8083d73b00009c801a08006d37ba8a08052080683f01caac802c080139f002dd4802e555168002a08220f70000cc801a080009d04924081ae080085d007cbc81100803cc70166ac80a00801c27003354800287598000160802ec300c1bc8042b251b000020354c4004e08004e1011ad08022529434006008017d500288c80200812d61000b14803091021c0180080161b001174836053f0cc00dc2668d4001808092bf00f6848006cf8c880038080003d080022308ece900281066f800a40800ae50053f08318080811d00046080823c03fc001807481400500ca6cbf00000480760ecb200002,
  0x82fd89000158800c68be10000c05894800c4080d523006cf0802c06fb78000a0806dcf017694805a3a65f000240801f49001038808c08089f50070f0801e0a7bf40034635fc4002c5dc5540004080062b1b174c801e080f72d000330800e0be157b000004806c0800359012d54800aaa98f800661c81d4042008097c30041ac82648f8b6c024e09dcd80030047408000608019ed003f0480d006b07c0014997bdc002a080b40b001af0803008005ad004c7080940ee0980018060078002408001c1080067f00c7b1005a4b684c00200802cdb05d9a48012080089f15cae8801e10d4ac0040a0a094001408018d7002d9480280800ce5008514805053402c000a0a32300008088d7eb00004080120440d400661abbb0001608024cb05b044817c080061700430c801204dbd8008a081bc910000dc800408006d35fa75c8096067a400008,
  0x80018d0093d0801c08047ed0005b8800e158d640010dcf68c003e08092ad0076c0806c03107804f808001c136c158809a080040f02322c8036080049d006558800222112c00340810cd50004448044084d35100017c808e08023950b7df8804807a0880056092ce21000014800c2eec64010608c5b09000018800e080098f001f84809c025d2c000adc308000420e8c74000e0801139006e60816612cdec002a080611301c8c0807e080076102538c801e080064d6340988020080ac57000fe880240800841279800800c08001cd080037700da490040085fc9f000228801a08e8a7d000014807008000f10347dc803208003550bac50801c080018508001f700ac09004a080042708005090046f500100397ec00d2080043f0709e080ea0801e3d0221048042025b4802f0156ea8000a08004fd02fa248050083c10100004c807808002dd01557480b4080010d021794835e0481e00152080099b001a2480300dcc6c0018081676300046c8072,
  0x8003a10445b0812808036590011808064964e48000e080ae610001e4802802ad7400e008001f30395fc8084346444006c2193c400640c6e04002a0846efd0002d08018080007f0710a08026406dcc004608036e3002268802a0807e7d000aec808c056d3400060406f000fc080399100162880d00800095080040f019a29036e080265900257c803c080031322a35c804c0800dbd04bc2480120806d2b0002b8803202b9fc004606c618000c0808f5300fae080380d0f70000a0801a8905c9f4800c084df5f0000e48002080187d01ad4080400800355048fc08524080059f01bda8807c080060d01200080020803b110082dc80221a9058004408039e50006b080ba06940c006017d1dc002e0800071287ee080a21a95d4008c0efb9c01181973ac008c085ea5d00004c818401f89c001889460c004a226df000166cbfc4003c080009508000c704d815001447caac005a,
  0x8001af075454800a759450000802908000f40815ce500019880da08056e7000334802802f184003208003f54a29f08090a74df00018080a2af000220800a0bd8ac003e0800dfd02afd0803a15a7040020b74e0400220cb9e800420b1d14003009c78c0078080010f01c044845217d1a00300080044f08a4a0805ad3271c0058080545302b944806208009ef33f7b881180803599007ea8802a08006d3040e848018a25844005a08084f700e5508012120d44001a08005dbaf13f8804c0202200032696e2c006a08028df03a5488066081a99f00011480020a3f88004201c4440048080f52100178c800a080002508000df088f51006210048c002a0800cfb003298802a08631cf000034803a080b1050003f081a4066a98007a6f450403fa087a0d7000060809e0809185001ff4806c8fbaa4004c0813e8b00036c80125adfb000b005a0100010,
  0x839b6f00075c815e176648048a08001850532448036080d21100040880144a65c00022080275f012abc8002650228001e01f084007c081bcad0001ec80140800503006ba480060aff70003a080c2ff000f548006100003b0dd550803e085b1ef0001048078080102500805c803425a04c000610cdd0005c08149a70018888030d900e8001e08dad2500001c802e01d5800050080ca09008ea0804c0801a870df9f8805a04e804000c08002e700a9bc807e08009050136808002080d2bf004204808e08043a90007e0810e080026b14fc4c8048732b9400240f3f0c003c13f3bc000e080160f174ea88010597d38006e01d0ec00180805b6701c4b4809c08506ab0001f480362d3aa803460801f0100d68c83660585900026083f92f00044c80180d24e40006081d075000208804839462800060876d0f000034805a08000c5146278802408002c506a3f0809a03e82c005c,
  0x4e5cc004c09705c02de0800463009698801008a641d000018804208091f900030c8012080215b001470802a18699c003c0849ef100021c800e6fea880004080027701d0a080847177f8003208000c5080011b0154b5000430dbfc00260848d630000e080705054400090080004308000835ba2e100360800e4b121a3482b208067cd002d9080300800e75573690805408080f50012a8801a3d084c001208009fd003bf0803408020e7003228807808002f911e60880e61793b40030080097107d86c802ac6e1e80064080009708f7f081bc08039cd003bb883d4201290008a08004eb08004fd0030f5004e080136d0082008012079a0c00220c7cc80002430c34004c080be6f001b6c801473a53c0004410c7c004adb165800700331f8002c5a4900002208000e303626480781641540230080055d11f97480a60814e000300800b110015c0802059fa80002e0cf33c00c0,
  0x8004252023e080320361e4004625c5f000f80882d9f000140814214c22c00f81f700c00360800a6306f2e0801e080625300a37c802408000c1d2080c821c083c9370000dc80540808ad10001b480d038343c0050966fac00160810d930001b0800608001cd120e1c801208003f16ce0a08048082cff50004b0806c25e168001a0800e3b0c56b48022080036d08003a101aa010042080029508be24804a0fba9800f6506c54036c02042c04741b574c000c30b8b4000a08756ad000030800c14077800309f57480014165950001008d0819000030804213512c0012c352680002080067f00736c802808199c002602e9b800480b6ac800886b1a98000c0805d6d003f90802a080bde300066c809c038ff4005c0801381004da48046562f800030d65f6000780801567324c9080140800d0f1b744880220802b4f02c244802408019a31fe4ec8008,
  0x80003d08000fb085341001e0801cc9015fa4802213dc40007e08010e721242480a80800c95011ba4800c089fa4b00003c806e080012508002f901630100cc09de0af00000883520802e9300603c80ba738750004808003df0081c0804e080251302349c8096080a939000d988044089078500007082ca027f14001008005d50a569c807218be08001410bdd0006c021368000c0295c00102080035f004a24801608000c1050df0800808074ab000280807808003d10c3f50812c89da7801980435c8005e08a66c0006c21840002a082f8c00080d075c0016081cb190000f08026081473d00032c80280804bf7010314804808000c103744c804808009e300e97c804408000ef05a10480580801ff301b66c8524080017f147c2c8010080302304fbb48044080001f34e68c804c08008212bb4ec804e0e49d800b4055a7000440800ffb024fb8803a03600c00c27a92d0003a49023c014c633f2c0082,
  0x80052f009da0802e149934001830330c0036080013706ec8880c028309806264c0abc001808001df0077b480220806409010818804e0802429079374801408018e50c64e4805a0832bcd000050802a21fd9400240800d8b121e948052080021d3a1f108050080707500d61080843d27e800520b4d74002c6d04b400400341dc0038715114001e082aed50000e0803c080065b00d8f880d808012fd139838801c08012af00180080080803b1b00aff08022082bcfd0004d4800808042c50113cc8006087d30000415d698009605466c000666561000ec20000075a18988132080565d00e81c81de08000e37090988018080283d0110b8803002041800f8dd0828051411af900042af86cc0026085d1cd000160803a45a68c003e8708b000a0ce00d000089827e000580800185013c50800e091c34005201f650002c080138b02e948800c,
  0x8001a309e7c0802c1c6f48002a34cc34003ca06ae4000612b330003a080259d0569ac80143950ec0040084512100024c8012085464f0000f0804e0800bc3053844806e3e87d8007802847800340800265041a00803c07834800025a743c003c02ad7c0016089721300006080140800233014968805e08016250b157c8050271c7c0064d832dc01dc06ca6c02bc08002a117964c806001ec6c00120800b9b00378080062f86440044137ca4004606d3e0004e03e544008c0c4004000a08a6d800363fb46c009e09d913b000010800a080232f00ce34805a8dbd48001a0804963000a0480a208010a533d97080340809221001968808c23c2f0002a082425f00019c8102080135d002c088082080166d00b754813e1eb658006e7c7eb400580800fa7271c1480020543f8002a082da2500028c800c3f6644001e,
  0x9637f9000018802473c9b0002a0805d4000e080ad5d00022083c603cfdc006404c82404088268fc00620801367002198804008025cd0015d8803008387b300055880500d0fa80046080f82d0003b48012236dd800620806caf0026e4802402c594001c01fcbc001208002570ad1608018080655300d8f080244d27b8001808027c50015a8808a028cd40038080335b0219ec800c087d0c00d20bd9e800720ea5fc001c080008b08ce5c80020801253031dc88064100002b05e3b080540c1758001a045db400041b2b2c00240345fc006230116000120800d85007f9480b208018c1001968803803137800be42b55c0060027204047c080460300f67484e44f81d4006292a868009a0800dc70118bc801e08018a7001e488006080d6c300017480140800c4142f82c8018080335f06044c800a26940000080800455b60e908058,
  0x156684002603d0600016c7a934000e0886741000098807608009a971c3dc800c08001b700d194800e080055d23538886fa27ad640194080267b00496c8060080083f1e9a348028080019108002090b6f7d00088bcf6c0012086a8800040800515076350801a01dc2c000c0800cf10fa7fc801e083f6f50004e8801e84f5d4003008009250058fc800c080034701433c802407789c00ac0800e3b002a6c8012080015d1c2d50802a080002510f5cc800c149154002a083bfdb00009080060804db1005ba4801e335b08005cad63b00034080060d0169f8800808003e50083f8802e05574c001e0804e9b008d008024053bf8002403309000080802dd3027e60804608000a705385c802008062fb01bb5c801608ee3e7000048801408003fb00c8c080160dc76400120800c957b49b0813e02a684003c1fa70c00c208013d90c8738803003bf68003a0800dc9004164801814d24c004e,
  0xebfd00120100099b0022308012b485ac025008645ef000084808c0800b29025a0c83180801e250106048010080120d004d1c807208012cd41a600801808000ad02e290821808008e10937a080b80443d0000e080181d1ef7b4800608152330003c88024bfecc000060801499246f1c80223acb30003c081f1800060801f0d0399cc806608019a3000ba0800c08015bb000c7880180844677000228804a08008293baeb480100802b97004104802a080008901ae50800893b24000240c2b88003a0801d890267fc80320dce200052a830b4009c08008bf193b248278080206307f3ac85f20803e7702c910801e080012508adbc802c080130d00419c8004080033b031adc805acec82000140800af3002b588010080b98d000138801a08002e300823480180d58fc00840802d1d0080fc805426056c0046023da80014081180d00067080600800821054650809424d1880054281a0000080801b05034fd08082,
  0x805c0b02310c80420d7160002c080033700c628806408000a7035940803e0800e8702635480403b9d9c005008029c30d2b0c800405004c001a0800a3146959880043f79e000420800a610031a48038031f9c00580801949174d7480384144c4021a1cd05803ae0229bc02b80801eef142404803c08025f7003c3c809806113c0006a7547800a25d8374000a08006bb006cc08002080a6bb000a04801606501000a4071b28007202b604003a080022d01635080300efd9000380c0ce00022080115f16782c800e08006d30077c0800c0c623800a6662fc4002c08049690007248112082b2f700006080c0080b639002b20804a0b648c00060801b25071d40801201a44400165e0dd000440806c55009bd880661faf5400121d0828003608002f5111b14806008701c000404053c002019d54c004062943c001a,
  0x55d1d8005a080b659007f44802c0825aa70003dc804c01c1c400307f27ec00680802173012cbc807008008e97024ec806e5b9fe8003608041930048a4802a0800c31024b0880b408008c301216083a6080137b0c10bc84aa08001390d9b0080861195b40006080097700e608801e0bfeac001e03ea50000408165790013c880262f3f3c0004090ef40014080591b0004ac80dc09da6400240803607012264802a04d7a800440809fdf0007d0807232b484002e170f700014081c24f001658806c33949000900803541025b1080a008006b9019c50801e4820ac002651ad38003a08011ab00c504807a080139f12958082be0800089111dac841235fe200008879eb000e208055f3004464800c080010715cf0c800e328ec8009c10e820010c819198000608002f9006f84804a78cab8000603adfc006a080014b01c188800e0649ac0004,
  0x800d3d127f68801e080059900419480b608000c55e126080761e114c00d208024430017108548132440004c05cd780062276ca40054080033d05b62480e208004092be318802009394570000288018080015d08001cf0cf2f9000429a300000e0805ffb000464800a114690001e080025100e7fc80624c24d000720212840064086c4150001bc815c0ad784001a08006d903b0c88088052bd800180816ff9000fd8808c08033790006a0800c036448001c080428300a0b080963e1d440002083775f0006e0801c041c8800900800f59010c38805c0808c7b0051d0801e0b8d175000004801c02d204001e082a7030004208110080203300728081540800c5f01b5b883da049c64003c08016eb00107c80180800f0d008bf48046032d90001808233ab0006c080d4051748013e0c91b4014e080009d080020904a401000208025190095148072080605f000358814e1bfb4c000c020d6c0006,
  0x8003e502bc00800a0800125080015d00cb35005008aa0c003c0815b330009c4803a0800cbb0c41a0800c21b44800320800a97287bfc801c1a595c00b431a46c0188584404007c214a64041a0383b80222dd3f4c000c08008bf0d7acc802013e76c001805dbe4002423073400ee08007f714c898802008158e1000c68800408000c108000ef07ee710014094678007e0812ea5000644807608a3c000080802a130005508022a7c9f4003608016cf0b8200800e08002a1178e7c804e0b15f80096080aa95000fdc837008001610fa6a4804408efdc00d2082ac7d0002b0809c080944f00270881cc01efc000d2080023300bdb48024a50ce4003e4a3338000613ffdc006608002ef00d70080d0155ee0000208041350005b480660805aa900f530800608003730c23ec808208000c721648080920800c4143c78480940807a9b00966c8050086a41500003480160b05080030,
  0x4ea0b40006080014b07c990804e08b7a7b00005c800a0800a85003f608032080127d00a77480120801279001f18802a08e3f9b00004c80480801f4b000d9c802e08044ab03e328809e23cfec005a08028f700852880161c23fc002c0807877001a3c803a07d1f0005c081c93d001ad88006181334012008021b3002aec820a080011900e99881da083bc401fe08582350000f8803c26cd5000040801675002808802a080cabb0004ec8090054ce4008024eb1c01fe10bb18002a080010f0c2ee480040821fa900006c800c08021f100b2d480120809d3d004f20800608003010070ec8006111a98004e08004278209a480240a24f8f00000c801a08001eb450fb0804608019b10e4e948012080008901b000800c08004931730b8800c0814e43000390804e0800337b44074802a08015f7047ca080740e2808005e1662fc00087281ac002266a0680012b8443c00060811dad003af88042124dc4001a,
  0x641bd4004ab797f000785800002758a98c0eabd63c403c60801a11007420824028f3a0002e080014b00b70c8096080c9af008958800c0843573000180803c26023800260f777400f00800bb7003fd4801c08004077d17ec8024080c20500105c8050d50404002e087d200026091274002a080025700b2c0806c16a4880064080b4e300222080480d3ef0000c0802263005358805a0a2b94003c0789e4002402e7940042080947b004980801a863044000c080aca9006b54801c03726c003222ad580048408cb800ca0801e6d01ad54812c08000c70a6cbc848c2123940258080b3e300264c803612c0d80032158a4400823a9c800012080607300030c80260807c8b00031080060c44f6b0000048004169e9c00206ea33400a0308e8c001202f9580048080010f080023305b249005c16ebb000ac148ff8000e,
  0x80019100969c81c4201284018a0803d3f03052883601457e800020b9d6400460865080006073f140002b8f6880012080051701fb9480164354c8002008608b300003880544c5020001e0805d19003c1c808862391c001a0802e33000fa0803008044bd000580802e08017f50041ac818c38654401bc1571f40030130bfc0008080033b465ab48028080103f0896ac8026701068000c0604f0004808006111318a0800c623c38006008068e1000988805e0800133080022302e4ad015e0893bf5000110842c5cb198010e021374003a080ae23001518804e39f09c0018028b6c005a080082300265880060821265000534802aaeab78000808065110024c88048084900300011880e408004b10072e0809a08011a1001c44808c05516c00fa080188f0011a080560804ac5025fc4801610b0a8005a08004c7005ba480620830521000490800a08079d5018384809c,
  0x5337c000c0e9c4c003e03e43800183543b8007e10000710daefc8096c6d49000580a890000a8030ed0001e0801625000b04800c082f3710005348038088e4c0064054d5c00f00d8894005036d63c007019fbcc001808010790011dc8006084ba5b00007880080800f4f0c5fc880362b526c002a2a5258002e08017bf00468c81c20800a9902f23880fc024d2002cc08092410002988024080177b00b20082b608001752d7efc80204cad74004008222df0004bc804e080002f0c4458801a03043c004241fa800024080058102eb0880549bc23000c607a8f4008a08001fd01cd9080360806db100e26c80049dfcd400360855e7700015080de75854400062c50380054081172f00042080ce080025f3eca4c81a2080076d29cdc080203d8880012a0e328c0074080c371000454803008047fb000afc801c991704000c,
  0x80575f017acc80021542f8003a080189d02129480c80811cf50003ec81b008001330191cc80f0090bb400b80800259080031300ba2500b00706ac0102080059f093590800606d6e4001c02c4cc015201d308000408001df3745e080065b8d440030be892400381a4a7c007812d814002e077f8800ea0801c4b00141c80720800481019f80816e08000e5074dfc80f808009590162dc802a081058f001a20801c6305b8002411c1600114642c4803480d6e18001e080c979000dec808006e234001c11916c0026093f7510000388070171c1800140800241201020800a080096b00558c800808057d300052c803c14a5fc007008004d505ea4c8098932bc40024058bdc00420801511000ec8801c080052f521df080260802d61038aa48016083f8ad00010880080804ce701b238803c08008530028f086c4885e88001a080160f00178c804c0800ce3170d248060,
  0x8aab6002fc0c791800288911680012080872f0001ec8024,
]

theorem S0 : RSFrame.seg 52999932000000 52999932998164 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004404504510001515511554515555514104555515555555455555414515554554554555155555554555514545514155544555155544555155555554515155555515555555545554555555155155515555455555555514545155514515555505554515555555514515554555555115555555555515555555555555555555550554555555515545554555555515555555545555555555555555555554154555555555555555555545555555555554555555555555555545555555555555555555555555155555555555554554555555555145555555555555545555555555515555555555555555555555555155555555545555515545555154555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999931991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52999932000000 52999933000000 52999932998164 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004404504510001515511554515555514104555515555555455555414515554554554555155555554555514545514155544555155544555155555554515155555515555555545554555555155155515555455555555514545155514515555505554515555555514515554555555115555555555515555555555555555555550554555555515545554555555515555555545555555555555555555554154555555555555555555545555555555554555555555555555545555555555555555555555555155555555555554554555555555145555555555555545555555555515555555555555555555555555155555555545555515545555154555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999932 * 1000000 ≤ n → n < 52999933 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999932000000 52999931991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999932 <= b) (hhi : b < 52999933) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999932 52999933 RSData.cov b hb hlo hhi
