-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999814
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:54.162485+00:00
-- url     : https://prove2.me/submissions/b6bd2fec-aee4-47ea-a1c9-fc938ece72ca

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999814. Every even n in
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
  0x40ae5403240800fd3015f748078318d54004c0f7764001ea2a1d0007429439800cc0411d0000408000e902fce8807e08113ef0000e4803c081716d0024e480120810c4f001a108048066240000808077f90003b080280800a7f00c5a08050080013301ebc08058080036d1d943080020813c25001ad4801c0abe64004e1a695800ba26ed1c0024080cde5000384804a0809299000a88815c0800de53b86908042b277c405faa41ab80208052098004a0809e27000e44801c080083301a874802647d5f0000a28c14c003249f62800220800653c03b4c80120823c950002d0805019537000460678cc004a48b410002e08134510025448018089568900009c801208006c50312c080780dd3d00014080038b005698803c0801c4f0008308016623f4c000608014cb0317b8802c080ab11006b20806411b218006208aab9900001c806606ad681628,
  0xa3d19c000c08269f9000294801408096c0030080061713edfc802a1427b00034090b583000018800c05c070001808002b3133500804a07409c00ac08ec1401d02fc1040142080008b0a23f080180800745072fc08054080766f001758800205b05400360801e01030c08809c081867900023080a0080052f0377d08030080160f001f5080b03b3ff0002e0800cf10194c482700809ba100959482702978c400320800f29012170803c07d7c800061330b4001c080037701241480080456dc012c08003b908006a3005ce50034080565f003aa4837a4f24d0003c0805227001b6880062c54cc002407e9ec003c08001f30097b4800a0800e7500112880060a5834007a2d68080024081230d0033508028081d747000180800c080130700b838806e080107b01ad4c80041c98fc006c5b44cc000205271800583577380074081140100011080e879374002a2,
  0x9e01fc00920255b00018080030100dd6080340801ad50041b8804a0800ddb0027448160080462700047480020815c73000b20810623cf7c00aab44ac000b80c225002640800503117858846a0800761863a1c800a0836d010005a0800e080be5d00013c807c0803c2904614c808c08b6cb90000348018080013d0251cc80428fc840000420d73800560800fb5060fbc800a7a5188003208033a102d83c808802616c003c0826f030003548042080351d02a918800c024ab0000609777c001408054b30004dc805a8cd5f80078080591b02a548805a0c48f400704c7b74023c60d384003c0bd6d59000004803084c484005803b70c00020814093002f8080520800b4703cc0c803208003b901e9e8802abe8c340058080260f002124801a08204e9000d40813846087000e41aec880234029320004611af9c008c082387b0001b4821406a2240018,
  0x1df27400b602c3300034027f48009e053c14004e1ab79000d808061570003a08180621820058e080004f64f1a4808e08027c1002e0880081b64a8002208030a902eb3c80300800655003e7c803208001d3097af0801c0800d0f0218b880120806377010a6480182e81bc00800800241080026b0076ad000a080006d08000712f1571002008032170233f08058080079f0ab18080544acc5800b444d0f00018080028d00edc0800e08003d1013ef4801608109db001a8881688eae9800802090f8001e081c45f0002a481329bc25802e62084c401ce080007f080008b13aca10002080075501013c8018808c3c005408007db12755c82b00803145007fbc800e0ce9480022082fe4900006c80a413a6fc00120436480058080038f3e15b880500802441000a88803c1d2210002e0215c40018029b140018080060700a2b480240744e400500800e090c7ffc8054080079f003bd48028,
  0x61d900003a01a3ac001e09a95000480800bc3111cc0801e080fc0100144c80120828d09000060803825d11000220800a8111ae64806008120170000fc809005de4c014008124690007cc817a080b1f10002088072080b647000ea4806a08000c7080010d08a2a100200403a0001c08045130008e880360ef8d40006080013d2944b08054080015102c8388018089358005c077f6000a80806f4d000470821c02b64800160808a0b0051cc800c1ed1340014081ec07000274801602bb0000300803d9d063120805659d01400540809b8d0058dc804c08001f300903c804a5cbd6003360610fc00402c8b24000633cc48007808000b506d0088018080a6ff000498829003d508013608030790051b4810a127a78007005aaf80002080281f004e44802e08011d10d39c88030d2c79800689e3348004619c20c004e043cb0002c5c1758005e,
  0x795fc0074065cb40084080078d18df6c800a080029508004070062e90050080017f080059f015ba90046358e3c00300802b6f009174801408015412b169c8064080051100da7c800e080080f0b2e5080640739f8003e4cb55c004c08006df01089c8194609d94005408ab84000a080081501155080240800d010e773880061585ec00080295640018855664004e0816009000140826208026ef00407480e4082df79000894824608010c10022388066080392500db84828801d934001808000b3031dac80440800b930fc7e4801e20da4800843a8350000423fef800324d8e4400164f08a8004e09ede4002408248ff000f6c80140802c3904286c80181e915400240805215005d8c800a221760015805891001d8080006709b640802c08007eb080c9880720802897002204802a0800925031150809a03f83403b01454b4007e0d276002c414d9b8000c,
  0x755e000240802ce907fe6880ae0803a6701a96c80e4081c6bb000344806c58a8cc013e1c7ae0003c059368002a08000298abb64801c0843c09000114803608164030007b08030b76e7000144781c8001808032b308e20880a6080011b685b3c8084317e5c00f0080bd61000aa4804eb247d8006e082d70100035c800a93154800120802fcf01c5b480020802e570688308036a516ac02f40800287008854813004efb401680cbbbc013411b39c01fc49be340120080232702b9ec8038080264b00388c804208050ef0012e8801c080006d1ab680801408016ed1053c8807e08031db006244801802609c004003210c006c0468fc004408010bb00be6c80040801d7102a65480440d3cac00d00e8d3400060808c3b0064b0801208061e100a8e48002080041b08005950074f9003669af840018044f8c000a0cb928008c5a932000241d7b380586,
  0x81e5bf0013fc800a08016d3001998801a0802c23016afc802e087a2610001688012121b24000608001250b6fb8805a15a13400b401c554004e0801327428ca080320e5bf40034080279d001ddc8012080102501a73080020808353000574800608001e7008a2080ac0808c81000228801a081ebed0010848010080836500f1148080080080503f8848088080013d72248480de0800e8700160880d408016090533c081ce0800af352a25481021be620005a080881f0008e484360800e57142800805a0807dfb002bd4800e0997375000010801c4be5f8005a080097105886c80240840847000204801a08005b354110880280800347008148801a9f473c005a06a130001e0807d330009c4803c0228940034220fd400de080263500943880544a4d500038080013308004a3017aa1004c08053db000708801208004fd02df54804a0813171000c5080301b8ff001900805c0f0002d080a212d5e402be0b8d1001b201cc240006,
  0x128464000a08000170c60c0801e080016703ac148012150de0008c3d3288001808008530023a8800c0800683047f008006080020b4d5ef4800c08008ad0243dc801c081a0a10002948080029d2c0036080554f0094b8809c08026810e4e00835208002f500f1d4838a178698000e0804e37000fd48042080486d00fb78802e080076d002094805a0805ebb000528800208009f75f3704804e0bb148001208035b700121480340820135000924804a0812bd1000c68807e2777fc00720a025fd000008802808003d100be98803c02df30001a080187d000e24800caaac7c000c08033730111c48042089b19d000028800a08950170000b4804e0800139080021d00cc19011a080004703a944805008004c701e76c80400866a7300006c800808056b1000674806698b948006a3800003aecbe4c098080093500212c81ba08007c3be96b08038080eaad000280810c080290304723880a2a5b5a405a8089c64300002c803c1231dc00727104380006,
  0x800fe90014d08024080035b803ce8802613530400180809a4f000bfc801c080028d59973c802a02bc20003207fb04001015fec40096a943700006865824004208001b1d6aa60803e080e3c50045f4807808022ed0289948058099f84033209962002ee0848f910000948088080f7eb00303c80142d0554009a0665e8000608001b7b6a3248044080062f04730c8082080b417003f00805a1a676c00060801df9123fc0804808003df15405081f8080060d0b6c4080504ba360003c080330708048880103000003906fc8801e08550a300003c8050066c74002a0816169000428800c474940009a08003fb1d0bbc801408025f70034b480480991edb000014803608406a9000248800a080061f0646d480600800be13fff0c800c060264063e178b8000a0150cc0001408002f9018998803a0803e7700042c803e0269a8010c0800e350120f080d827456000f0ab67800056,
  0x801517004e00800603765c002c0800e711625fc801e306520001208005a70105a4800c717df4001eceae080010d52bf800240c9780000e08001c9021a3c80b420cb34004c06c744012203bfe00154080d5b900013882b80800185a12728804a080bf7b0085f4800606b2880064080003d118e6080480800f2902235081b00803ad5007fb08008c56d20033a0804ffd011a0c801808249430005048008080099b0060a48030082159900128c805e083e1a1000090802008001a51a2130800a135834001a0801b911df6c8801e02748400a208c0be1000098801608051a700d2fc802c2d110c0016080018d080025900ff7900f008000b3023b6880c2086596b00014c82b00800f430050c4809c061794001a0803e6502d9c88024080405d006860805408016c30dba78803c082a800012080009501e4dc811e180000ba91520803e080018500aab4828808661190001ac8132080009d0559d0808808001b70131a08018,
  0xa6e1800125179bc0014083f87100017c8012531328003c0800e59016f0080660808ce9004e3480a033381c00300804df900e0dc800608009fd00d4b880b00800095080014b067b89000c0820b3d0001d0803c080015d00f7d88006080007108001f326d0ad000c38953c000c080149f001a3c802808073c90002f4802053f9140036080044f00616081e411a31804040800617006e5082c40800ce300e548804c08001eb0d2ed0801205619c00660843aff00048080620808d29006fdc80480583c4000608006f70109a0801803b410001008003f11b47708020080042d7c75108046080b39b00bb8c8024082192f00039c80de054600002a0807d3f01676480600803b71001d94800268247800283103f800803a005800a6081096300054c8240d8d8e403f2a9710800b41e988000ee1f26cc008608008e9062ee8803407d1f0009c0800397006a6880980802335003f2880120801b370fa7448052,
  0x802ba9001bcc80483f993c00620800083097408801c080f0bb000690806e080201b0cd67c809a833fa0002c08000a3080033d0538590036080036d86d334801064de74001e08023b1093240805626245c00c60477c8011e04d1b40066080028d11df00808ab54cf401080828d8d00018c807ec7a3a0043e02586c001a080089f0045b08018080006b0ff80080100803eef0005a0800c0307080006080017503660c80ae0637200056080e14f0001dc809c01c0cc002408400750000648004080195b03b34c81620802173000b88800203738400120a75c0009a01e5c400ce0800bfb00197080180285400028080016f08002570170d1002a080029500aa4c8056081d0f3000550803c080170f001978800c080050b049a608078028ed0004633f8dc001ad2a3f0006404eaf80150080006b080017f02b0c904e022d1d80228080cbc30016c880620801159001d3c800c0729a4003a,
  0x911540046031c6800260801e3d00163480220816bdf00196880b408013df087a80846a08ac4c900001c830409db94900000c801a66bc50001808006ad405340802e08011f51c89b480120801d7b097140801808009c71916108002025ad4001801c45400160cdf50005c080013908003df0464990006553184000a06ce8800482046a800960816a230004ec80c8080610f0015a4801e080164f01cbb0806c051f08003608249d300021480100807aa1001b0c8032378478002e080003508000c50ad8ed006c0804cfd001974803c032cc400b65fec70002207c044000c08083a700021c80300800751002b148222080451100201080c6080074500795c801a075b3001600819acf000e108012085d445000144800e09cad00070207ed00080080163d000a3080c473579802f008003d103e00880ea080038f01cf1c8012116e10005208019c701203c80680802a4f01801c80240b84b4001c,
  0x11b44c000e0808fd50002c8802808000610284b8802404251000ea48252c002a08002e38addb8818c93aad0004884150000140800d1300491880840c101000180800a4903226080040385f800320821b090001b480a84fff24001e080017b6d81e880300a6618002a0803821000eec80840800971002e8480940800a31004a4c800e0823f3f000248804232837c000c28054400460800059057480804204605c004a08162c50031a88042021d6c00180ac9b401ba080038f00594081a02477000270080006711a860806a0800a9f65e08c81ce08001df01f650801e081f4bd001164806c5b24bc00020800c735002b8804e08015b500c404809442ec64004209603000180800ed107e060803608003fd14985c80062c57580056639c44001e08004c1046c408054d93ad800360bdf83b000004800c08020c3010e04803c080019901f03c802e080b4c70003c0815e,
  0x8030fb0006e0823e08008bd0f84cc8144080030508003df004fbd003e0696e00018080332f012df080188cf200000408000c7080016f2558b9001e1db56c0042080010102b5a8805a0255fc00140b97cc9000004808e080011503cb40805005122000045115d8001803baa8000e08c9d4005808002410211ec802c3453f400e20803bc3018d8080fe08092710002cc816209266d9000040875008005b314afa08040080021d164820802c0cc4a80036080085101ef94802e0800419a2a980805c0800175080035f0201e900163aba1400320801237001df8800a080263b006ad480060800907003ee8800206e104001e08927970000288016080051104686c802a7f2d38003c0748e00008082388b000bf0801c04eb880020080328d00b668801015e1a8005a0802f7d001a4c80060b80c80062c6919c000a08015d702ece08024080017b06aa88815e020944057408000b50212c480120684900006,
  0x93274500000c802401b30c00200a2813d0000148058080043f0b27ac807aa341e802b0b3b728016a5d5b24000408010f30849fc80180802a1d0009e4801408008bf04b2b4801e06f5a8005a13a14400042c9f040012080267b001158808c08bc015000050801c080008345b748801a0800d2100250c801c628df4001a08002f500ad7881000801169024cd880da20e89401b608060cd0004d882d40802b8d02b0b0806e08006830219c4825208035710478d08016147abc000e1084b8004208000e915b404800a406230000c080050b01e798800609186c000c080028700e934801808006ad00c294810a0617b00058100000d6b1900c01808440e1000150800c08079af001ff88036080062f00521480fc0297840002080049d0483b0801c983e38005c08014750030e080663cb81c003a0800bfb18bca080b6080d02100023c80120800f4300c1f080f00800f0d2c01d083be0803a6700614480aa,
  0x26fba40056030c58000608022a303275c8004080262703ed0c801a084d10001c0c80e800380806d3f000bc8800408008bdc720c08074080ae4d000328804008475330000a8809e181d5c00a804168c00a208000a703c7588028384528015ed83d1c00c00362e4006a02fb38003c0891ad5000090802c4aa118000a1b350400600803c5b005ed48072080079f0112e0839e08004c101853c8022a4fbe0006c08156f100205880900bef38018c080bb610013b0800e0808c0b00032c801c0800e5704e27c8012080006b08000df0d8019000c080002b4d7c00807e7fba44001a080175d067630801ec6dcdc005802220c008a09dcb0000801c6c00060080247d0aa80080722b3da4007e2169a000360b99511000004801802767402100803023002404838e080033d509cb8806e08000fb42f7fc80040e95a400060800161086f8880860274640094,
  0x27628002808035410016f8805408006830dee10816408005810237f880dc0800b99024f90800c0807633019f68800610e59400320206a8001008020ab0cb38880180802b33004c98808408023bf0098d0800e080069d091f6c81500803c6b0523b482166bb58802b237644401bc68071c00367f33a0002823af90008a0828ec50001a4800e0800a673942e0800405d558002408000d3080010f01971100087c168000c4571158004a02f7ac006a085e279000090805c0801d35023528806408000f1c48ab080ae08005b3472404804208005ab0084308018080f30500210080600800047080006b1d8441003e08060f500425c801c83610c000809f094002218baa8011a361b9c00bc080721700765481ba08e8039000018808a080094f002ebc81b0049af4008c080056501560483524183f8004a02ba24002ec5f118005609824c00120b75dc10000088018100001f39caa8800a,
  0x80035f11db8080423e42bc0034c0849c003c08008bd00a08c803e1a56a0007e0800f3100155c803c03796c002a8d71d800460a06a4000c08a92dd0000548012088dc950000f0825851072002be082997100009c831801dbd4000e0800511005a98800608057af001d2c80cc080571300dbd4802426ab44002e053f700030132150007808008c3004800817408003350073c8800205318c002408003731d60bc8006d1bc40004208d240f000014801215ba880004054450001408003b971f978802e080184900ae6c802008062ff000ba48034083b7bf000114803e2870180030086b1801ba08043bd001d1c80b4080023b02855483500838de900004c80061db480002e079a1c00c623c5c800620804751006284808e080018d08001d300b2f9005c10000174a3e00c01008001010a33e0806c0818bf3000108802a1c5174001406e71c00cc1d534c0006,
  0x1b218000a0725340006655ba8008a080049358605c8002b8f9c0000a023604001e1cef30006c080fabb000228824e0c9bfc00ca0bb878000c6affb004f40800cf7008e588012080a0b700073c805208002f9080033700df21000c080015b080020903bd1900080d946800040804625021e7080500457f0004c081052f00403880681cc108004e0801c8d00b72c802a02d818002e080838f0005648096080078d85bab080440801591028478800a0abbac0098080af2700024480340801525011d24801e0800049080020b0f4f8100240800923018f18803c08000531baa408090b45a60024616143c000620ee78052a080cd9f000274806608d3080030077158005a18d0ac0060080029505312c80160806c7d003d68808a7c58dc00327b1f700022080091d01ab2c803215eee8011808018f5001008803c0c2160001a18463400241cbbbc0012,
  0x6123c003608002ef026bf880260800713002c74801603d110006006e310000e080021d0592ac81d82a53ac00500814b8500292481c00805d67006bac825a6c1910001008002f505e6508036080ef9b0010748006045768004e09fc82300000c80cc1147a401520c01c0004605dda400e6080052f009d58801205b7440052080025f0076208068081ad050003b08018080079d8a9ce0805408007cf37ff8880de08008290052cc802e03d0e0001408002c50093588040080064d58039880420802dc5012c3c806cdae9bc000e0800581023440806a18a98c005608011fb007cc0806c080032b5a7e08800a65d06c0074d00edc01867da5e00216086b29900002c8390304c94000a08000712f9e8080060803b45064bcc800c08000e3a4b40480f0080249b00264c8008c641d400ea4930a8025608021fb053c048032b4cbc8000c120d30003608aaedf0000448006,
  0x53b2280022080030514856c803c3f06cc002405c43c0006303c48000c080152b0356d080b008001fd011890800c08004556cc028803a080015b00afd480020804b770015e0803a032544005c0224d40082080017b03ec10801e02d744004812d44c002a08011630204f081042cfd38012a0800301004aac8002081196f003fb080ae2f170c005e080022d0566e8806608009ad00e5bc803808039a7003214801208000ef01319880102a1e18002401c89000540800cf1002988809e08017f30022ac83fa0800f7f0046c880020800175009bfc82a40800ce50032ac800cba51e400266f1b28002a08037c9001e8c8016092f280006080010701473c808408002e3009114806c051fb400f62af3300044080179f0040b880100802f4d00d9c8801a1bcddc0046080091d01d3b8817608082450009f4809c0802405083ddc803c089d7db00002c8042ce9b180016029fdc0024,
  0x3b66f4003c08006850095c480360b1078003c088b8d10000c0800e26fecc005208000653b9e80800e95b33c004e0802db502b8e880baa9d3d4009650b9b800660800e4b001504801211cfa800280f13c8001e08082cf00612c80060807219012f60809001a580001a08044d700985c8072066bf800d210555c002808100a30000fc803e080ed11000de880ae09c9f400a831d2ac00ca08030fb00058881f20801da5004dac83fe122248001008024d70658388096080013d21591c800806992c000a08013df2fca788036099c11700000c801e1d97c0000608002831bccfc803208001f304447080480800a7b05104080c003cac001020dc5dc00524c6338003c081b2c500036080060808baf00066c801a080170f0085a0805a0800f5903e23c8036066ec0000a080be8d0008f480240d36d40086aa7d1800068d351405ee17f3f000fc,
  0x646f60004008004bd2c0460802a090e7c0024088b6c003614eea8004e1fdff400060800d690033f0800e080628301262c804e73002800284fc6f8019e080467f021bdc801408003d1010abc800408034a506c42c802c080298f0057f4801601fa88009c080092302238080aa0804787007d3c802a08182210002d880fa0276e40242085248f0000a081c008277930008a0804a075644010605d3c0002c1793d800400802ba502dd38809808008531c7d68800a2b911c00f813dd7c0016d9bca80024061bc0000e0e8124001e288838005408011272d78408046031d7c000c0800f0d02315480320801319007f58803c924640012408001370fb6288074080110b008e70804808016d9002f808034080205f001188874a08000711ece1c806e09a838001808000bf14aae880520802507033c24800632b8d8001808000df080043f0136690006082eac50000b48078,
  0x803d97001794800e0800dc70024a080480a1998500001080f00800d1f164dd0801c10189802ba0800959007634807c03992400088add54000c135a1c00400a2e39b00000c8002044de0003034d440001008003b3644be0800808003d102dbf0800607372c0022338dc0005c0800ae70164a8800a08051df011c64801adada40003c0c960800c608075eb00022c80060d3e70004624672c005a08be1ed00003080ea2944a4005a0800acf05632882d601f32c001e281100003808124b50003708078027a600072084b2400180332bc0048080090520678c801c0806bef00492c805059edfc016c06900c0182472648012c3bbd3001600801f75003ed0808c080375d003f98801651cd14002608009075d7460800c08003b34db718801e114064005808006f70100a48012080059f01927880cc0808db500876082b40dab2800cc,
  0x8011e72dd0d4803c08070e50013ec800e08b82a100004080a0080103f052200802402cbc8000e07d464002849de44006c0802c59003c9c807e08018a703d0c880060bcfc4002c62ffcc0022a29030009c9e4438004808032d100052880fc26109000aa4468fc034e08002931ccca0809c082d52900006881900801e2b029688824201b55c001c618294003c080002b6be3ec8030080913d00108c8018c5dad400422b00800024080047f0a9ba880ce8f81bc004608001f7080037100f871002c08012b500339880360c1d440010080051b003edc8008035b6c007e080035f19e8608040952320016837c3b0032a04869c015008003cb00728480020831bfb000668805880e578002008039b3001dd88030788d88006008019971ecbf8801e529c3c002e041cd000300854761000210804a0801a87000a4c802a080d577003cf880460800be12a2b2c8270,
  0x8004554439b48030080022d00d9cc8024084b2a100027480400800e8f001b24800c080010d0575948002080640300158080520805a2f00aa3480540800be9005b44826c080079f00b5e482be0801ae300f460809608012fd00b7ac801e08013bb18d8288036081755d00253480100812f49004344816a080219500c848806040322800464c5924002a649e48008c08000710793608298023f1000602a387000020bda65f000004800c08030d705264c80100800ffd1a052c800cc79f2c005072d16c002a08127c9004208801c08016a90126f08002032a2c001e802430001008007e100da708018042660005439112800720940bc003c080191506063c800208004c70038d880880205f800c008005a7003cd8805a08024170354fc803e0804855004c8882e204be4402a6080bcb9000398815c08048f701ebf0807208031ed00063480520f8358001e083688100075c803208204eb000098805807bfa80012,
  0x804357002548802e02535c003208086e9002858823e08080e100315c81a00800e5910f4fc80040a54bbb00000c8026817c48001c02e830000c08008339cf888801403985000400801d09001c50809c08079f70009d8802c083bf7b000100809608002ef0081ac82080808335005c3481460876bcd0000288220180108006c0800049080047f0e9821003e46c39400422df460002a08003290242b480300803f3d02588c80663f96e000120822d6b0002bc800408331250002648024080033d18f54c8014091bc79000014803a08000df11127080e60469e4001018000077957ec8006080316d0083b8809606660c0026080a6d50001608024029378003c06bfe0009008000ad45c6408168080004f080034704537100040884b800e6074e9402f80845037000174821c080568d02daa481b01b0d74004201b990000847858000160c321c001e0800a1f0161e8804a029ddc0030081ec910002d48030,
  0x84cb79000054806e28ff4001020818e590024d4801c973fec0018080352d000984803c0632ac00060810f030000f08012081c13900039c80601062540008adcd44003490f75c0012080810d0157b08012080004708001332e593d010e30381001220285140148033ccc000e292ae0007808024c50e30b08046080065300255c80021f8220001008004494d1c00805a080020b080035b01ae150018c3e6ac00cc397764005a080d53500081080a4037b280046080017f96d6d4815c1e747c014a0800b5d00e3d0800e748c0c000a0800a992a5e80802c083bc110004a8800c080c9370002308064081159300016880fc67245000805f6950047e06cf0c00b6080c11900588880307618a8003a332334015008003f100d64480143d04440024082c3cf00008c802208012c10086408014aadd48001e080009708002510415f5003608079ab0002b0802e080229f0031a4809e,
  0x80103d018f9081be1f30c400300a93c4003c080c6dd00502c8018080020b00c8e4803431998c00680801d4b00766c800410fbcc00503b31ec001c07dc1c00141a593c000a0800b570723a88054ae3810006e0daf7400c4080544101101c808a080018dc3ce28802008056ad000e38800c091120002408155f3000928806601b92c047e06ced0037a4df0440040080100302cafc8012080193102fce8806209147400360822e170001e8807201a03c000c0800edb13b064800401cf8c00500903ac001e63a34800100807f4b001158803001e13800560800fd917b71480721488f8005e0357cc00380801e4903d55c8028be06ec00420800239138ac8801853ccb8002a0802335010914804802b17c00440806b95019ba4827608042dd019c30822e0801837015bb482d02443e400de0800aa908c70880220f9fcc003c,
  0x458d20003c08dd18001049efa8003c080183701e690809808d09ab00002080c665bae40012082ebb5000b308022385bcc0026b65120000406e238002c0467c000460801e0b00fb4c800e08002bd01b958804c331e0000e00800599129c4080420824cf100031c80220800a9f153e88801206a4dc00da08001af06b0e0801e09db440084bc5da4077808001f7014f4c803c0360cc009c01abd4000608007bb01359080080738a00016080042d0b508c80440802e93000584801608004b100aa40805a0803f0b000c9c800e09ceb00022026ff4002602dbe0001608011fb00da7c80268f90a8000c027e5000481b5cc000180d01f0005a0801e1300647c803404464c0050080069d0189d4800a6320400008645610001001be70005437f998014408001071c812081865476a4048808013eb0053e480ca,
  0x8115090004f08010080050b03e190801a49f90c002e02e2c0002c08003474bafa8801c02a7500006080016100a344802a444f30000e08001991e608c80040801ba7020f4c8050080040984e1f48022200658000c082cfcf00015080060920f400b60f1cb8005208001a301a58c806e1b2528009a0801e7100278480c002385c022e0808e69006c1884da08042e300d1c4803c15390c002609e8a6500001080a008001a301c95080f03d9ef00006084cd5700011480140800f5b01e48480b408051b9000ed4804c0802d1d00102c8002024e48000c08140530004c0801e080157f15796480360800cfb00572880240a8cd00006314a340066095248002403727000ba08013bb024d3c80102466fc0008570e24004208e2e800060db22c001e1525c000160800c6d02951480140c4634003a080033d007698851c0fb94001c8296af000c8,
  0x80011b09cf90805a68d9cc003208005cb02fff8800402b8f0007e080074500989480260cf3f8005422b5c0013e9679cc035a77f2700096bb73ec004008020290bc52c802a08010914063b0806c0800a97cbd4f88024087b28900003080140800e8f44a2688034081eeef000960824205930c00cc027314004c0800a3d03ec7c80024b903800b482564000163301ec0024080178d09ab848006080013308001fd00cb41003606b7e4001e022728001a65270c006a9c3330003008038570004508002046c1c001c3a4afc001808e974003008000a7080022d1b8e750036072738000832e838010c1b8eb0026c0800ef90256e883000896ae500005880100335280006080b6290002948014080044f02704c80820803571005fa080140883dd7000028803a080002508003550665ad0038764fcc001e3052e800784bd2e800f60e50240246,
  0x143c34002408028d5009f9c8008081bb8300186480a67b1bd8002408000e5587a0080d208003a90048e481e008003fd3f161480323682d800de085df0b00002c802e0800287211320811c465968000606a0c400100c3b6400060813fbd00087080267d5204004c034734000e1a2cd00160080076d026f70803c08001070614b8802c0801fb50245608024080098f003598805808003972cff5880d40800d4f02d280822e02cdf4011a08009d90057d081061abc44019a08e4b000a6d0665c005a0801d410089108024119e08001408005fb1481c0802e07847400f8084595f00010c809a0800e9b09a5c0803e0801105000df480460806c8301b2e8801e0b6244007e0801003035e80808c08008a50020f88054081500b002fc080100800407041820805a14e704001408009859cdd6c80fa08001b7080065300ad7102a273c3c4002408ed1400546e45a4001c8352e4008a,
  0x93d35300002c801601c1a0000608021e90b02d48062081a281001ed080d608007f792eca480140810f790001648060223aa4000c046424000a05811000360800dfd0024b48042080032902a4e0806208001a3080037300f7fd00fa3ae3d8001ed94514002002b034001e080f1e700019080721f1dac001008001af0106bc800c08001e701c3d4803c08010af0471b4800804153c001c01bcfc0054057e64000c126dec006c08009ef00f2ac80ec0f286c02703253cc05e208003b905980080060821aff0002b48024084cbd90000648052257658000c080062f028170801a080019903b704802a54fa78001044bf98000c09c450001408002390c1d188028bf47f80048080243d005088802408020270f0060802c04fc58004208f2d3d00002c802ec1963800600800ed1015f188012080a91300204c801a1a41d000880803fbf000780804e0f73bc027c,
  0xd4fa000d80c0f900036080240b01a4e48032080079f08008510022a1000a07f35c00ea0e9a780002080cf6d001d2c803cac3fac00280801b4f0012b480060800cb3002b20802a082b72100015c803814ad9c0004080052f288c84805a08130b70001208026080269b001e8c8040080a4630005f480320844ec90000708060080127d0014f080160d4e14003c080d82f00420c81280801b250027d481440801b3703d72c8102080e6290005f082fa080220f0c3ed48102080015b08004c702e299015607a98c007e6032f000c008001cd0db650800ad4ced4002a118f0800b434d400000246fabc001ea6dfc0003a0a2b39b00000c800c35d2dc006c08000e9080013d1669ed0002080020b09ae0880280819b230000a8801808077b3000228802a08056330023dc801e0828fe7000258803c08003b302a5d0806c08dad7100004880a26b4fcc0050195c4400d008004090e0fdc814c1d449401c0080abdd0046ec8428,
  0x430e680004080035fc2f6d08018080bc3b0039c0803e0800a8536400c80e808023ef07a0048048080a373000e34802408011ab005ab4815e092720013608425e900003c803e0808d0d00707880480729b8012cce91d000f44d23980042080142f264f54800e083ec4b00018880360802a1301da1c8052080023b0766088018080110b027618805008f3f8009a080399100204c815c08004ff00fb04803e17554001fc0803a5b02f238803e078a0c035acded58001c03bca000060800abd00537c806e084298005e08026d500330c800e081008d0009e08024070e3800540802e79010b5080520802f0b005e14800608002ef04ce008014080013704f2b8800408006a1031cb0806c0800e6b063a98801ec0bff40014023ecc0102052c10003008015970031d0801e080739f018c64819e0801ac90bf69882a4080035517e7d082120800b110b85bc8232080016723f208801209de20d00000c80a408029050082ac802e,
  0x800ac14e1880800a0800e350a6a04801e6085b00002082c807000b7480640800aab2994e4804e6c6c180014080042d00c9e080760801a5100177c808c081eb0b00124c8022027318001a9b47840036066638003a66e2d403180a8abd300000c833e0803607019328804c6f1b000018cb5d1000200682d0003c080094dc3d258808208002e308003cb004f15005a1eed6000b00811a250023008012080694700133c801e0802773005020807c37cf68001e080353b00fbc480664988a0002c0803a13001048801e07290400226466980012080017b05cf1c80aa1ca2f000b408000e505291880b808012cd3a9398803c0800d3d001b008032028b44025c0800c951cf884820a080f071000c3083c8088872d000040804801bad0002202bb54000e095410001e080037778770c8034084ca8d00030c807a080238311edf8803404c2f0005608000b301e26c80780800773002a44801e,
  0x28e10002a0800e9b002824804608027350185d0803c080043f100368801e2d9e7c004208138a7002b38801e0801b3103a9a4807e192de0003013a2800050b3fda000283148b000440875119000028805808086630001c883920baac0300000480943dc7dc007208004cd625a288014037c0000ee09554ad00002480d849d424001408000bf02096c806a237ee800620800a7501fb14806408001fd0183fc8032540ff8005260b004000e464ea8002a08045310007e4804e1571080006422c2c00280814d7300159c805620edb00186080276d00440c817e0800ae70029588188080a0db00018883be1834ec000608a65bb000030800c027a38008008000670727e8804808002870763188012042c14001e0806b57009a788070080015103b538802608068e1000a6c803c6501dc00d2080038f0b786080247d6a98003a195c24013408021b5029824801e,
  0x800751005b2c801413b97400700a0152700000c80120800e5701c818802a0801f0f000ad4805a080062f1b0b4080500800593003d60804616104c033ea3b8d800a603ae3c00183000003b3425cc01a0a8cb8007e0811fff00191c817a82c8f80010add2580054491af0005a08001f7162864803e130780008a32e49c012017bbdc01f2085ec49000298805a04c6dc001808009c70022e4801c500d0c0018040ecc001208001bb7ac328803c055620003008007db00870080ae080033b010674808c083ee5b00022c8376080a2f70001e080305ac540001e083712d0006e48020619cfc009a3ea1b000e008129e5003b50820eb5c53c00ec0800301520594803c022484000408001d300939c803608bda9300003080660808d9b00099c800c080094f018d8c801a1845c800826d721400501bb0bc01140872e7b00014c809c10642c00d2,
  0x800a859be1288030082a64f0002b880a4081a35300038080340227580030080594b00064880de1bad3400061693b00108080398b002a6081b8083e07700011085b008002830b6fd080480800841040680800808053ff000730801203becc00040802f83018e04802a08000a34c4df08014552b18000a06ccfc0018134c0400060c6018007808001cd013fc880a808000c1038d7881160c6aac000a399c48000808f67800540800a1301714080ca03e784001408039eb0012dc80220800089020ac0800e5b105c003408050d5004734801a0825949000938822808024fb003b78822c08020a10431a080fe080430703643c80fc08076030004f480dc0809941002d0c80b401a5ec001e08001f700c930803804592000649414480062080976f0009bc80540649ac003067a2b4004e05017000c41876980006931df400140801b73000e9c80760806f83007e48802a,
  0x5dff8000a084dbc002c0a57c401f605c64004160811cb3001004804608000c702668880de627aa401fe0338d00002080172321632c800621a0c0002201cecc007208004eb011da880020814503001a548052138270003824a58000540355d8003a086a4750000b4805a080037700f4b080020807079003fc4801e43e7d0007e111c4c007e080130700c5d880b40800d3f008b90802ed7ad5c001845d68c005a0954193000030806e0b1844009c026c1402b20802db300156882ee07ebe401f808038d7018e8c803607f0600028080103f026cd08036080554f01e8c4801a080a0e50035f08046080472f015dbc801408007510025cc800a6bca1800b6080079f86c75c801604eb70002a0621fc003c08564310000e480180800f472e33d4800c026f34000c08025cf064efc805015be0c00160a16b8007e08000a302646c805a,
  0xb4d1e300000886121e70b40070080013308003f1011a6d0080080c24000c01ca84001c7fadfc000e08001cd0255e8801c064050000c080036d25cf0880202f32180030080258d0006e8802e09003ff0000548018080027741e38c80c0af074c00060802eb1006540801208014cb00ef7c800c030b4c003008011e70b0f94801a0827b990000b080a80801cc9006760801008011474a958080900809af3007ce0805c08257db00009880420803f0d00071c810c0803d03001e5480c20819c8100209880b208501f100012c805c425624067c6deec4006208004095e79f08004072dc8006038f928001208018b30015b48086d36498009c08002092b6180801808018eb0b2510808205dc8400200802719002854806a11b728001e0e2824002a080005910b61880d408002e72470008028af7af0003808004b1003d40805a08060650012d4806c081201d00037c8036115168003a6b0904009e,
  0x821c9500007480105a3804009025b0cc009008000a701a10c801410e254002e0e1bd0004e8afdbc00020c64f0006c0800ddb0041a8800a13bb1c00128a516000ea0800cbb00498c80ba2e73b8002001abb80030828d18001c08004a3201180804a0804ce101ed4c80f60803d19010100815642f2fc01260802aeb012448801001bfa8000e164b0c00642b9efc0012052b6006e00810e170014e0815a080071f0042b4800c0806caf00396c80300807dad00327c802a0f4920003208c35ab00008c801208002812759c8800c077b000028080002b080010f12fed100200912d830000108016045c6c00145cd4b40010202614000e080003d08000b3a8e7a1000a0800cb9933a5c80961bb5e0004e0827a87000804800c053a3c00aa68483800041ae2f000680814f57002ec08060caf900002a0800251020c74816c08014e700342c824e,
  0x81434b000170809c08101ab000f38806abf9a6c0068080035f06fae4804c08000c50800773016e0d0102080d7804ee083541f00089c801808a603f000094802408011ef001724806c080062300367c802e3d8ed0003e081619b0029a48016213438000616cc440066080003508003df14b591000c029868005a080069d1de3bc80bc08002b320ceac823808003b300ab3c801401b23c000a76e42000562a794c001006615c00320234b00030080016fa2c9b0800c15e578009617bdbc000a67f27800c20323bc00360800071041888805e208254001e0801273000e708006080009708001513a1b7500860800ce505537880ba01b28402da2309d0016808000e9080011b37e001000e0f2974001c08000e3216a74800814483c00220803e57000828801a01a9cc00ac24b97c01b8541a3c03660800c5f02cbf0805257ed54001e64f2f000060800b9300dfa48038,
  0xf2560004c0389b8002c08005c92dc13080f00817843000170800446e378005008002930094588012aa4c0400660db6680474109e700052080055100621c8036222d80012e24e924010608b06800983523d801440b28a0006008008410f4d608004046788000208013190449e480542e65a400280cd4940018081977700039c8002080a4d50002f8805202e14c008a080051b07035080120a838401084c69d400600807633001a1c802408047a500036c8068080820900318480fa630a5000a2146f7c02e4080179b13a95c8162175d6000ee3d0ac4001a080003d08000e5d60611000c082eb310000c880281c49b800900800eb9003cd880260c011c00b2080060d0307c8813e081b04003e08004e17d46a0801e048274006608087f70101488006aa11340064025734000c124a94005c08067bd01900480d2,
  0x803c8500194080340821bad0000a8809008028db00334881746e2350007808001a5028aa0803208187af000604803610cc700004dab638000e0800eb7002054809c1f8d7c0018080005908000612db50d015a047a30006608002b3852744846a1ce670003a06a3a4003208002dd011b788004023df000242069e8000202cd9400366260c80022081ee1100008480780a5bc4001a0803481031a50801e30cc6401c0080287500060c80982d1e0400602d9d6c001c08002cf39906c801408007c90703fc81420800c9d00186080d2081ae9d001734806c080084106dc448098080206900132480221126b0002608a9c40034023a54000e08000ad080029505a6a100240801b4f000e48801c080002b90cf6080441c7758006408000fba674308068057740004e0800a21001b5c807608017cb0011588086080607901ceec801c09f93c00a27d9850003019c4100038,
  0x1f5a80074080855d00214080fa01b3fc033e08127010001d0803668a244004c104c340018080899b00735c806e080125303f8c0801e01a044003c080800f000904800c08002576a1c74c0520806f3d00ad1080440800fd30207888028080d1c30007f880f0080006b27562880c008a4da700001880aa08008f5015fac82a608000f1080013701d3a9000c53c7a0001c03f048000817eb580096050d4c000a05e938002c080187d001d00816e08025190bf9d48016080e0b9002aa8803c080164f164b80800c08a230b000018808a027aec007a080141b003220801c0acf08001e069b04003208250db0000c8801808086d10082a8840208031270140b4805208006f1003030805c08002690800347013d49001c1232400014080933b0016b8806485b9300006080195b000bdc80540809bcf0005c4801e0803335004c2080d203de9c00e6082170d000130802408e4faf000038817808005c98783e880b46d9a100008,
  0x80021d080028d00b9b9006c08000890e1b7080488a5fa00024080045502bcc8802a08078970002dc806208012fd17fc00801808001150d6b10803c02b6a8002808420d700004880680800aa922e3e8828e085161900029c80c052f394002e0800257019140803c080c853009768804e2f8f2c002408718c00aa08000e5042f70801c0806ebd0005e88012080d321001194805a080009508b380802c09cc580060078938001608020c50e4864813e0747c0005a774cb4002a5761c802001e37a8018408017c90063908006080002f08000bf79a845001a08ca40f00007080d8080004f08000df02f441003401c0c800082b8e78004808032290005d8803a2a4a7c000208005a70b35c081062745b4000608040250359588246140a840104cc1b7400885b3a1c01ec0299dc00020a57780006dde09c002e08125db0002408042080015d195b04805a08059f5001f688026080017565b004800a,
  0xc5ef88001208000b3080010715c23d0040090f79f000024800608000950c3438806601a2a4006015ea0c000e465fb001c008000c5080013d01e69103ec0800641015d58837008016d3057168813208000e501656c800209c17000241d2138002e08045530009cc801208004c100ff48803e0800aab3a57fc803cd2884c0012099eb000580800175028c808032080038bb4e09c80460808447003cf0800804eb8000f46722880008a330b80004080015b014e808012080012508001390eeefd001e08000590800107388021002a2319fc004406d61c00122c8c60005a0801e170018c4810e080001127f29084080807b5f0020c08102528f64031e021100005408021c700a4c8802a03aec4002808014592b914c803c02eb0c00300806377000cb4803e081061f0001a0803c0bae0800400822e19000f18805408005292fb8c0801e080018d9ebadc804216b000004824c930003c023c580018,
  0x803bb70030cc800e080b8bd0039988034551a90006808262c90000808040080de770051008054317a7800f0080351d0011b881b808009c70a634880600c6dd8005e7b7b3c01340800071459bec83d827306400a851bd04000a0800ed5001110802a082fbc00bc3ccde4001c0974dc006c080c3ad000264802a08111170036608012080079f3b9cac805c0636dc00181778440006081345d0002f880160c3c84003833ac5400223271680024c2e0e0001e07f194000c08012cd197bd48032080062f0090888018a94e7800281bc8880194bef54000400b7cc006cebdd5ec0094487e24014a0567d8000c2d8d30000607524c001e080008b080015b06c8b9002c33aa3000780802e3300284080125286d4001604e63000327069dc005478269c000c080119b06250c805a0800185076d188048,
  0x800f4f43c20c80740aa6a4006608008e90028e8801008f396d000018804a33e1dc00160800e270026b8801e083b8450001bc8024080c07f00666c801218e5800098080294700efb08022080047f0b865c8008080391d009a7c807601c6b0000e080b3e3000f7c8040afbf6c0048080078b37779c803c08017630035ac80021486b8001c08015f72708d08126080017f15fd2c805a21843002360800841003cdc8192b21620024c845b4803660d80a4005242d3c8001a080064103268c807881ce7400540837945000194802e1d82f0005a080422302e26c803208009250d8e3880101dff28000e8e819c001e08008cb2297e08004081410d003618802408027b300a530804808006490069008026080316700584c800aa7b9e00032080a5dd00127c80043c35c4001a0800e09001600801008064ab017a6080600807a6901a220801e0275c40062902120005e080137b0059948048,
  0x8002a1074e80804a07ffc4006c08070270111ac80040801a89012fe4801427f79402946442fc040c413cdc006202f0e00022080194500f1ec80d4102f44001208001a5041e30806c080024106c098801605d024007408a0b4700005c805e039c4800420802615004944805c0812d61000104803c0863c3d00008c8030080011b08003e500f7c5001608005c93cd188800c03b850002408005d500e928802a082f8c004e0a1a48007407ca30001808000f108001df055881008208030010041048158263b5400e20801ab9000c78802a0c563401801bf44400ea097ce001bc06fd68026a6239dc0002199390004e12c154000a08003ad143160804a08008c304444c8090021bfc000c0804e170009c480120473f0000a080122b0054e48056081780d000770805a08095cf004bbc802208053ef013b4880666e46b4004a080c293000628834209f8b4004c,
  0x802077000b3480960260a00038080028145367080ae08175e100195480fa27b76000d88edeb0006206f92c00040493ec000814eed4003601fcd80090034a1801740804261013ba08048080c4610080508058044ca000f22f839c00c4080015b02dedc803605206800f0202908006e2ec10c006008010790028348144335d7c013e080970f002f0880580801d71100de880240b7e700030080146b04f1d0802a0800c075b80548036080229d0ba390805608005cf37a0fc81ae08000612ece78839e08059b1006b6c8018a485f4001c096bdc004808003c7a2906c802c026224002829030400381ebb3c0060080061128913c80fa0a8d6800c00801b4100b2f880260803e650003ac8018082a0e3000dc480222cb0f8005a073524002a5cfee0011c18e7e80010080004f04c8d88032075a9400180b40f4009a,
  0x89495100008c80ee080002b10732880560813139000b6c804e0800aed15320080d20800a3d09854c80e418b5b4000402c0dc00066fe280001e01d13c026c080139d05998480ac08447010001bc823c27bfe401d4080079d5b2a3c80b20802a5f02f0d0803602741400560afd4800aed480f40004080d5970013d4800c080007f0800305020b5d003008016330a8b348084718dc400120b5e300018080094904044080244dbd88007e9b71ec00080800d010032a48132087cbbb0000b8807c0219f0001203edb4000c0802b310126e4808a080019101c5c08020080002f2ae000804229ab9c004808005930763cc803003835401dac7aed8012a08214510002948020081830b0004dc801208000971a4460803a4b273c000208000c508000e50133a900340e01c0003c0802821000af88060082c9090006d88048606fa800fc2e5480006c080092587fac8808c08005db08b9708202,
  0x1541ec01f01a889c00864d9eb8002e08001153bef74804803c294007a086bd130000f880060801e7106d924800644fea0001e081878d0000bc80784dea6c001c0af77c0012034968003e0809a8b00133c801c0547a4000e083010700005880040800443016d40801486cca8003c080e2d30004a0805e0816ceb0009b4802471628c001808077ad0001ec80240fcedc0048080759d0078b480d20800f4f115e9083fc08052190007f8800805a838001003aba800327c6a54003c08027c101a3d480f6080077930fe80803c515a6800343e36a0002a0801ea1007584800808027ef008d4c80120778a8017e08039950006e4823049f6e400b41177c4000c0802db5001f34801e08000830800137034401001208004931e86cc802e080074f002880800608021b30007d4806e47c218004208591c001802a574003a080dd69003810801a0d92dc000c,
  0x16970c003c0802f05002f44803c0804429000adc804e0ec8d0008808006cd15b100801e080229103a26c800608064db011aa880084bddf80006034a3c00060800581011d50801608043f90008c4808a08002ab045c908026080841300270480a05fddbc001a0c59f0002408161d7002198804608001a50b2d7c8002063cf8006acfc0b4001a08069df002d7080062843e4005e3abe5802425de4ec012008009ad009ed480de08095bd0001a8865408073c90002c08024c9dbb8003408083690101d0800808009a98d8900803c080078d1f0b6880040801bc501b180802635e1d4005808000710305f4801a92d5500010080076103a890801809ed0000120800977008cf4800206cfb8005e080038f19f05c80364ca730001a03e1dc004c0823f0900009c805008000e5b4e26c8076080064d076ba8807a56c924005803c17401b008357ef0003cc84dc03421c00cc,
  0x67644004a080628d000718802a08038410034e4805802fbbc003822b9a4002e080149f07c12880020a61a4006008008e100763c800608013ed0647488006080113907dbcc80489956cc01d2080b5ff0052c881a6080a45700024481f6335e2000b02ce1c00006080157d03397c80360a50f73000008804206febc003c0806ebd005284802e0813363000a50802004bdd0003a080020b092c3480140810c190000dc80840838f4007e78d31000049a4c580030080012508005ab01c909001453e580003a08009d90a03a480364cf3200056080121f00254c807008032b3051edc806c08d601900008481bc0801f1b0a54bc80300804bbb002094854602faa800080899c2b0000688370080147500148880140bbdc0009c037df800100801d5d00e9e88012342b1c0006080357b0075d8802c08023450008e0800c080243d029e28801c0248d0000e1c9114000c08377110002848060,
  0x83f0cd0004ec803e080015b919ee0802e080332f0081cc802c99712400f00d12fc005a080856d002128802a4a2d8c006a0ad7f000140803cbf006ab8810227316c000408009070025748548020f0c0210c90844001c08003d15ccd6c801806ba84001a076430003a080175d0014948138080156700297c802a96829800300804831016f0880140802ba3003c508046081c871001194801408061090015a4801608003e506a2f0815e08137d5003fdc806c08003f11b9c5c804808071ad00be24800a08013f301e558803275805c0070080006d0466bc805a080cc230040e080380801003005b90803a035dfc0006080010701f9b080d2080244d00507c80a4080d76b000aac806415366c0018107cac01980802527002d3c8318080130700c45c842089967c000ca6d664002c19a1dc00103647dc0086080187f0048108024dc34a80040119a78000e0804a2300032c8010,
  0x800989003994801e11a440004e081caff00045481241cdc3401340801c8d0083e48334080024b01b84c835634b6e000163ad5740036080009d0ac608802408540e5000180809c083f337000348807a8e31ec000a0800b6f00e64080240800f29022fc88038025808000a52d0940006085b703000078800e080387d00304c801205ebe8002447b660000a08167810005c4803e180290000c08003970c09f8802a0986bb100001c803638d6080016842b8c004e0800025aa2890800c136758006e0800a7f00206c80180fa21400460c6000013218441c00a408018df169424801801c34c072a03de300156080009708001a5017f4d00440808b07002354801e2589a0002a17abbc001008031670963fc800c0825895000084801e0826a010006a880087dd908001e1b3f6400460c33c000440800443004378801018e4d800180903480066,
  0x81fbd30010808044a0f1c8004208009ef01294c80dc03842401944e6fbc019808002dd0e2edc8016022bd8006608000df01b38480ce63ba50009608159c00dca1d09c01a4157aac004a22a3900268124bc000840a13e8003c09a2c0001a0800c5b00eb048006066880004001c500000208001190800137053f5d00220800851018af8801a1eaba4003a030b70006008035dd04d8b080120800c6d067fec81640804f3f00320c8024080273507ede48088080045dd86954806c1e761402280801a17003b4c804408172bb00100c801e24d16000d20800f5300deec80fa08004450a9698811008001fd0096c8801c08000ad0700508230acf4f000d26bc3d40024083472f00068c803a1f3590003e24c97c001c1f95e400c0131b5c000e02fa20002a08005fb00457480042ca714001a080010f08003d701ddd10046b421840104,
  0x80406d000bd080200803d91000950809c0352780004620a90001210e114000602412000960893c3100009c80187a99940062080040f003ac080a80801669102310816045993001c41dfbe8028631cbcc01f43d1474006097e944005e0938ae700001880240818199000210801e07dcc4006008031d508898c803202c0b0003c4433d80018080121f0033c8810008072f50004388104080015d01d1a08012080c9cb00032c80ac5f957400080801727002aa4804c0800dd500129c80300cc2c4001417d944008e080d591008208805aaeb844003808080ff00e9d4806408001d300ce04827e14e3f001f66711b4022e080232f047c2880ce080102502adf4803c0800257008594800a0800b15001740802408236a7000078800e080afa300072480301e082c00e808001c1020e14802664066000340800a1300b7a880140815ac3000130802208000f12308ec8006,
  0x80163d0f8fc4804a08069710006a080d0080080f02634080360818235001fd4800608000e908002b30a8a99002a08037ab008d3c804435e1fc002808006a1002a6c800c08017a5006564804208086a7001c80801e08815b700009c8032032a20000c083e1470001b8805aa7740c002a0802f51001e40808808028ed012150803e080215f00cd64817a080da7d002540836608009710bc794848c0bd11c002e0c51000006080009515bc1c80d80803a31005eec800c60729c002608052c3000320801c080010d04d6b880364efe7c00122cab28000e0800be1005224802e0809c010001e0800ca90b48002a09ca84b00000c801e01a448000ea2d3e4000c080279b003e6c80400c71ac001208010855981a08044a00bb8000c01dc80000a9b8d1c002a08012231584a880e4d942b0000823a14000540803ca7001588805e08005c9049cec8020026e1c003408063eb02523c80300866c4100021c80a2,
  0x5dc400040080004308001a304284100060867483000114800208005179dc97080182de080001ea63594002808017e1165d2c80441292a4000c5bde7c00100800053080009d05b5cd002a08027770b93a08006080c5410002c48042080186700327080a4080274d06f7d8802e93a35c078817ae1400a208f0080090606638001e0804f8500f1c480b4218174006a0865abb0000c0801863de3000060801d6319bd2c801809ed71700000c800208035510075d0802208a45c0026080021d26aa40807e081a2c10003a4801608099fb0009d8800e080031d04f00c80ba12eff800343000003a5cf20801e080289f08e7948012080762d0030c080305daaa0007e0802a2f0034a4800e03168800280afd28008492a450000c08034ff002bf8806c3b3580005c08008510221988016514bb4004e0802e03014d00845209e8c402980dead40020042ab400461ce9600036,
  0x80066500b94c801e08004eb0162a8802008010b1003098807c080006d04dd9080a829be6000480801ad505cd9081700800a5712ded080942577180066cb9c1c00bc080d6e1001f04801201eca00036080925700064c804c08005f320af9c8048d9df64031e0819d9b000390801a088a19d0000ac804e081440004e07491401182b401c02700802c4101ad8480622d10700006080703301265c803608011d1000d28800601f72c000408167cf0012b48006134fb80014094a503000010800603a56400060646180016a8279c002605780000dc66e6580048077f580002080c0310039dc80220800257030990807408266890000e880ea0fcfec00529ef9d0008a0805d95001cec801a080684b0003b885a4032e80025a08099d70011bc8004217c74004a09fec910000108016475be4001806d7dc0006080001708000952acd0900143972e00030,
  0x8008410fc624803e080011b3698e0800402b008004e51171c001e080049d42e1c080320808e6300040481ce080464304604081c869dcf0007c08381770000488006098ea4001e183f3005d207664c003008007eb002464800a08003590e8ed8800e92bbdc00760802e79073b90800e086e84f0000748012082d2a70000d0801c937e4800325c68f40018080641500648480040800d3d18a29c801803840c002a2e5468005a254f4c003009b00400de02d6a800bc0807ead0015b08198080158f028b40819220686c000c081ab330001ac80780800e3b506abc84fe080224b0035788016080275500615c8006083d6000300800ac15b1a008024d2e058001224a17c0056080eab90008c8804208da6c002208014210b2ce0804276629c00c6080bb9700a890800c02a8880018824958002a0813b29001a048032890e90001602e1dc0060,
  0x8078850103b880220800b1b44919c803e0806aa3000758803c0599200030197d40002808018770ac290809608005ab99e664805008085d300022480040294cc002403108c001404bd1c002a08044a1000cf8834008001cf00d5a8805619aa44008e01f5900020080085300745080ac0802507004d2880b0080bc3b000b6880349f3270002608095e30002e4801208044590190c08028080de3b0008d080ba08011c30014f4807e855480004815e0d000c008044fb00093082d0080044f0c1a10801421a058003c0838cc30000b080240df408001e05d14c00460ad8e00080d6cba0004c0800e21147e288036080022dbf20ec8014085b8eb0000348054080183b02d7848294086950300011c81b0080e86900010c801292dc20009c08191dd0003f88066d5c51400161249b000c6080031300e5ec800201ac60004c21ca380038021038003c5983600022,
  0x804963007238800a1c5da4001807167c00240804717000d5c80201fe48400063c725000700800dab09baf0800c0b5f38007808d00af0000188062080045501b2ec80cca139b40348080259d0ca1ec834e081244b000fa081f6080046303212480322a55f0005208007c901c6bc801e080006b080010f0264910044024c68003c08001670eb430802a0803e330023cc800435a09c004826280c00302fe8b4003e080ac1b000208802a184664002e0800a6f00d9388006080059901a6dc800608008591a0220801e080004f0800095d5b2a5002a0800b470370b0803c08073f3000468806e08006bb54ab4c80b40801997000b448070031674003645b08803cc1250700008080047f0200e0801008001d300d7408050080052f02542080540335480004081398700015080f83fa700002203392401d00ac7fc00b80805a0d00bebc809e0800eef001f90807008002ab07ad30804e080028102d564800e,
  0x80003d08003cb0eac610054080c9bf00328880f00800a3100811880aa080102500b12c80100a3abe100000c8126081e9bb000c48826c080051702e30080cc0806ceb0042c88016082a9010000cc800e08001cf0cc32080069d8b6c001e01c978006c08005cf0f700080e808e6971000030843e3fe97c0018080006d0b318480120800c2f00a9e0800c08023bf00547880080804339014338801c0fe1000002056d5c000602ac50000c021ae8000a0800c8342ae3c80020801e25001dc08006080474b001c648024081230d001b04806c080dd570003c4808808525c50002048024080089b0019ec8042080de9d000168804a080db1d002894805408103a300311c800c23f8fc00f008009d9345c74809a07ee70004408832ff00008880d00a615800bc080a39f000350807208024af03031c8622080051109a788803003de78003c0838c7b0004b0800c14257800500800edb014d688012080986f00a384802287e0d0002601ca24004e,
  0x8041bd00166080100800dc902f1c0800208736d90001ac8046080c95f000510804e080240b053c648002080405d0004f0808807ce00005a08067ab01434c80de08277690000f0814c08023f9006598801c08000476c0840805c0571b8001c080da710002d08014258fc8004691f4c4004a0254d8000a080137b002b8c819a14224000e40801dd7001168804c08003e50089a081886dfab00012080673f00963480160803029084a80807208f61c001408064c10003f480300802717020444809608ed9800588dc6d8004a08002f50050d480286816e40078084389d000174822a0808551000850800608002ef4eb264801802ab2c000408239590001ec807808043b5002a5480420825619000d08824e08001338fa54480ca08008db010ab8824608240730009b480445acc4c013e036a48005e23658c00020800ce501449880400804e79022518801a080279d069be4802e2235a8000e081f7870001348046,
  0xc507a000d0272640001a6ecb4c0060080038f0062ec80728dcd78011e080025908002e70176f501340800683866764800601adb8000601bd1c00546bebd40028681804001a029f800030089a535000020804c0800a1301465880020800251a3ce4c80040800a67065a24800e0751a000109b90400008056ad0000c0b5058009c21d72001721f7f340026080022d286610802e1598c40120020d0c028a080115f4bca00807608006fb163bcc817a4a18a0008608016eb03db04800c0824b6b00013c80400800a6100702c800610000599cb610800e0800551c4558480100618fc006055cb840012080061fa62f9080900bbfb0026008049450028f080780800337005c8081360597cc000808f33e300004480240264d4001808170e70005bc806a0a7a78005408053f5018a508042080224f068d0c830210f828027c08006b9b8f7908018,
  0x110ac00002a9aec40036080f1b70005b0800c080081500f898807c0800841056940808608004e12f05fc819e081ffcf0016488010d69de800140818f0000402bde8007e080039715951c8006080741500b8e0802c6cf1e8006a080008908000e5044875003208004a30423d08094100001db45d18800247f24c0010081cce7001b6c80ae0270780026084d12b000044801c02d8ac037a2ada5002a008008692200f08192080b82700752c800a081cce50000d88018103248001e0801997016704803608000a302a660800c28a778008a091d9400aa837fe0012ab65fbc004402f024000408040eb002dcc8038080cc410003748022083d6e7000198803c088768300003080480838800072080078d1e8a9c803608115ff0001b0800204a1d40012080a469001fe8803010004eb00c968800c08001d302767080e24451f400a208024af02b27881fe0f8cdc031e08f7ca90000308038,
  0x9970a8000608005ad0413bc802802f304008c1ee73400d208004090095308030022c700028080454904938080a208b49400060816f0005a08000c508001a302475d005a080a1fb0002588066080060703dd3480a20800511007188819a080d73f00140c85b208005810030a080ba0fe0a4000a090b60100004880200800265006ba8803c022ba0001e08005d508006470029cd000c09c2b8900001c801c080000d133ecc8026051998009a0802abb05ca3c8050050ca4005813284c002a0895d130000308078acfec0007a8168b40028083d00f000144809c0800b29001f2c80660802d1f001f08802466e2b0001e0801cc90302c480560801549075ae8803a3c5a9c002601e0280004080d459000300800e0a79bc0010162d2c000608004e19dc038801236a08c002a080004908004690a71c10096084a79700021c8384032d84039608035a100a7a0802c080074b006868800c0800f0d0112908058,
  0x800be929790480ba09ad1800dc080247d04ac1080360800115cefa9c80f0080065b0083c48002c49b40002a088d13900007c80520800f47045d68802619c84c001c080049d01cc14801208016f9007560808c30b548001608130690003fc801eb0d7e000140803ea10060b8802a080079f176e6c801608084cd000b8880081f51280006d9acd400160800095a133d0805c1c7ea800100803c3504c84880749a463000280778e0006c1ec25800201d1ab800e244918400bc0f26240070080e36300012c8008080028d264e14807e04bf2001a87d2b9002c008004b1841f9080124a284c00943cd194000c0cd08c007808005c9015144803e081251d003bc0818c021e48020aa9ba3c00400800c610011f4801e0800119039f4880420a6eb4004a100024103e3c080460834f0900039c804208007c90260708030081219f004890807a63eb9c008a,
  0x582b400620b5fd0001e1dce6c005a103e80000a080e2f30010bc804a0800fef000f988010986fb80146080043f2aa394809a0bac780002486a0c0022170970007208007b51bdca4800603c240003c08001cd01f008804a08004eb07ae3480160804b650093a88044081064300010081907f30e0007a07330c000c1bad6c004252ed70008208017090019ec80fc170a0c053c080fbf30018ec812c031b140034082bb71000084800201b2a80088080017b015018802a08189a100081c80061ec7f80036080074f001fd4800c08022f705583c8054080097705a774800e103360000c0aba7290000088012080025f0157c4804208007db00f1a0802e0c78fc007e080002f08000710599e9004804930800320c5264002408e57ff00003480c00801bef002a1c80d608008ef0034e083f208005a7005f74804c0245040282023ca00062080006d0627648030,
  0x805e2d00030c8176082c53100062080300695c003c63f736c00460defd8000608001cf012834801e0801e170070e080682de17000b4080055708e618800a0a77cc000cadcb2c004eb83ce0005001a74000180816ef5000d308148080024b0b8b00804801a2500050383e100048098740005e080244d001014803e04049800160801f910012b4807e08114dd0017a080de0236f40468080004f080017b0cdbe500981fc304001612da580006241cd4006808693cb0000348012080005902a968800a7534ec002a080269b0023d080080800b1500208080489da8d00006080119b0127f48022080095f035b20800208005d58ba8dc80880800a9705a65480200fdeec004e08003d1046af080a840e92004b4085fc4d0000a8800602064c000e082ecbd0001f080307189f000840d51180028055098006c080010700f3c08032080008b0cca9c8154,
  0x80c707000558800c081f3bb000210801e08001cd01074c80ae0812cf100067880500804577001808802e148cec00421b73f8001808022b700bd4880380803a6d03d65880540801039006a3080100806fe30177f080440ed8f800340807a9b0001e0805ab45e740036080f0e90006008170080160f003da080c023632001ea0800e3b005db4808a073368001244b68c00a80801db701ee1c803e0800c2508ebe88076afb294001a1e2e78038e9badbc01ee0800af3238310800c97218800340800b23672150800818056000300808d85011ec0802a0a1c87b00001480640800355009204804808008ef00561c8098082cd9b0004b4801242674000be08005d50dba2c802005d76c00881a7f0c005c020fcc025614799000180889a6d000060802c1f9bc8000c0af190003a0f0bdc00480d749c002a0817513000198807a0324dc0024113e9c0028,
  0x7e1e000c0080a423000720846e0801885000cb4851008000a308000e301f8550080d95284001c1a1b34002008113510043dc80460fa260005a08001a3051a5c801a0801c190055588034080072774dc90801208003591c566c802008087f7004c048034cbb3740020082be190000c4803c0808ce9001654801c4d058c0002dba630001c085bab90000d8801408f9d1b00001080120800c310028b4800c3781e400841ef0ac0060080010d93c22c8040024a44005a080149f080b98810408068ed015730800610430c004608f0e8006e08006ad00fb2c80a2084def700029883a208132af00367c81320809589005470820a0808d3700625c80de8bdc00001008011812b8660804204055400120800709497328806c2de2e0003e057c64002e339888007a13282400a0080202d00783c800830043c0046241458003c34bb40002008000a707ee00803c08066290089a88070,
  0x41ce3c00400803f8b000624801a0472d8001e0800f6b0037fc802a09afd8002a1faf0c0078022dd40034ab906c000808002dd00a24c801c080feb3001e3c803cb6763c004408b27400a6080477d003ee88018c217c801b00840b11000078800e5cf0fc000a080007f099708800e02c824003c053204002a08013871173d08148080035f0d47008320b0a34000a2080b939003f3482984c9194000808006175f8a6c80304e279400820829ad7000078802008278b9000e78802a29ad6400d6347118002c08a69df000040800c4ee5b800040804d8300222080ba08031c701581c800e08006f112c670807008007f70eb5f0808002fd100046295674002a08001bb8b1550800e08a77bb00005c8022816090001e26ea3400142a6b440016080279b04c4a0802a0808023002ba480300801f9901ded48044179fd4001640ef48000c,
  0x8002390415c8800e48d4540012080790100eb18800c403ac0008a080824f00037c8016080009505f400801208000a3080029501f0750026080d943000370800a08008db00e22c80328e1f98005206846c001a027a4003f61f819c02940b2cf40198080010101e10480289c4884001e01ea50005008040a903be708058080189b005220801a028394007e1e77b0003a04ded4000c08005cf00b0f48044144adc000a55e918001e0804a5d000594802a826ab8003c201fc0003235b6dc00a001e56400180800313069054800601f0e0000e0801d7104825c807e08001fd007a088004080017b08002590168c100543f6f18002408001e743269080aa725924005e069840012608005770130bc817a080008908003730afc81004808000714dacf085787fae00000c08003fd1665c8808801c63800982aced80006080033b00a31c80880272dc0068,
  0x8001cf75e33480d8080385f076d4c83d804fe9c047402b974002a855cf00084080158303bb388096080006b4a598c803e080425b0023c0800608015cd006a54800c0803299094664802a080050b06816880040807a0f0078c0802c33f3f8000c080438d00a250800a081759100009c804a0800239012f6880180817c650001d88016114f8400680800af1003cd4802a0220d800040805b25004c208128028cd0012408004fd004cc8802a08006c509585c810a0805713001ea0800a0800fb506cd2c8020651de4002e316fb0004808018130bb620809808082c70003d08048874fa0002e0804e050003848062356f800658080068509cc9080aa080076d1f4a74802ab5a48800400815c19000ee880ec31837000a0080083f737130800e2050ac00540800bf502e4a4802a22cb38004c08051170032a0800c092f58003e08012c10b470c80220800089033a08801e39089400d208a11010000a88048,
  0xd023c00080706b4002a08091f300cdf0801608001ebac476c8056680cf80018055cb8001c0800059866cd0800808006830061c0801008006550df560803c080276b001f388008080026509b678802a2df10c0030080754d001d54804e085b4e30000288018100004705e05880600800e7112db5880280801d71002d788018284d18001a08009a91dad1c8070143b2c004808013ff0018b4804a0ec7a0012c085fa8900008881da02781403fc08070a50002b4824091520c01560803623006d10801c0805273004188802408003770279f0801e02e32c0012090817b00003080260801af30059ec802a141e3000100800f070fab3080060807243000684803820821c002201ffb000420554c40062080180700a108803c235bd0002e08069170173dc80064a2d88001e0387fc002a0801b4f0161b8808a080e969003714802c1bf28c00b206f5e8002612b9d40058,
  0x8028c100dc8c803c081ec3b000d5c80083a07e40034081580f0001a480180802e0701131c809208005e7175bb0801c0800a6101ca88808c54ec2000361c7a2c006c08028db01075c83040935dc000c0801d95002acc801e08047b1001980802c080187d0b5e08800c08007eb4075908090678850006a08001151f5c84801e3add60002c5678d800288bcfc8001a0801a8900876484386ac4bc016c166adc002c08023b10da27c800c86f52400540806f4d00db8c802208001df0176a0804208001a302856c801208007370099a8803e080060d1351ac80b8763fbc000c082492b001194802c0802e57001d5c802417884c003408003f102981480320e2988001664ca64000608015650c0990801e08064030133bc80020802b4b053270803c0801327001d4880c4080023b04c29080b0080cee700727080547ae34800460801feb0418ec80380801a0513370c80d608097d9000ea085f408a72bb0000a882e2,
  0xc0870003c080963b00c5e8801e24c8c4001a0277d800220800397056e2c801e08167630016988020080aa39000bc8804e15f85400160800955004080806c080015b16a0b880c0a5853800c8bb0ec800c60cfd9c018608007e1006200801c08054c5002418802c0800305070e10800408048f700961881a0570688006a024d7400aa1108000016a7310c001a0be760009a08006f704d5a4821e08759a1000070805408010af044978813206d97c009c0803c5b009cf48102096538005a02dc64000c080e1bb003304802217a7f800180829773000a08803c0f405000720a1584b00000c80060806139020dc0802a080002f12b7cc800e08033fd0008f08094062d78017408002a103ec4081622b2dbc005cc19684011a0827ac30000d080e20e652c02721961d80030059228000a01a034002a0801d99057660808a21fdec006c,
  0xc037c0022080061f1fe04880240efaf0002c081027900099880060886873000034806413e234007e0801c810009d8803c020c1000fe084325300010c81bc7fbd6400a622b45000ae08008bf002b74810e0800e1d00cb58801e5e9374002c05bc94009c8e949c012408035510004ec81f408212b3000f1480820800ab50344b881342c5610000a2e26b400c02bb81c006e0420e000a001a2200020080cd63003e20800c0804e350005a8829e6399b4002c02be7c00243463c4007608027a701488080440800623551ba88058c52e18006e60ac3c0036080044f08bc0080100801c990076e0801a0800c5b00d90c8042097b49500002880dc01ca70008a08016250023c4801e080204d08ffa080600800fe928cce08090080b11d000e4080c008006fd43c7408050080040701cca08228080090702a190822202aa4c006430450c00c0142134002a,
  0x86783700013083d27c7f6c016e0983b000102574f000060802b9704149c802a023a9000620909ac003c0ff17c003608003a917d0c8802e080040700dc14801e0801d690627f0803c0800c77003f48802a0801b410038dc803c082f47100005480067e936000360800905475ac4802467d82c0024080170905a2f4805a0800e270792f0809c227748002a080006d1015a480120800b3f0173408018131bb000e008002cf39bdd0802e080e177006f0c800608000433b0268803c12d770008408046090004f88014c0a7c0008e612d740014081a8d90000ac802405440c002826febc03420800095044d6081940d5ab8022008032c901990882547cd8d0006408209a70002e8801e08219fb0000fc80540800c9513e0e4803e080098503ff08803c119a1000b80803e23002340800608676a30001d4801a08017d5128900801635cf940020091477900001c80060bbaa80036,
  0x7997cc00ca08024df001ad0802408031030037c880300408d8002467e72000260801d2300a33c80ac91e23400541de6d4000c084cc1f00003c803e5c4c40003008015f70597e08166c4b23400060819d590005b880387173e8003c08012410015e080520841d7300051c801208000d308001991361b900980c6d48006008000c5080017b030f6900160800a75cb802c81b20804e05003398809a08002dd01161c80860800409038ea8807008064c7017bf88018080175d001398802427cb40001e4b9c0c0356307fd8002e08002a13de84c807808030550019a480564fc5e0000a08087170079a4800877c0b4000608002dd147890801e03e924004608010b1015a988006ae342c00027434f8003c0825285000160803a08003cb6908ac80021701b8034e10af0c00040800bfb5591c480124270200096080092b00459c802013f6f40016aeac380144080cf65006c008128,
  0x837d0b0002a8812608004b137eba4806a0800281005a78807a0801475009904826808001a306e454801e035d7801a40801163041c1080f008007eb00729080069e9bec002c1f7e7c0006021d000030080016126486081181ef3f0005004a5f0001c084fdd7000168806e08002ab01c7b481ce0800b990058a0806c080170900e49880842656c0006a9a289400361bb40000121375a4000c2493b400aa01f210008a08002bd05245480d20802b99002cd881bc0800a81029b4080061eb504005206a8f0008cd67ae8007605490c0012080e98f00046880420a30bc00124d3ac0000201ebb4009c067534000c2b593400100681e4002a0805dc7001068803082897800240801c4b001e30803608004b100f0fc80cc0816e40084028d7c00bc0d2fc40318063e2c025c08017e900b22c807408011812ffad4806c,
  0x1b91c007201aa88003c0801a890b79b0804208329570003f480040b5e9c002a080cf5f000cf080da0807dd50016dc809cc0455c01a80800aa901dd84802412012c00020806421001dd88058080095f00d5d8821e08005fb112ccc809408012710b72ac80b0024bcc003608002a165b5c88010033d08009c8deeb0000c08001df01747880300800f2921ef58804a9457c4013027f2c4005a08cc9cd0000308048387a20002c0800d850217e880120840cb70000ac806428e654025a0db238002228d88c01ce6940380008a923b8002e0800959c919bc8038050e4c001805e65400600800607007ef480cc1f34ec02560a276801b604b1a4003e0800737081e30800a05550c00140801d6900095c80160800a63d7c7a880120802aeb00cb64806c5c0454004a080732b018848801280fb1c00c604da08005e0802597000e64801a,
  0x207b000b82af60000320818b9f00011c806a0804339002aa8803e597ebc002418fc5c00101b2424000ebd2b48007208000fb00ee4c8010082069b00018c801a08004271908d0802208005c9d62ec4807e43fb90013e92f19c02e2da65b000200802d4d08aa10807001f530005a0d23e4001a08047ed0006688004080f2ff001500800e0801f7b1000dc800c080013701750c801e8530900288033c80015a02cba4024208390bf00035880060804e17000fac801e188600002208136c90016148062339cf800286ba19800e408111970040e080205141e0001e08056b10066bc802207a5e00158b8699000ac7565e8002617d72400360802b970022a080464bfbdc001208023c5002df080260800ed1368d0481060fbfb8000c080560b002c4080560802f7d00100c813c08000c51b09248162080141b000be8812206b4dc01a4,
  0x805e2d0009bc800a17e32000da3157b4027c16ac5c00ac0800c61006dec802c0b92b40028080041b018cb480560678b800160e82e400663997500356089ad2d00001c801e080021d00b9f8801602cf4c000e78eda00004083311b0001f8801e01fbfc0042043db8010208002b3014cc4801408008710893fc81f2103678000c703b50001635ebcc001808003a100597c80143fe05c0016452040005a0800209080068300b34d004ebc1030000c313c38007217c28c008c080152b002a7c8004c7ca1c002a08006d313d580807236eea40086781eb0002e02b5b4001208000b515d350803c0648d8000811b228002201e09c006008029ab0026ac810e08012c109c2e882a8080010108001510318f900820354e40264c49434016a08160a90021f88006080077300579480340804b85006fe480f203062000d8,
  0x959a800a8046898015408088850001e082464cb00c001e4a28480062080267b0155a4803408024b5000b4c8014085efa3000034800608005ab004e088042095fe400120a4a7000060800d85061c04802ec6cfa800d8080006b3ab678804a87f4940024078cbc0018662bac000401e24c0002bd11e000ac0800251080025900cd9900f803ffe8037008009c704945880140801273001270800c363bd80082069f24006208039410007d0808e07c29c000cc338c4001e85fec00104d358f8009008091d9006098805e080022d04db448014080163d001024801c033f54007a179b78003c08017230c353082ce0800e570016bc803208018d91c41708034080008903c0188002080409100181c805406d5440016080279d07143080180397e000140325b8004008746800cc100001fa5ac20800208011e700100c803a080a29b001b48807a,
  0x21ef0009c32d2a8003c08005090e0e408052d2f99c008643105000040800e170029e8818c1242f000b4081dcab0000d8805073428800ea310684010e080154901d378816c18ae600020080166f0969a0804c08cd53d000078804a08001d302f87c815008033f100aa14803c8224cc0028080010fa16cc4804a20369800420800e3b002ecc824c0436cc002e1422c00038089715f000050804615bbd400301952dc00320806c5b000400812408068c50008e8807203a9d4006c080e0450009b480201331a4002e236220002a080118d0064a4800208019810066e8805808024d7082ff880120ebd3400182266ec006e080017b31cd68800a080013d00f41484980808f4500119480500922d1f000014801c0800239025cd4806e08020a105d5f080f00800d3f59f1d0806a08019a904425c804404762c008e0803a5b009f78800e080001d0800161132ae500100838a190003e48062,
  0x8001070634a08018080136d0265d0801c08ba88001212551400143654140018027d3c00ba080004f08000c5375e79016c080070904503081a602fb6c012c0d54cc000a0227e8002c0815647000220803c0ae285f000008800413f860003015c48000a8080e1ad0003908230080b885006cd0804808005570382c0804008049450216c080e00800be100d000803c4e40b8007c08009ef01f410800208128e100097c808a08001f36e3ee8802e080bdef00618c80020801d410cf418807828000055c92b8816c080043f3f2610806c1b7248030808bd0e900009880e808016d3068f8880320804a23000d8480286b2efc009808004c70beb7480a001bc54018632497801340800ab5066800800c0804cf3000908806a1ac67c00c80808f4b0001dc80fa0c7b9000020867f400180811a1d000ed4802e080000b080010d21390100a8080483100db30800201bd64005e0802be7003bd080320805077021004804e,
  0x890314000a0800eb101a400804a0800d3d012e3c800a3b25a8005646a974000a8e735800de0800283082a34831801d69400bc07a65404cc08025f900d494805c080c457000754808e07534800d208000c508000e3012f9d002603c518003c0801e1310be6080240f5f980004080ba0700015080020c4834f00000480240a086930000148018677cfc000a207480001a08d20fd00008c80220800e57001c688012080774b01812c803c080010f080020b00f5c5003814542c00820a3698000e3a43e400a20818a910007488178081e9d70000788054064b0000d8080051b02a03080440805dad000268802a02371c0004081716100009c823a0801a930040f882d0080375d000558824c4935c0001a081e38f00019c807206bc78004e04a45c0028083fb9500021c804407186c00189473ec0024685694001e0e4680002403962800766921b40056,
  0x21f3c0024080fae7000384802a08009fd10a988807a0800eb71b12f48046114a9800240800cb3001ef080780804cf1004740806c080018d080025100f769030e0815b890012d4827401fa1c01c403442c0082080296900403880c008000651b4b1880060808a35000d4480061275c0000e080e25b0003dc80220802629000ba080264136740012080151100c2f08016b47e54001e0800e9b05728880aa09a4fc00180817dfd0001b48012097fc3900002080480800dfd006b908030066430007608024df03438c80c00804eb300258c846228df40005045e62000181d61b000040ffb88001e0803ee70005c481520270880232082882b00014480b608006df02c9388072092a64000c0818ebd00062c80b408003a103235c8034080240501856480c0afc3bc001a03e198002808085a3000258802008163f90023f8804c0813adb002190801405bc88001808002a50da1b8800a08002a100e37c8008,
  0x25b38018c0801e4d0037d0816004c1d00068c83ba0000a08022390109d4803c040e6c000e0a572800160be794001e041550003e08235130008ec801686f11801d409438003020410e4001083c43c0014080173305509c802a0803481026de0800a0803a15038004807a0827857000158805a0800709006584804201e220002e0800d8d5bd60480140b4a34004001e8dc001e080003b7d8320805a08b08c002c0a0fac003a08001df0aabe0804806f390000808009355fdac0802a07d5e4004808141b9000de4802808006c5041e5c83d8039d44026c1ed01c01120a0f2000500911c8f00004080a002388000b620d4dc00ba081b91900082080220804eb5020a54805a5c2728000e07c97c001e0a27ec100001080340807f790066a8801e206cdc00080786ec008208008a5009f18802c0d2f400016,
  0x805d3d0073d48012067098008c0cb3e00076080311900204c80e62d29f8006a0802f7509b5bc801e08001330396d880723c31140014080a1c5005f5c8042291e480004020400001a18c5bc002808001a3754ca48024ae8814002008003f102e99c80660800029089b188046043fec002408013370014dc8180091ddc01c208008276a1010801a0806d5d00170c80c60800fef05521080e8080003d080014b384b41017c08020b100075880cc0803fd3000790803c08010690414f8809c8fed000048054ad0003a2d8304005c08000a38512b480480b432c0028080b0cf00207c8018080a42100987c8054085f4c700014480bc08024430033a4807201cc30013c63b89800da0806c6500aae480a0080023902d7a4800693919800140814afb0010d082ca111f2c00a208eddf9000028801808015f7021748801008004250800955004309008a0800d3d024a5c803c08041e70009cc809608046d500a9508194,
  0x21adb8014007041801f825b48800100243d8000c027db00032776b9c003a7496b8001805cb68001a08009ef1b95cc80220800335080044500489100bc0800097048c588544080013715ab3080200928795000010804e029414001c535e3c00d402588c00040807039000f9c80122d9b88002008079d5001228801c0860481000150807e080074f093054805608000df02d238801203e084015c24971c01c6080003d083d0080120802683002514802613b0500016222ef4004208001b108002f90310e1000608083e70046bc804a66754000341ff15800960802b2700558c800e08213010002b08078080023b0219e080820800ac144222480c828b76400880a599c0098080586d00118480c408076df002fac8048080006110b51c800e1e6448000608d53bb000014802a553a6800fc803140012a6885240320568f6c01601b94ec00a8,
  0x878e6b0000308048100005904ea20800e039254003a28455000088d3b00008e08000b302d45c800c5493fc00260800b3f15db80804c0801da50a0a58804808011ab0074b8801e03242400320faac8001e080236b006284801e0808e1f0006408022a4901c007e369c0000020831edf000224802e080df99000ba08002083a5770000dc805e0802f1103942080180805723002910803e08006a100472c8016080122b020d48804e04ad6c01560339c00078083256f0005d08114080bd190011b8814408000fb0bbf2080080808c17000730809667f82c00d0080592100c3cc81a408001f70251c482de08022030029c0801c08608800bc457670002e0800d3f00ecac800e3a19d800420800469006f94803c01e13c00060808735000410805809642000480808621002fd0802ad044e400a8080039702385c8032081fa470000c8802206161400606237fc0008a1ecfc008e,
  0x8002872e3e6080060803b2d001eb480081c7e6c000c01e334001802d65c009a052f98000c080002fd50ed0808608006d9019144807e080007104edb88022080033b0234fc806008008db00d9bc84b0080370700666c83d84dc5d4001e0800b8d002b3880080801237002cf8800608154b50004fc802a08001a500b60880123e761c0016133878000808019ab0038d8800c01f450005805f3400020080029525d500805408007db8e9448804c0806c910003c0800e632c2c000408011c300923480180813dbf000144801a33b1b8000c0803f4104a560801e0bf93c005a0800f471dc9f0808408993800300313a8000c0232f0001c081c3cf00043880720800281044d0c80360800e3b3b89f8809c073110002608020110216bc81d408001df080025f011b8500cc3672dc051c0803581084fd48084023c3c018a080010d00d5f0800c70d89800a21a525400380800d4f002084800a,
  0x804d6500090c8062146a10004cd69038002a08005f3002a6c801850286c007408003df0d59bc808408536c007808002f9044ec4806a08008c338f6a08024036738001208072b3001e54802008060d90034ac800a86c2e000120802fe703d7dc8012082386d00007880180d6c080042080026b00c7748048083abf700027c8026021b38002808014d503cbb8803e08004cf059aa4809408eddbd00003c80680805957003fbc80300baafc068421712c003c718b940058080048102190c80385c408c002e0817b91000d98802a12126c005008085870010fc8078080008b05a72480340802d9d018c6c8074081001b00132480040800bc308db7c801843d7540006080022d00d0508042080195100c15c801202f568005c08002657ecc50803608034d30032fc80223b50200018b87bb000062826cc000c07353c003008018b300138c807a0479c8014e083fe9f0001ec801e,
  0x8015670dacd4802e080071f0038e8803808025ab0076b8804208009ad91a80c802808e3a7700003c805435d51c009c08271090003fc8068080089b00ab4c86dc080673f0012fc801e0800043080004fbf58610032082e60f000064803c0801c4501589c802a031f300016d0ebf400780800fd100431480688678b400f008012af007b9480d873678c00240800a8b002a44801608000710800191275ac1000c0841fe3000318800e08030670309d480be7319d0002a08000830b18dc800c082cccf000aec8024c0eea4000c598bfc001208000adae7320800208f6ec0004080d0a30009cc801a08764e10000a0807808006a32413f08078610a8000521b2244011641113002740800c91350a78805008337db00044885160c128c004e02cfe00010080024103ce40800e7a241400160800043080016f047fb90002862a8c002a8987e0009a0233c4002a0816699000d9880020802f050040fc8016080351d001a88805a,
  0x801fe70023f8817a5720cc00ba080ce7d001de0801601edd40036553fc80024080a5350007808030080062b236ee080360801d7b077b7480260803e41004588818007af1801c2c3764c003a168450002009c290500001080362c263c007c08021b302be9c806c1ee5ec00a890eae40036102e280014c2c29000120328ac001608000e91a64c080120809c49001a0480360841575000090801a04e2b40022089bc8000642381c001e08000ef080031d039031006208001f3055d6c81ae33477000a49c47c800166ae89400121bf4f8000809ddc8003002f1880052087532b00003c8048080c3010073ec800c083424022ec392a0019abc9204019c08003f1118b6c80c80800b93005bfc810007bda4011a0800035080042d0e52f1000808003cb09b96080120805ba3015e0c8006056870001808004a302d70080660c78440048,
  0x81b8d402ca036e5800080800f170035688006080244d008dec800c08030c70006a4806608000c701f828803c3545f00016080082900228c800e02fbd800100896cf5000018805033f6c800780801fff0aaf48809637633c00a697be40003608003a107e0248026346628030a08014330b35ec803c23913c002603cb30004c0800f4d00766880b44098f000141c5f58002408005ad028640801c027348002c08384a70003b080529d049400a4081212b003fdc80285d2dcc00500804f6d001f9c800c04a2f40022080022323a9a881020801d4b0649a4848008016af00cb1c801e4474f80008080ecc9000158804e1d51b400220807207000fd88014080de9d0012a08028080009d08001cf0b3e51000e08018f50ef3cc8052ad56b0002c2440e8005a0b4e5c00040803ab700a0bc800e1775e000580801d95047c70808408e1269000048817008061130071488180,
  0x4ab49800c602696c008e080026b008100805c20012800300746c8003a080028d1428b481767fd6f8003c1a507000b80801e6d00af20801a0800dff04fdcc80c40c82bc000c08152650000cc8024080096b02937c8042080001108003732b9201006c247518039608067df00201c82300803b89020b0c818a02d4f8003c08500bf000330801a0801aff00373c801e9750e000a2dac194001c0800a6108e74c801808044a101bcfc801a3244c0003008002ef02312080061134f400641d5b9c005a08e9bf700001880ae0bccf4000ea61060003a08466b100003c806e08013070104f0801657aa64002a082ccb1000090803c08003130f62288014080121f00f6d0800a01c4ac00621ec6c8043608002b30266c4806e08009492589b0800c08112610001e88028134a1801b81140e8013c0827059000180805c080d34b00075880160800223080037300cb9500123e5878001e,
  0xb1024001408014a1005c0c80063951e8001208012c10e60cc80460800511003528806e0816d390021ec8024080340f00376c820e08042610416b88536affcdc0064083eec300014480a44cca9c001804f3b40100080b27b000dbc80d437fd8400a0080090700344480203feec4002a033e600006149d94007801e514000ccf2c740010079e0c001863939c003008002a502c40c800c08002c500e9f4805001a21c00160b63e803aa081af8f00020c8034080164f00429c80140d328c00120802ccb00773080060820f930001ac805208000a701554080c60800b6f054dd4859c03701c0004bc232c001801f6a40050ac2d84001601a9e8005a0f9744004208076030021c0801e080004f1756ec803208020ab02bca0804e996e3c001821b2c400160810655001f08804e01fbb40002c3e8180024080007f038540800c,
  0x17c63c00220d92900038787c00004c059f880036513a4403bc8aa69c004ebcc5e8004c0800cfb002010815e080147500313480100800257029694804407769c000c08018fd03dd9c80640800c89009114800207f6b800300d0318006408003b9009060808410000610d0a28800808018d10acbe8801e5f1e3c004e0800b0310f25080180800c2f796ac08070069ae00006089d93900003c803c2c3cc400260801345155c9081961f9b8403060cd008041402b530001201e3fc001e08000710800185098671000808135a9002fc0802a08010f300ca1c803c08020ed0024a48030080417b00064480060fa1d8006a196b6c000c080715f006894804e0800053063d80800e080271700061c80720801c8b00b98080340800e21008b3880201e4fb80006178354001607bde0007a32f584006a0866821000048808408001910b7930803e01fdfc0034,
  0x801fd3014974806401dfc4002c0808c390089d48042165a300040080050b002cd0800e08b604004830dd9c002208000b5c97c2080a408008c300e428808e08003f10902f482a2156c2801140801e4900dcf08382056cdc00780f915c001408000e50379cc801e0817263001f88803408000d30800241148891002c08003cb01134880240841c6b000050806408001c9080033d00d45900360818d73000414805613bcd0004e02ea8400240808eeb000e8c802208009771a61a88060080eb6f001d58803203743c001001bfe40098080cb65000cec8052080006708002a50a5e7103f80845be90000a0800a0800c5f002c4c800c0800359009e64801a0807f6d003a40806a08170bd0001d4806208007556c918880602bbb9800e208008e90055748068080033701342c8082080098f0153f0838a0398c40018a8389400321bb648000c080485b0003708012086373300003480241063cc002201f32000203f17e00036,
  0x800aed1a35c480460800089023dc0800202c44c0016083c4370002108008029c80003c08107e7002a88803a08103a300056480a8080dda10004bc835c4d299400e208022db0011b880bc08043ed034130803c0801391027b98801608017270848c48078080064704c6d480b0091ed6b000014837c10000255c9cf4804408008050792ac803c080121f19cd3c801c08082b100759c804826aa5c000e495380008a0802c7705fc0c8094285fb40002860840007607317c0012080d4270014d08038080032b03284080220812fb3000804802024d114001c0ca5cc00c20801613000f808262084f74d0003cc81b80cbbfc500000480760804061003de080e00804b13000560803c069428009a08009ad06ceac801a080334700404083e20804789032bd480540807d090024848002979790002e05ae4c00500800b7b01070c800a08250090003c080120800b990071dc80140351a4001608005ad005208803c0800623002490806e,
  0x34afa8003006f2080096393994000609018850000208036080e525000e0c80480802ba30583548018080357d010e5c8010502e54005008000d3075454803c080014b00e68c801e082483b000280804e083157d0001348084034cc400f436c99c00120ecdf0002608100c10001cc80120802f810018a0803c0834fa90000e8808408000b5230960808a08001b734023480e80800e716fa284800e046ae0001e042e9c01080800d790a64cc80340800fad000ec480540800607002afc8018084e23500006c803e15f2480052080017f04e324810a080031d027fa0809c035428041a0c64aaf00000480b8c930e400720802d4300f1208038081357f000950827c0802abb001e88802e09aac4007202a168001e0805441027e64804e0800007ac5660802a080061f065b2c801208000e90800137014299000808964800280d108800120808a7900078c806008002d72e53e480360803001094d58805c0802cff014000805a,
  0x800cb5005314800408f1ef7000054800208015911aeb40801293638c000608009c70080f08028282840000e2c876c004c3f057c0036022f20010809e310010408034190242f884a408027d1065a408156080027700632c802a080066500e2c0802e15c87c00720807faf00138080a80824ab500081080a8080064900a32080620801c33000ddc809c214124006a08001bb00bc708108297f00001e2b2b3400060801a870022388026c57f94000608007f7001ee08012080b6e10018bc801e64e2000010189960007e59d69c00300ae384000c081f2fb00033c800608013690104a080020800e875832ec8048509e4c000a7b9618025202325c01920676b0066008006a318429080205d2ad000060800151019d84800c0a592c001e08005990042b0801c448c98000208002c50800779008975001004902c00060812e410023e8800608020b1003ad48032,
  0x8024d700c94c8004856b0c0006080010703d398803608003c700cffc80323d7f78004e400394002a08000e901a548802437d3c0005e8b1b440096102a08006e242d1402321ad9d8015c08000c702136080320800dab002e3480460803e6300bf70836e1a264c00120801dd7002cf08034080008b080020903ce8900e034e69800040837c070000c080d8290cd001040818ae10003c880180800119012478803407cbf00048085cc09000060800c5a9d38001208000c5080010f0ef245001a0800cb301c490802a080539f00161c8046080002b08000ef4146f10032080582700319c805808033fd0164dc807a142198004e028a7400ea08001f30218d88076080006b043b8486020557d80048b52958000447391001203eb7d0003e080138b0053b4807c0800be900adf481da778158000c08028210ad010801808a0c4b000060802408021950152b880801c22180030096a280036,
  0x802db303a728803e3748c4006a0641e80014080fccd0001f0802405fcc8007e100001d080008b3969450084b47244004c2c6964005c080553d0066bc80540801e710bfa74812c14e15400b4044f9c000608007e100244081b008002abc877a0808203d71c013410fbbc013e0804a030335d881da0c5349900000481208bcf7c013008008ad117d148044080460900091480760804219001d1080300800053032bb08032d4a58400040800c8900180c80122187c00018080d50b0019b0804e23883c004e01b558011c08001df01d9e0819614463c008001d24c0016a644d8006e108344022608000bf063420802c0857709000058800a06feac015870f1e402c20800edb2e530080ccb41878009013cea800267227d4004e08028bd0048a0801e0800c07487c84800c14986c00820800a3d5ba74880860801aad000afc80041e426c008c,
  0x868b0100002c800a08015f7002be080600547e0000e08008410074448030b786b4001c080511102eaf4c07808001c9012264801e08002bd08004a30142810036080052f0637148044081b8750000d48078c928240016137a30003608021af068d2480d408002411ac7148004537c24005a0817deb0016e0803c2a1d8800060800eed0012fc80c2080023b010f588094080150b059310800c0b4df8001208046e500039c8060035acc003c0800dd501760480322126c8004c02e800015c0800f6b02a1f883de0800e59007fec81f2128ec800022e10140070081f523000c0c801ada5f70000c7d3b1800160801b7307a1248032080229d0073a880f6ba03c4000408029030013bc801a080083f01e14080123f565c0036397c70000c0803f59002488801801be48000a066cb40050073e5c00960802ccf00dc8880280a01280020200378010e0869cdd000104800a,
  0x1b4474002e309738002c080465d0176c0801e080686b0004cc8036082ff1b000098801805276800160807e01000b1c802408002f526b3bc801808088a500150c80320800d81083c6081480805a290036308030080109d003570803c192af800320800bb700b1bc801c082c77d000054806005b22400120801e070016c8810e080007103255c80f8080040f0b6954830a680238026c080036d01a780801004692000262ba404001c08003e5080044900d50d000e080048b08bfc0801c08001390471d8808a0b78f4003e0801feb000808803a0801dc506b1fc81b80803bff00fd0c80ac060d14003008007d311088c8050080d4a5003994806608252df000a30801c100001128cf08803c04a4c0001e0c89c400080c0d7c000a0800b2d04abe08048083357b000870803e080fe570017cc808e02062800620803541003bcc803ace1a80002a080138b0075cc800c3156cc00440802849050d0480f60807af50080e084b6,
  0x539c500006074d2c00361684b8001e0802867002914801e03da600034080022d033b8880180801c8d000f4880420d7754004e0b9c2800420801f1b05dbac802410e27c003608024fb0d9590802a08087cb00344480360686d0005401c038011a080009d0a0b54817a0b826000c2080006108000c5301e9500dc962b14003e076328003c17201001aa19300c04b45f999400120806ff7007650803c08004ff0ab498803c0800ae70073e0801408027170006f8803c223f000024477d4800420808f8d000df48042075e9000281069e0001e12fc3c002a02ce5000620801445287c7480785b2afc00220800b570a5a38807e0800355018bdc804444900c00160371b8006207beb4001628cb48009e08044a10011cc801608001c1017430847c1cddc8034208012230010dc81180802c81004c8c8030087f65b0000b48068,
  0x800827485e7c81560216f8001608003fb0121bc806c0800ab500ecdc80d40802ab90353bc8022080110b0024d88014080570b023e9080100a665001040414c8002ebf2b9c00660803e65001ce080c6080079d02871c80440b051c007e83d530004608075a100039c83201a290400120806d610018e08070063b4001a0080035502fa80810c080048102d79881560800053080028704dbd50002c168b80012184444004e083488f00024880220804a57000cb4807e0827c2b0001c8801a062984004c080085900d23c808443715400200800e9507522c809cc3c454000c0801f4900128c80e2080db3b0025b0801a087db8500004480242c03e402700800e5d00df4c8168080048100bbcc803c31853c0364080285b00090c800608047b1011e988072149f0400120801ac9001d108002084739f00004c80b2b4d098000c0809a4b00b5b08002025bdc008858749c001208000b30b221880a4,
  0x80013d03502083b42e15d8002e085554f0001bc80f820d4b40178080348b01227c805c0802fed00481c8030764c540022597120000808005cfb07d90809008005fb01561080580807057005b80808c246178024c080015108001eb017cf1000a0cd6a400123ff558001808070510003d8807813fff8003c080002b0c2400808408698270000d8804205472c00f0080067f00729c802a2085c0005c07ca68003c080222b0907108012102ab4003c080069d0a9dfc80e20802ecd00f8d080560801ad50008a4805ec2de88002c035db00048082e6250000e081501b4f40000a0810d8100279c801e0800059080038f02c791001408004eb061eb8802202a8c40032083fbc5000260805e080002b0678b480500801cc903337c820a280cd002ac08090c10014688094304830004e08000e508002d70a530d000c2648f4001a03ab68005e020b74006e98a2f0006c08092c50021e880d2,
  0x802eb70004f0806a08ddbc01447ee6ac014c08088f3000c2c849208034e10355a881f201a18c00240281840046cefb2000500807c4900b9c0800408018a700aff88008080011908001c903f3b9007608005d10a04648090080013906cef4800601c350001a4e4aa4001008007c90a6824801e080a58b001e008008080046302eed080f408033a1003af88050c5a74800fa0ff7d40038081a4c1000ac480ca083fea70000f080a4543c9801360800c89069c3c8072082743100028880240819cdb00009080128e190400f00800fef0235a481860800097019080814c08017d5042a48829e080360700df8c80800805c0500917c80300cc344001e2334d0001208001a500f91c804220ccd8000601bb5c0052bf3d48002008003555e635880100835c39000078803608005a7a6c20c805408002b301341c801808008f500627c8006c0b8f80018032f58004e080006504581c80260912f2d0000108048,
  0x28d70003001f2f0004a0805bf1003f14803008023a7001694802808000a708000df833665003c0802c9f002f94806e08001bb08002f900953902c40801e3d004d90800c094b34f000028807623f37c009c0802eb100711c80120801b730203708048031c200008094c4c1000010804e0804a390012d48028080543b005604803208000290b39c080300804d9500106080100327c0001206bbec000608029f30aa070803608001c903c264800c14e6a400240809fc70042cc803c08023c90a88f4800e0a16f0001c091bd0b000018807a0e5724052c080107300f90c839e08046df0024b0813c080008b03a9f88026031d2400160800013520800800c08193f10004c8800c080050900bf70805a1d2854000e0c13000018080013d0b8bb0800c081e007000a588022080090500195c80180870799000174809e290a68002aad2484003c0809c4d003d34801202942800700800683005bc8803c0800935021cc0807408000e50727d88054,
  0x80006707fc74802c04f864001c028d6400260803979040e2080280800aa9011a3080301beeb000de1058c40086080aa95000ad880ae08039af0010dc813c08046d3032ed4801239ebb000f208021c708d41c80360c8f20008801a7f001ca0262f4002e080040f3d8360802a69fb0400680cd7b5700000480600800d1f65d2a480c6081fff7000c50813808018770037008030039e2000040849e590000488066420ad40096080006b099c6080244b4038001eba714c007a082270b000098801c0801fd3002a30803608395b300006c801408016190148cc8154041394014008009ad016c34801e0802089002d3880d0c2f658001a080015d039c2c8046080009705725880500808fb9001c28807008002bd01420880020803347007bec851408006bb004a3480302bc01400540801c4b05ee6c804207a3a0005a0818dc900012c803603bdc000380802be708cd708084080023b09c188801c,
  0x80119b03789c81b6081bdc1000690811a3c5a5400500f1684001e0200c0002e0803f0d00573c802a01fd10002608006a30041bc80480800fad11984c80788427f4020211c1c0005006c6e0022605889c000e01d18800ba08055790039048018080238f008eac8060185da4001c19065c0030080410b004bb4803e01f0c000160800083080040f01e9cd009e051718003422e4b0002602861c00820800641ba6de082dc081d3c30000a88194080121f06f4c080040d09c80026213dc400160814ad30017408006080107b03c714800c527d6c001eca3320001205ab340036083c16700015080c602b9bc00085f76bc03d8080032b0e8b7481180805cd102d18c804808001eb034c2c806c87e874003e080076102d530801e080c6970065748060354ecc001c097cbc0056276b5001c602d89400680eedb4001c,
  0x58530005408078a1000fa8801201c494002a8eb3f000260805c8700382c8058029424001e0803be3002da880980f32c8000a08038ff00099c801e0801e01003138805a54027c00660803bad0022688026080062b7b7564821a292c98003c080002f1b3600804a08006fd005e0c80a00dc1ac00f20800fd910c9d882b2db7b0401200f1ffc002e08002f50583c8800e08516b900028c803a0800623023028801265df84005a0804c9900b8e080320499f400660803cd1000f5080040300a8004e08051c1000f8480122587f8000c051f30005a02898c003c08001250191ac80da0bf7700300097838b000010806014e390000408024a100b6b880540790800024115848004877a6780030080a4cb00082880540806f85003360800603707400740867ce500011c80280800c912e536c80140841c0f00004480760800eb713e1088132080283d0017948054,
  0x80164500271480120800ef914d3b0807001ddf0001e0585cc00062dba1800082ca3e8000c084d7fd0000a08040080004f08000531fec61006e56c0cc00541f68d4000a104058005c08091270039d0802804a880004e71b494002a08000f10800359020491002008018df00215081e6080e7490029fc81600801ecb03e724800e039fb8003c08041210006d081cc080095f0635b881f40514d0024c279a88003a0800ddb0263f480b60b5ee8001c08007ed027600802008000a7080011901c6c1004c19ed38001808000f108001df148399003c038e800048032d3000780800b7b01bf008008023e70001208002771143c480180fd0f4004608000c1016e30801a8bd15c001cae533400f60800b2301a1788044104b100526039e7c027e0271d800060c96c400129086d800c40865cf9000030803208001395facc4807e0a44b0b0000108030082c9150001d08010,
  0x6569403d208b211700009081c208008ad02928c8002570c88004e08c165700002c802e08326a50003f08038080010f080025f01f721003a8b08fc002008002ab0206d4800a08000ad02a558800e6e243c00420806e950089f88046080020b2115248036039600007e0805d0b0031ec8012306360005608015410a19e4801e0809b9300cbf88028da15b8017c0801faf18359080ae1dfecc0084080b8b700015481900473c40156080bb1f0094808026099854004808001f703fb0c808a21cf50012c39bd6800caa5857400420806ee30011a0801408000ad01e038803c4a2d80013608010c901574481e6080035f25e4088030080114531f908801431a3c00010159ae0000277351c000a0807eb90081d880020975da700001c8076d856580044080145900bfb0816c08516cd000048836e080033d0054c4809a0801525000b2881dc027830005ad363b400280b9eec002c,
  0x1a8604000608005d50369b88022080292300147c800808004cf0d08f480345f07fc003c080077308c96480ce0807a110047788004183090001e08013930a119c801ace6b400070080079d006360800e98bef4000657eb58000a080028105eb3c802c09c648100001c803c0b7e1e7000004800a6c42c0006e0800bb700c43487840805147002f7c808c08042cb003d6c801e08107470010288016080023b41c5bc804408006df01f6ac81da0800fd100d960802e3fdc2c000e0801f0f000ff880124df65c001601b6a800300800d0f00115880140800617025fd08016080468d016ac480500e05cc001207a620001ec6ff5c00340802d1f09b55c802a05eba8001871ef680024cc59d0008a082665f00014481b80842f5f0002d480420847a170001a8800c027790001695c2bc0044046a1400702332440042080247d007a888006a9c494007808149db0039b48024,
  0x84818001e0bb7d4000401a574000c1056b4003602307000420c864c00e0080f5170000ec804001fdf400a80a5f3c018e08066d1008cc0838808000971a0eb0808c037bf802b8036c88003408087c5003fc08014080014b05822880280845bbd000348807a08a9df900009480828cf9d000bc05dc28000c08005d10df1c0801e0801e07001d14806c0e315c001c080017f049614804808001c900ecf48002081d51b0001a0803401f4e800780803d97000e2880ae3dd1e4000c03a23c008023a64400360801ddb0f9638803c082b247000890800a0814ea30000fc802608097f700389080a85fb300001607821c001408002a561bdf4801e039350003008354fb0000d080a2044c14004e0a4ae7700001080045b0b4800123dea140252080062b01f3e081501b0e400110080c24b000520823808002571c9e90829caaa6080072,
  0x81512800cc069f70000a0801cb715cdec803c08c09400441824c400280807e350029c4812870fbf400068625d00018142a6000180806b9f000b508010080468b002f10800c29cef800900275b8004e17d0e4006e080e2870012e080ee080092f0022ec803e2728b800160803a630018fc80741eca940004080b50f00060c80120800f1700b448802a08001cdc8dd8c80800806521002924804e0801d710025a88004080016f080017f02c5510006052c74001808021f5008484801e08057a102cfe8801808063170002b8804a05cb3c001e029f0804c68024640038988b7c00f408002931d09dc804e0801da5007f38806c1ea5000050082a9bf000820801c0ff048009863b6680168197738012c0800655a5feb08160080013d010fb0801a0801cf300271c80246f289c000a01ea80004e64572c00380241ac0010c8e284000e,
  0x80143337f1e4804c080640301749c80440801ebb007784800c2b0594000a08013d900f408801a08004550c6fd4804e24bc180036080ac0900395c83ca08fff17000018814c5d3200002403e918001c0800b8905ce80802403bdd80006080051101197c802008001a3107b9480280e337c00d808002e318b4b480502d545c0010c12d74001a23a2f8013e2c53240246080044f005690800a08090c10053ac8026ba3b30002e1e62dc006008001396c161480e0080337305cee484ba0800071080067f0351c100080814dcd0005308024090138d000058802e0800cf1002874803805137400180801d3903877c804e0804bf1000cb08010219ab0001e080085900435c801e080017f0800251019999002a0801147004e0c803c0800481086b8c80e40804955001c8c800c7ab3a400300800cfb0045fc801408002cf08aa54802463514c00408a7f5c020c06cc2c026a080028d00aaf08028353b80044c,
  0xc803e80002158a7c0012cb49400082080016f0a9fec800e1c88e000046c5c58000e0250b400d01935fc007208020e30314288026164e84001e0805107000d30807ed1b414005221e85000f81ce8e0036c0802f5102d218822c08000fb08004490192310018080431f016200800808032d1011870800a08008db00e184803c080fa3f000a2c805a01ab50006e0801e130043fc80de080032903a9488280080841300a0f8800608230a70009248002080010f031238807601a70c006813e4840006082a271000140800408000713ae2b8804408002ef953db080160bce74002630ec7800280829981000b28801408f3c000780eb9f0001e08007099c36a4801c080080f083acc800835e874002e0820ab3000150809c08021350106f8803c0a08c0003008014e3001560802a78585c00de32013000e61a911c0328080170f1420bc803cb1fabc0044,
  0x8005d1012bb8804406e320011a0760c400486365ec0036286490002808006b96305a0802c0800283051f98813e0a56f4044a08008bd003f58819cd479c000860804ed100f4f4806a22c4a000780800a8b145b90804e0399b4001a085616b0002e08022082139d00008480e6080047f038bf080040802089007188803c080017b0d93b0804231fc8c002a080006b04ce78800c08003fd046020804472dc88004070f42800a40800dcd012ad08082080259f00216c805c08005fb00295480a0080519700e4fc80e001f10c0096080042d281558800408007f7ba83a080383dce7000240801bc50fdd6881600800e5907b2b8803c0805d95000f9080380800c77027f8081d80800dfd1a04f081d423c68802580836d430000d8802a08047510019148014080046300454c8046065a90005a084257100047480500920a401f2083073f0008688022598e9c00240568a4006042303c0042,
  0x8000bf144ad4800c2b7afc007e100000d08000611c32c10048080315d0005708116080013708002bd05026d0082080263507e18080180ac2f00062080d8bf0007c4801c63dddc017cd49eb40072049a180240080007f041168822806f81801aa0800b2900f9a4800a0800209179040804203837c00ea21d848001a02de6c000a080003d080050b0a48e100b409c288000e2598140028082166d0007a4801e09c87000065edde4000801e134003c080234509da5c80c4080b80f0008648056c8f22800d222370c009a0533d000320c52809000004802209fe88019208007090029ac811c0264ac0142024798013a2f9e7c00a00835d610000cc81ac08006d30226c481ae0800a6f549600800808002e300857080a008000971a62b08014080183500a11880580802e79066c18800c02274000ae093c65100000c80ea2f48d0000e0335d400120807e9d000cd08034,
  0x8019db00112c808e316080003c52bd080068080a12f0001d8807c0801cc9199a40848628698c03cc08001b702e0ec800601acd0002c030298005808001391ca8688020026528002e19587c005c0802291097d9c801e08001cd08001df0195c9003408011c53951f0802a32367c001e080166d001b00807e0546b4000e08934b7000068804e08000d304e104806618b380000adad6b400860800565012c2080283de63000060b4f840072080384700cd20801a08004cfbf39cc800608c144d0000a0803c08004ff016a0880e408018f501a62080406165600078081f8b900027081ca0846bcd00006480c60674f0000c08014e300c9b8804e0fa01c0022080038fbeae98803801f50801a408000f1015fa0800c080005903e69880a00816d7b000168815c085050012208de12d00001c81140800e3b02532480c605d7880046080021d080061f01067500120450d800180800e174024388012,
  0x8099490057288004081aaad000bd0800c08006f723c08880681181c8007c0a2b1000ba87f624010e0804b0d027000802008003b30759408054085442d000188803a121944000c08007db02244c8054080018d00ff9c80361f564800063f5bd400320f76d8002288c83c00140822dc30000a4803a080690d00043880022bdc8c015c0800dcd0ae3948306081f037000d6080ba46e61405200800f2500372c80120800b9b052788800e06107c0030659af400101bd9d4001e04a4f0003c0800bcb0c54788038080065301a30880060a23a330000148004080f8dd002fdc801e1040b80024080017b2116508030080130000c9bd408002a079aac0038034b4400660800251016b9880a23989a4001e187b980016472dac005008033250005d480040806fb500da7c80960857580018079de8001e08b5cc001e0800f0d021f008032,
  0x8004ff08007610030d1002e08008f5ab951c80c255121001de0800049724c8c87ec080013700ebbc8006080026b008c1080183c1920000e0801c2d04be2c801e0803ff10004b8800c08b3bf9000070805e08023f90216b48006080015d00db18801e0e7e04008608019b109dea08004080046329914880382b05b8006609f3e8b00001480040802ec109e6948008241b4c002408cdf270000348016080864100519080084448c000180801b6503ac90801e0e596400760800115080011b034ff9003603d4040026235bb0000c1204b8003a080002b07e7bcc01a080003504fe1080060bedcc00102f6214002608017b300096880180801b5500599880662a1f6400120800151179df88024080059f002dd0817e080028716dd84802c255c6400d20800dab008168823a04c02400ba5db6f004060800d3d1d22848002ae4220006c080021d069cf8800a080083321503480260767a80046080009d4779248032,
  0x80392f02135c81300ee82402de080ced7008ec080100521a000ec0649a8004e24d7240274051c840072030ea00038080013d60f1d0808a1de4fc00040805b1f003abc806c080094f00981c80a8124b24002008002230c5404802a0800035080006d07527900069265240016080206900aaa08036209304001e080014b015c78807448c1f0001e04c34c0016ad101801160b0144000c08008dd001a6c80303cc0bc001e080067f00368880a0080b4b500061880020803ba500dd6c8562080089b001e0081340801d39044b788022080112700438c803e08141f5002348807c0764a000660801697012d2c8048306cb40006044178001a08001d30d0eac8022c08400002ad98a8c000c0803a1f0006e48002c7b850001c080c46f0001c8801a08065ff00e08c80840844119000334800c33f19c000c0806f9d0006ec8004080008b21e61c80380baefd90000048012,
  0xb28ef0001e08003d7056af480300845cc008803c8f400ea0800139018cf081ce080041900a3d480aa08006df0d520080b8066c900092086d0c10000dc80b28a16f800420800425004a948008081d81300025c8082080d0e7001cb0802a1bfad40080487784002aa853780072080062f080075500426500700808e7f00d6ec806c0381cc03cc08002bd08005d5007ced000823239c006607352800480a3978001c0800ad9197a308012080ac5700498c801a37eae80010032208012e0800fa307204480a05b779c038c46a1a4000a1b25b000684714a0002e08000c508000c701bb35006c081317b0000e4803208000bf08001010c4349001001bd3800120800e2103b24480140836b0b00005c80e80805b4b00494480121d2db8003e74bfdc00240800a85002e54803401d6c4002408012b92a2274801a08030a900074080129934f4008a516b980096d175540180,
  0x8007f7144210800808013eb001360837c0801a35108e8880560298540096022cf00070080001d080001f0feb51003601b3cc000e149ed8000c025b70002202f964028e0411f0009843f1c0006608013ed01234480760809b8d000528800e080141b00403c8012a68c08005837cb480168080003b062e088012080015d3f6174802c01dc3c006003ea3400462afc00000208012710b0c0c801612cd50005c089608003608001750800623010475014406aec4000608092990009e880100800cfb11de28801a08115930001548004080755f000ad480182dea54001e08002a500ba308020041ff0032e0bd3cc015e13e698030c0702a0003c08af607000058807201bf34002208039e500aec080081876300034080024b3ba46880660a131c005a23a3a8001a0283fc005e0388c80012555d8c003c5a588c0026,
  0x81087d0000dc803a0de798000e080017f080060700ab45015c0802ac50ae164802a080e0350002c0812c028a48018c03d7f00046389274004208000ef3bab40806c08000a3136c38802608052ab0005b48040080093590fc9c80cc72b5bc036c0805bb101e024815e080067f0508d0806008012fd436570803415ffd8007e046704001808015cd220b0c80600809e8f006564816408036310260b4800404e75c005a036e58002a08008a500d584805005da34002a080099b004390801c31378800d4080009d1a1d70808a029464004808c866500001c8012951b180022080052f00428480543ea72c004a080268f00f458812402d12000600800e9525b660801808001cd05d5d080440612c8030a080015b02dc6c819a08006cd01cca0803cd9aaf8000408007274672e080620334cc001c08001c101782c8026080048b00e558800c08003cb03b6008052043d4c001a08000a301ad68807c,
  0x8030670307448066044c28000208033830062a4800611fee800180800b2945cc28807008043af017178803077c2f8003803773800fa0822cdf000a5c805a08563890000c0803208010690064048042070658001e3c9d840028be4334000608005b3034bc0800e0804d9b00445480582b7a24003046a58c0026061a38006008121eb0001d8803a080314b0017c480e419f08c01940800d210037ac80100f1d4c06fc089cf4003604cce0005c1e0628006c5976b0001e638b1c000c69ec24000608011fb0167b080181dc30000121e6cc400420401980028080151705f7188014ba12e00066080997d00a85c80049680c400680880c81000044800c0800c61294014801c0800b47004df4801a080337f00ab28801008029ab00061880080800d8500177880220803d7b003f6c8078080aa5d00015c8062542f90003cd9c948001e,
  0x81034f000990803608008e904311c808c080ae4f000274803608002cf01b820800a0800d6900a13480320d0178008e08020b10118448036079260001408003970059a8802e06312c000e082dcf50001c0800667f13c0036080155f017bb8808e080183508d6e481089dd4b404ce08000e908003fb058b01033c056b9800060800d2b00c354801e08478e50000c08038080052f0053b080d20809d31006e54802ebabc1000203af3f0003c1e63080012080076106fbbc800a044ca000962c211c002608131dd000148803c04e410000608007451e8f8c806404218c001209ba81d000018801a08001611a5fc480a208000c10fde80806c0b211cf0000088042080047f01afe4810c069144005689af20002a901d84000c0c1230d00000480340808ad100636c801208021fb005388859608161a500065c81320803d0d001f2880520708b4001e080008b08005170284890230080061700c00880280801bd102fe688012,
  0x7e60400220800907023c88804208008339a058480780779c4004e75c5e80030080040f3a76b880bc080062b2c19e080180800977003fb080060844eed0000f4802a080a2890014f0801808001332b4ba080100474000048080045d043230800c08007f700b2c880240253500012083a3c00020801bd909a3a88072080233300136c8270083bcc0532b03340000e674714006a190d1000ec14a7e8001c1416c00080080445300064080180801d3500b530804e0857745000034801c080015b01b8dc80181017fc005408003cb03981c8006c418f800c250e8d4002e38e96800140833cd70000b0802408009f7001928803a0801cf90037d4801a0805afb02672080580802e9d0138f080300df6b0008008004c70058308066699f4c023a080236b0093d083702cac900168080142105f820802008148a30001a08088080033500d4708014080007f04f65880481a10f80004,
  0xdaeb5400860802173033bc0802808002230800469011d3100661728840012080165500ae00808c080a10b007e58800c080854b002170801808022f70d2b6080580801f7501ddf0805a30a1940066080152902e05080181778400050082ef0f000a60804609cc8cb00000c8018084159300018c80560f8ba8000a090c135000054819208005150ba90081440809ef900a428832606bb0c001208142c90003388016080775f0014dc8018055b3c00140334940046080a4ef0059b88074d09d5000be0805e2b000654803e100011509d628802e08002e3007efc80020809f73000a7880166de1bc00c608000ef139200804474f7b80024080668b002b9080ccaeb67800d8080312d002188811e0800f53061a1c80a401ad44000a089c700012080099b00177c80b490eea4018608041bd01cba8802659296405a40806ff70102e480060800f1707f4b880320824ecf0002bc800a080c2d50001e0800804aef00042,
  0x4babb80036080c313004b44816e1d04700102085e74700007c801e3b621000884f626000120802ab9049d34800c080244d027234800608002335eaad880a408003c719183082520325f4008e1bb61001560a3543500000c80500800115080015b01510d00889a989c00020802719000af081483824a0002a0800aab01c2b48018080635f000354804e08016330d13408002149df40022080024b0077288048085cb4b00007880e405556003c2371b1c0046085eb7f0000f0802603c4340060080011b05a28c80540ed8e4002e441180004e080229d00c9fc801208000832a1d4080360800665005ed48038080031302f8b4802a0b5970001cd83df8000e08001bb08002dd032bad00a6080010f03cc30804408000bfb8cd6881ec01a81002e643b03c00200804613001a84804004011c007e080b8cd00523881a0105ab80192b82eec0042326c60001e0820f83001084804c,
  0x808131003a1880ee4dd8dc00140805419000a1c801c0814413002184804a081fad5000c28802408008ada7e9f080408c5e3000140654e8003a08011451c23e4801e080003b080022d06edd9002a080004f5dedfc803c08018ad0d4b74801e084e77b00003080300525f0009826e24000460acd94001e084fb8b000048803203a09c00061d7e78000406e100005009b720005a166f54006008002a1080035b009755001638e2c0011060866000280810b8300015080a808012fd156900805a080063d0026f48006063540010eb9bfbc00481696bc05be0277680002080c487001c9c80060800f310321888022046b6c000c0870f87000024810a08006fd064ac8800c48fe800010080dae7002a6080180800a7b008fd0806e080033502feac8030460654036407dd3c00180823f530002648008454c64001208006d90fa8c88018901a48002ac992540006,
  0x80771b001cbc800e08071150131f8800c08a83670000508460080113944ead08020335cf0006a06c8c4000c0e23740002030040002a080267b0b4c34801205bf58001008000b30ea5b8800c08002f96afb30800e080460900059c802803cbc400180826a5f00017480d4c62f3c009a08006a10039188450080a22300127880020233d40022080050318a710810a7c27ac00ea2f1658026815e028000c0800043611d6080c0080061f03d7a080300805f63005880801a0212cc000c17deb400487f4a34000a08002cf0800751009871001e119de4008a080060d04fec0801e02835c0012b27520000e08007791c909c804e08310bb0002f8806c081e4d90001f0800a034adc000c02d6cc006c77e11c002c58efac00304fd74c00be0803835000f78815e9f0164042608004d5009e908102960e7400de080df010004d0801c08002413b26f88068,
  0x853f5d0000548014bf06a400180ddf24006a080055701b2408090080286100d4a08002032cd4003c095aac003c08024d70007cc8012a9fec800525f808c00320800137029b0080823a325400da08314e90009f88280080017f03d27883c2080c9b5000224804c0803ba70530ac8002082b88000c0800371510d308012081e39b00025c800c080091d71a25480400800eb700986480480bfd9c007a0800f950046d0806c125ae800160908f40026080003b080005906dd8101c0080004905ee00815831aa7000280831591000900805008021f502d920801ca40ad800660807d9f000ef4801a07d54800180800b1b025b088024080041b016910800a080c4c0048080048b7168bc8080084a99b00013c80dc080528100063c829001a04401c6132948011004ae4800340822f9d000120804e03af5c0036085a28003c080413b00ada0800e5f2e34000a0787b00006,
  0x6b3250001408006a1002c988042069524002e080a4ad000168800c0803173001350800c080a295000738804401d9900046080f2db0024fc8060052f7400240802add006b34801e0801c00024080137b001d88802c0803c1f0030e0802e01f5540036038c280260912638007808005110800907003309006a82dcc4003208839290000b080a00803c0d049ef0800c0826d790007f8801403df90001c082a68300010880184597f800c6080189d0025bc80c805cd640052026a18001a0800e3500716c8006080aac9001828807805d4180054080260f038e70801008011270017d0809008009a305b35080420898ec00420b4078002c080028d00fc70825e083257500076c865838ed640030080138100867c8020030ecc0010b11c1400080805123027e2c80ac07ea2c00122cbf68000c08002ef2afa80803656b6a4001a080018501f3608028184c500012,
  0x80019100b0f4801e084cee50000788018081a64d0000a880300de3180014080045d02ac80801c0800d4f0328988014080184d0195a080de0240ec04ce0800805acbba8805208001f3c11604802482c404003c080080f0021fc8014022c04000408001eb08002f50519fd0054b71bfc0020081cb8b00049c800a13db98001408d06190000508300a30cd0012c0800527058508803625435c003a08000c7031128803208003e5005974803a080002b0600008024080011b3849a880122730fc0020080720701738c80760800125045228807e8c084400780807ce5001014800c01b594002c0803f3b0288ec800add12b8002408312790000f0804808003fb004320803008000c508002e701cd410030080060700d86080184761f0000208253db000e0c80820806e7b00076882600353f80330081d6330008d8801001b348000608008f5cc0aec8012cf0df8004ab175a4003a0802011121830800c01e2b80024,
  0x218440010080015b016584800e08000a7059ae8800ca2d4900088080058f0045608008083305f0001708052080095940833c80b455c134001406205c00040801b5505a18c806c17ed340038023c8c028e0800a1fd545b08160588e700042025044003c08005fb03d4dc802608001d34f127880540801b230b8a00803008fb60008208018df000f3c8084080325900fd8c80560802197004618816008052db002d78819acba674007808030e5017444808e48dc6800300832cf9000078800c08002091372b08020b9e7b0002808001b15f39a0803605358c0176082c9b9000b0880f60803455015e54805e2bed20013824f5d000ec080032b004678815c0801bf7000a6081620a5c740042080179501fa98808e08019b1016ecc803c4638cc004a026030006008010250cb2f0800c0803b7b00056880162a255c00966f69c00096080006b09ed848104b2a284004c,
  0x49b2500030085afe3000050800a080125f00585c8008085d8c300007c802407aaec006c08015170046c4800601c580003c080371b06a4d8826824b29802fc0802185002540835e3a7154004e08004e1293ec8805c08004a327137080187da700000a5f0fc4000e080d6610008f0801615a46400140801993001a54800a51dc6800020ec96c00a208b4b83000020801c047628017c080013708005810249d100c008004c70b83f0801c07f158000608015f713e90c800e08106070001f080280800503005940806c082832d0005288012dd786401681117bc016408009ef025844802815cdbc002609faa1f000010804c08000950747d880f20800b99301ed4800a080007105a0008414085734d0000d880ba51adc400500800557005adc805a080025100a3708012081534d0001ac80223ea85800560803a790004b482d6023db0003a08016bd0ce0ac80200805e0d000cac804e03c100001e,
  0x26dc0006e0477a4000a08024b50995d080660801085005eec8026080141b0075c88004080038b0463b080e408000c713c248802a56d3b4005a080052f232ce085469b00340026080017579e5c881bc08df2f1000010802e0850c7d0001a48048080018d080035505030500f60800ae73990d881140242100060080032b008f7080080801147145940800c0803901005fc8800a0804fcf00a08c80081ae81c0006080b14d00027880362d0d4c007e098840700001080c4080128f01de98813a1f9354003045379400dc0845b7100050482b2080246703001881140801f7b055a10815e08022f70fb9a4818a04d9a0001e0849a690002c480a203e9a0009008148001a4080d0a300910880187193e800320b5c9400240dbfdc001e01bf2000420801723010db48018080036d04c06c800c080124100dc3c801e0800137080016f01a10900be18d56c0036080062f003ab080361a7edc0002080026903bec08048,
  0x929c80054008001eb04030080c602a4b400ba9c98000024080028104d228804c184f200014080269f0351888034042b70010298961c0012c82f6800200805e9f00791880220800bdd01362c80360bc2f8001e1b3cb4002a027ee8000256b08400060800611008a6880400801aad000c78803c080013900ed608080a09420000a11be6c00c6,
]

theorem S0 : RSFrame.seg 52999814000000 52999814998724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014414500400110500114400114500010414510114410514104010514114004414014504114514114110514514510504514514514004514500514514514114551554514515454515555555514515555555515555414514555545515555511514514514555514515515555555550555511555555555555555551555555551555555555551555555155555555555555555555555555555555555554555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999813991808 0x0 D0 7568 = true := by decide +kernel

theorem F : RSFrame.finOK 52999814000000 52999815000000 52999814998724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014414500400110500114400114500010414510114410514104010514114004414014504114514114110514514510504514514514004514500514514514114551554514515454515555555514515555555515555414514555545515555511514514514555514515515555555550555511555555555555555551555555551555555555551555555155555555555555555555555555555555555554555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999814 * 1000000 ≤ n → n < 52999815 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999814000000 52999813991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999814 <= b) (hhi : b < 52999815) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999814 52999815 RSData.cov b hb hlo hhi
