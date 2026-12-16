-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999704
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:46.11963+00:00
-- url     : https://prove2.me/submissions/8cf54882-22da-497c-a322-c09c434ff570

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999704. Every even n in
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
  0x1c0170001206ab6c003c0802ec10025bc800202d2b000120801f0f00e7f4800a08001a53678d8806e080099b0968fc8052080076138d9d8804819c1580042107f3400b6082bcb700005880a081fbe800aa080076d34db34800601a16800101aebd8005408007e1632250801a087b49700002c80240f7184003a2b5f60011c080026b080055700d509014a0276a401d4080285d0005b4817a01cad80016080029509db84805a1b979800ae05efa401140800d812dc42c819802bb3c014404b9fc0026080091d00e8d08004080020911e3088050700298002416b8e000342b0cf800740c5f9000360802a4f010994806c025c4c001c0802b1301134c805608050290013b8805e080033b00bb148048310524008a080fa7b005538807e102ef400080304fc001c08018e510395c80120813b0b000ea080320800e5902389c801e0226c01624,
  0x80346d02b7a080540800f6b006078800e08000fb0800287025eed002a106d7800dca3737003c821a18000e2409734017008000c12e62d4804c081bf4002408008dd25e924806ead35a0003c0803d2101d408800699b68c00583eec2c004208007551ea7e8800e080226700673c802408004cf0f03a48096026ab8001c0841ed5000060817c08018d104aeb880a008019db00eaa8802603b9d4004e08004fd00a480801008023450200a080aa032b64001810148c001008001190154a48086051c1000880829dd900072080e41931e800660eaa14005491734c010880e9bc00a208ed70001808665db000060812202e36c00400803c0d03d71c808c08005d11bc5a4813805ea8c02d0676e1400e208000352acc90801408032b70129f8803c08001d31344d0806608001a3299d4c803002347400480b506c002a081e63700058082204085400018,
  0x804fbb00d9ec82580801f0113391481d007d57c009a080cc2300012080500269c000de0ce5a0d00000480281716e4009e08039dd0106b8800a0347340014080e9630017a480a807cd6c00181fc75c00040c7f2c006e0801ad71837288018747c680034080366b001140801201d36400fc080164f0789548018080921500330c800e0807f5b0009b880a80803dcf00d0488040080138b0076c880c644577c014a080173301f7288032d45d24002433286400600800cfb03b40480725e09880078081013b002b5880461170fc000e084a701000100802a37dec401d4081708f000904842052579400fa080075100bcd0801e0802209000c0c800608178bb002268800e3fe074002a080a5d9003ae8805e08011a5000f54805409dcc8f00000c800c39fef40008728c540036177ee000ac020b0801b8080326f004b88811e028adc0012080151f027a68800c,
  0x803071007370823808004ff186d8080560800709054fa4816c667404000c036b04006203e1a0001202c95c003c0801ac91456f480d00331140054080215908feec802a05bdb8002602a5cc003008000fb01749480160806fcd0035d0810a080010708002e7039e85001008017e1034b6c801a03d7480052192a8c0030080349103e5bc80180800251006c9c8006081abeb00025883860370ac01f61b0c300014080167501f3e8819e1144fc004c0802203004c5c8116083e1fd00026881720317dc00320800b2d1aa200806003d340001e080cd25000754808e074dd8000e0800a93027994801c08675050001d4804e080017b080018d158ad90026080102b07f144800a0802b6909f348801e08000a3080022d03e31d001404e0c400160800e2149ff9880360d1b74001a23a75800f008033cb000c5881060801777000a5c818e0806b39000320816604f4f4001474fd440006080153d2a7de080be,
  0x83a91003d008000b5019d7080fe02d964012008004d500a7d480e821b454001a0e641000280d05c0000c080e02d0001988092046a74000a14517000aa72e24c003608240cd000a10801208009ef0016e4809ab4ea4800360800833003fb4802c115c3400280801cf9002b8c80260801d5d0291f8802890a3f8002a083c0fb0003b4801e080758b00472880e408006f70681f080fc080067f565e48845e080044f00bdc480300b096c00460800a6f003bd081bc0800dff006d6880962ff0640024080017b0e6ebc800c080bb4300632480620a057a500000880785bcfd8000c08029470326e080be08004934d3eec807a03faf000428b61e4009008000e301d3cc80700800e27279a14802601c5e0002402e5f800700802231090a3880080b078800f00802ddf00693880060c005c100000480460802fc30007b0803208006f100a1fc801e27a1b000b4080006b080025f02f909003c,
  0x80015d0288a8808408000df0ddb808014027cb8002a119e9c00280806791001404816e1166e800a40809a7f00215080160c88a4000808261f700032c80420800c250499f080180821071000220806c022da801bc088060f00013080221ad3b4002a095bc8002a0869fc10001bc8002080110500b2a080600807a6901676080229065f4007e04a2e0001e0452f4004e083bff300004882d6917304036c0800a631c410c8014174cec001c0812b6b0000cc802c0df18c000c047cbc0042080011b080019900e151001e08001a5010f5480c6080084102aba88010d96b1800085eab1800300805135007eb8802805386800de08253570007d48012080145908752880120b7a8c0054119e74002009266bb00001c80120805c7d0100e880c094d378001c34c440003e08021c1003f7480883f762c005408cbec700006c8062511678004e0818ba70008fc819e,
  0x472e34001c0801105018b64808404080c000c08399070003b4803217c89000c4c402480120096685b00001881462dac040168196f0c000a080009d08000d3022669004408000a308000fb0537b1001290b35c009410000c5077ff4818622ea08044c080036d006c4080480800dff4229308052552bf4000808002bd080030500c47d0040080026b04236c80380a2e2c0040770f34003026ea7c005a06a2d80030080510b009b2880360800d0306ecac800808cb9cf00004c801608002514a6a3080629135740016080279b0e1a8080080803871020f9080a602211c01941da07c0132080c4730004288114080363b055130806a01e03c002a080015b08ae8880440800eb7029cc0800c080061101836880520691ec000808556390000ac802a08000a30b27e085463567d40006026ea800fa080009508003130c6ffd001808044c901671c8024232bfc003c1343040012080110b003f00803c,
  0x95392b00002c803408020270012cc80440815fa7000ff4801c08002ef00524480140800dd315b1ac8070080201b0696fc80022563580040131d78003c095b64b000030801e080008b08004c1029cf5001a080dbad0001608018449bd00004088e01900004881040a98a0002e080016726847c806608002f9010ab8816a01f4cc076c569cf4004e01ce30002a08001a30128948030081de8700012c800e0804c0f00d760801e04a8f4007203a580008808001c100f5d0801e0800751a9173c801ec5236800360f834c000603348000500207e0009a08001bb03da4c80205057bc000c0800f43016ba4801e08036af007df8802a04b9d400247a18a4003c0801f1b01156c808ecee87800200486280024080060d0451a0819e08028bd0058cc81980804219003e748070c0a824000608018d9002508800808003b902b7688072080066500c5ec801c08021c705c18480120802e07090fa88086,
  0x1f1f4002a08007b5001d10806e0b714c00665b16380024080028d0de1608048080028108003d100613100580801d3f103f20800e4adc1c004e080004908000a30aaf79001e08d86b5000014804805e244004808011e7003c1c8154498e7c029408057c500c71484740800161080032b0380ad00c60505f8002003b22800400801421097db8802c080122b000d30803414fad800360800277035dfc803ed413e0001202282c008208043ed000dc8807a4f30e4000a04173000300858aa5000090800208000fb4a476480343c627c006208011a100f320801208092c30086a48006097af0002e2c0a24000208001010155508156081097f001e448036087c1530000888064080043f003e70800604e7740008084720300039480c4080018500e5bc845808003c70161fc80d208431090002a8816c025fe000e608017e900284c81e608035bf00af28801c0862500032ac319c00160801511001a408002,
  0x3360c01703c52c4037008002f9275d3c83a89389ac00680803df3037504804e080035b059600808421f3080046486d4400020b8148000a0790ec000679a298002013bdb800060800f0b002614800a08095270007c880480f025800200802b55000538805a39e864007e44bfb8012c01c330001008000c1080035f0776d10006080adc3004c2c8012080017b00f6c080748222c800100800377033b58803009fd38001403f170001808087dd000700825803ef50002808011c545b400869609a18ad00002480740ce7e4d00000480823bbf0800260f239c00060800335cf70d0804c0c5178003008005c935fa18801228000057abc448018080143b004974802c0801aff01dec48024023204005e080006d097818800c0816987000690801209807c002a08010e7000f78800208754400826d6ef00008080030103aac08034080055700631880ba,
  0x8006531517cc80120809c7f001108802a058b1c02be12ce480114080090704e110800c080df1f000308801606189c002408000b50be014803e326a380058080302301f24880180803067000c1881220802eb70006d480a80802e070020a481ce0806d39000238804e08152f300010c80100806b2d0008f480060830e230005d0802408002a500ba188002080103d001ebc801c3f357c002008001390106b48060080109d000dc48004094cce300000c803c6b6d9c00aa0820f270001288268080146f074a7880b40800c6d00e3a0807e0809ff500a16481d69b7cb801de094ecc003c0800c830087e4803208388cf0003a0803008006fd0058c080040818ed70000a8806e022fdc00300800c5f01e3a4800a0801c2705b81880668ff5ec0008025e4c005205149800d87dae88006e0813bc00521bda880014080434f00f0d0800c08007611c596880420a30fc000408004c100c57c803608f1000042,
  0x8016e5004c14813238f56800960372e40170080028d46ceac800408000b30833ac800608005bf538ed8805008005db018208809c08307270007c080c60801cb700121c81aa0500e002040516b80120081c591001238802808001a508001b70da7190002031454004676d2080018084d4550000a880360800a3d256a7c805a5be198005637a62400160220b000a8080002b548dc080020924ae3000014803a0481f8007893e5c8011c02d620016611b5fc003c080b6b3000b7c82d0089425b00003c810e08020c300d7a080846cb29800482a664801ac0804c2d0013708048080080f01bd6080183eba3000220800757007d4c8020025c040060080018d03a96c801808a4540006027fb000120801d2101a59c80ca87f07800cc0800c5b0016e0800811e250002808093f7000240801a0812e2300112c80fa176e68014404d310002608009eb001ff481ec,
  0x204e10000c01ace800300800a7f00f888801e9171e4003c09bb59700000c804834b1ec00080802beb0013fc81bc255b9c036c080b051000374817408084e300dad4804e080a5c50002f0802404ad88002e0b7bc4002a0f29280024b1cf90002aa85f340014080363500d00c80d208002a5080110800408024a100073880184c2ac8002a0802a13002bd4805a023910000e0879dc300007c80b20230d000240842e2f00004880b4080cb6300048080a208000c731185c810e0221a000a408002810061b8801c080006d1372e0808c0a5bebf00000883700664c8011403108001a00800b290028c0801c08001ebda23f8801a08029110007fc80540800ce500e24c803aca2c180002080f871000254804808016b500d16c801208000590f40008006082e59d00050c800a08005d5003120801a0879ca90000bc804c084167d00003c807a0802e5b000860802e080098f6d7d0c801e0816abf0010c880f6,
  0x801ecb00081080b02ecbd0021670d3a400ba08272c5000df0806a04167c000c0981ad5000024803c0810dc500024c801e08000c10380108008080008983540080665775640006082808d0000f8804008001e703f9d8806008c2929000018802c7c4a10005a2fc2c4001c0800b7b13c284803c0800821683364804e08005f30415b0804807e9000162a4f2d400060800d6945aa1080440a364800820800e7d00ab6c828401d7dc0280687d14001208001cd13c338802ab4e76c0026314a98000a0b4b040002864440003c118ec8008a0807807009664805208001f3009bd0805c035918018032f548018c080010f022840801e1584dc001c080082721abb4805608d53d3000020800607e164004c08003130061bc80540281dc0050084528d0004b4816c0800d2b00251480e008fa4cf00001c811439bdd40016d814b8001e01f284004e,
  0x462dec031e08011ab03393080560ff3c4000c67e134002a084e72100006880840517f0001e0247dc003a082c8730007e0816806363001d6278d34003a20e95000120800053832eb4802a08004192bea088020d010f8001c53ac0000200800665013e40801606090c014401a45400428eab38001e305a9c00744c8394001e01cfe800540828d05000080809611c3b4000a7bef40001401e1d8013e31d9740058880f2c000c07052403c22a70d002b808001510316a0807808002c51672908028080013932a1e08012080030500ffe4801a1ff498004c13e570003202a7c4002a0800757048488800a082c2930002c48020095354009a1d8410000c080156b0148988014080011508002cf017891007608013ff011e4480900865ef3000054801208004fd014a00800808032e9000a30806008005d533b7d08040,
  0x80125f0abcd0805a080563f00316c805a3de06800fa080014b04c35c817002593c001208905c5000050801e0802a55000d34800c081fe5b000164806097c32400780800617080061f005a3501f8381bcc028657d110000c083a4ed000078802a0801ad500e4248012778f80007266179400120800859036b888014563ff0004808005f300a9c080820805ea501041c82d008019fd0023ac81b608027770153f0808a03c1a4004aa83d48003a0802ea30b1474801408007db0030dc801608005d10f63c0801a08005cf076a84805808007c90035f4801a080aa17000b488094080000b080000d1e6001013262c2d4001e36fc60000e0808a35001d8c802ab29a9000060805a1f00049c80a8d2ad4400e2d08ff0000e0802a2f00acdc804c50f52c001a0328e8013608016190024548002100e88003c0800a130cd6008010080010d0e472080e60aaf54018c080227504558481127cbcd800f6,
  0x808e8d004dc081505fd0a001743646d803d802ce28009a0881c290000fc8048b345ac0018080059508006df00561d001a080110b0312e0800a08f0e8700003c8030089266900006c80202c9f5c007c0801efd05a95480440800d01082d44801e0801b2300467080280800b6f01e8a0800c08023d5004ba880300e77f800f8c27ba800641239f0003c2f73a8006c0be26000aa10dc14002a0cd118003408096a70001b0800221b24c0012082ae05000068801081ff78004227318c0050086f3c00c60292a801a208034550006cc80e41cf3140108080464300039c8372080599f000b2880180803217008c588050068608003412dc20002688e73c002e080004f0944e880741ac6b000300818c2b00071080040800527011d488026a2aea4001c2f112c005a01dfd000385eb3400030081e92500092080100f41400128,
  0x1de1c004004b51c001a0e96c00124083c4df0000788278cd2db8002402a2c0003c08019db039988803414cb20005a080154900d584805401bc0c00560800527cc003880580800305052f38802009b1b8003007c5c8020409dc0001024f07e400345fa27c003601b2e80084080003b0479a080620bf83400400800a7b1e9f0c8078080a18d003fe4816a0680a800f4080607900063082ea087ce5b00005c80280249e4008a01e7c800800b15f800be4ac0f400140801247000f64800c0801b310eaf4480520266e8000e080006bc08524800c0803cd1003fac8004080c27d00018c800e080033d014840803408001fd036768801209412dd00000c80185cc91c001e0874a1f0000a88030a48008000c08007bb07c230802a02e014006819fa44009ab2fa88003c1d0a000074086668b000128819e02035c010e,
  0x8007270823ac80041eb4cc00260b7be0000a0865d49000114803e1cdad0002808176d50000c080360898405000054803c4538f4000e08003e591edc0801c080045d006f1880c211d4f400a808570d10001b4815c080e27900071c803a080bcff0010f880d2060bac0194080102b00297480c0080476f00b62c800a08004196902b880420800f31026c6480480a0773300000c805a08012fd00c660801401e8c8001608000b5189294801201d688000602a654002433f53400422cc4f00102081f7cb0000cc824808208970000d48028080830b005cac801208006df0093a8801403976000900807aed0155c0801e24217c004e080142f23e6e881c05d3c48003c3f79b0007808003370e10008062222f7402e822a48c00a8080019106098c80220d25b800720ce7e40002080064d030f7080b408004fd042c98802208006fb002f34804a08009ad0936d0800a03738c0014,
  0x80059f0069a0806c08008693c4e888006028c9c009a080033d290538802a0d65240008071744002848f18c000608002f502d798801408003c7253ea0803608126530001dc800616f5c800240800593009920802208003df16be64801a080042d080044f00c1e90022080292300171c807208000d3080023301c68101da21777c067805e7ac00180481740042220d280054080023903a38080381001b0005a0800acf01159c801e08004c72ca9a0800a0a9def300000c805c7b5cb4001c2707d4003602fd9000120803f3b00173480ae83eb30002c08001f301415880183fa1480066078a2400363b28d00084031628005e082b3eb000054806808128a100169c80243b7db4008a5ec480004808000c7067e108018140540027c01ddb8013603dac40036080d8d7001cb0801e0296f400841000053133d64810408016d300f17c814a6b2ab0010e,
  0x7f5520002e080103d0edd1480020fcf40001c08020ab09cc48804e02a1ec00020800557008f488064080f06700366080a4080010f02c75880400802b3d00850880181a59f80074080159b044440807c080035f0244988168080064703b98884a60806c9b003c7c802808001fd12fd8c80020845347000038802e08051d300137480360800e871abc508078033de00080080121f00742080280621900032080f7cf000734803408019990be20c80e00c4594004208070ed0096408024080058f008c788094080243d08127080ae08112b100081c802a0800b03016f208006154e2400da107720000608048cd00046c804e080da090056f8800607454c0042b3a38800220800db700117c802c0993bd900001c811e079e3000e008014750a1dd085aa046efc00020801bc500bd68806a5af3fc000808010c9081f04807c080aa390001ec809c080142f0957e480544b333c013e080c86b0034808014058f48003c,
  0x5c15f8003a08001cf08006cd008d3d0038023abc0018094ee3700001c800c0b2db400c404cfa40012033960000c080151f365bc880b64a384c0088115d0400a401affc00880a6d95900000c803c0db8f40066adf0700018080254301fc8080e008dcc6900004081ba0800167010eb4818602a6c003740801a93000a48826a0809527004334807e0808d790007b8801e0801159182584804808186d10003ac8016080299b0203d0801e1da80400500bae9c002a0800ce5885ee080280993300038080023b0114e0801608024a1017d84806006af5c01740eb97400180803ac00441661bc008a0802cff00410081cc02866800500800371021ef8808e8a6864039e08002954e3fd08214080010197d2688036053a24000e08000bf080240804808016e100181080040499c8003214fc3c00060800095080065b01b4b9000c0802fed0041e080a20800c89001354801e,
  0x80202700156c807808018c106fa14800691ad00005008000a30459a080dc08944800d40800209144100805a080b8130001cc81602541cc003e08003b90309b0800a0801741001b3c80aa92ca0802fe0801e710044ac825a08004fd3b2aa880faa2f45c003205e5e0000a088b4810000fc803052e3240026472120002808007eb0403b080605df81000860802a6b08288c800a080769f0008d0801a0800779006db480100811395002d3c8066080127904b5d0806008024af0341d0803608075e5003b9481160809f05001fb880181350f8012c2158d000b850a240003208007e137e494800c50ee34001c082282f00066c81b8080098908586482da080048b2bec4881a0080013708001bb076f59010e0801619000afc804c08001a3266cf4802008945c001c080fd99002c4c80300274ec007e0893721000060800802bd50003a080096b00b43c8048099cbeb00000c81160800bc3004f60802a0800dcd002af4802a,
  0x80025137ac8c802e0bb638002a6939e4001e0a057800780800313a8ff488026d527d4000608027d1005600803c0803a6700ba8880126f4f0400243ec0b4005a0316e80054089c50b000040807802587000a2097968100002c80b80383640090d8ede40416082ef9700007082260800b233bbc8c81140820a3b00039c80a4bc89e40004080009702279480020803775001c18802401b940002a0d8a9c00340800df32bf6148054080e77f00011480060867055000090805a080023b00de5480088147a40010084425700024c80681bc74c0066080090544d490805409de4b30000088054084cb110000808148081bf910000f08206080b3cb0002cc8070051aa4022a049bd003a623c04c001808019510130a4800c07ead4001a08000ef16dde8802a0806fb5010064800603f48800ea080b0e9000214805a088d8c3000100804e0802e5b005fb48028242c64000c,
  0x80100f0487e0802a87ed24006894e6a4019e08007eb01bec082ec0828d170008e88008080772100117880403b5d88001e51ec4c000c0645cc006c0814a4f0000fc8020087a06b00007c83ee0584d0001e08134d70005dc803608003350428e88060080877700106880360851181000174801e08000830a6080802c8479580060080110b0918288022ac0d04002a080028108003590211b1000e087b19100005c800406513c00023cd0480058080406105536880b4d3bcf00020087a5d9000050804eadf3d4003c081e33b000434801017eefc001e100001d080008b31f32100140333e8001c0802513106680800c08434f30001988024080629f00096080da0800119013bbc803c5bb05c010047aad40708080207700e6ac80740800dd5002cec802882ebdc0072436608001a08101810053d4803608016250204e8801808024a10023f880060800e3518cddc80363a418000a008052190240c08086,
  0x810fb500077480d8080042da597d480181f62fc002a0812f31001c808006880eb40066222528009678b7540048080eacb0000fc801210000ad4e3558801e0aba98700000c8006037680000c080002508001f7083b090002140aa4001008001b1880b84807e03a878009008097b10013988104080048b08005db007fa100a015d860003208092cb000d7c80a0dcaf4c00ce08000351eb7a0801c085ff030000a8805a1d412c003205f830003414f9b800a408001858beaa08052080051b4988c480ae080004f08003b305b1a10182bba9cc00644b9024005062aa0c03ba080546100aac08006081d10700017c800ab3a060008608001e7080026902102d006008018fd003d7c812604af1800580802d3b001098802a0800449050274801e09a7e800060802c9308ada48012080015d3d2ac8803c600120002a080078b156a4480140d41340016dbfcd8006e072764006a080128f079e488054,
  0x80908b00356080060800c6d257a5c801c08066b90029dc804e080000b24ea00c0200b89400034111738001a9c0a54003a08000b30558f0804a0832f3b00023c8034080030500621c807e08021130fc738801e4572840008080add10007dc8004080007f249d8c80120802d710099c080c210000350b56fc80e2080d4c500070880180800e1d0ce2f8801e90c3e400541215b400ba3046b0064a0a56bc005808467dd000354817a08000e9571cc8800e0848f5900028c80427bef08002206f18c00300801645001e0c8002082a3ef0002b0803608055970159ec80160806b050205088072059c340006081db21000078804e683ebc003e13321001020e75fc00041370640008080188f00c31480f070fd3c010e08001c9028708813e47239c00ba08a44803f08451880258080f781000ce8802a08000bf0715c48010a7cd6c0032080006b08000a76735e100120801b250091cc8004,
  0x29b1380012091acc000a0805689001740806208016c3124ef4801608004e106ed3080b60801d7103592c801017acb4002670ee48002e0d06a4001a02a50800220800971002754808c1d9abc01aa0876a69000028823ecfda9400084c1054006a080d4b10011b8805003570800960802b97012acc8016029d6000260813729001154830416e32401ec086be9700005480740bae149000004802808040b700a38c806e08016eb005da0800c7a4f6800162f6784006c0806dcd001e3c805c080223904b05c80160a6aa00006085ee40014080189b249d348144023aa400a6080127346732880980804dcf00042880482eab18000a0ada540038080047f00d64c801c02564400140832e07000314822806505400be08011f50274988018080032b1e45a880ae382ddc002a0803055001158803e0560fc00ca08100a3004de8815e7a2a54028e,
  0x81125d0003b4807a08159950024e08034080060d08dfa8804408010a31b7010810808001670519e080e2080197903fad4804a0803d79002158800608003970460b48022043128009e08044bd000f4c808a089bbf30000288040080164f00c8b8804e3194c40044509204002208000df08001bb0204c1000889f0f0000a08002bd1ed8fc803c0803835040a1c80060800a9f0a2f788188dd862800fc3995300552080083f2506c480060800377254fe080a00800a3d00c8a08030a8bf40005061c7200022080a729003ec48020980714005822aacc005a0801ecb0db7c8800601c404001e08005950057f080ba1919c4005a34e138003001c398007408001cd0464008022023bd4008008025cd006874801c0801a87004c74803813bb440018396dc40006080042521a34880be08001a5008f1c80420610f8017619258c0088080855d00542483ea1e5e68014a081ac150015fc803e,
  0x800b6f0024fc80140237f4002e0815b15002fa080c2082c4c007e08120b300092080a204fa2400580f54540020080036d197c2480280801d63090dbc80ea08049e500049880060800af1013c2c80301b6b1c003c08443b900015c80f6080031308004ff00f679011c02b6c0001e33abc4000a09ab30001e12ad1c007a080071f0bbe4082a6080026b04010c8370adef8c0014080ad5d00ac54800c01d254005a49d360001e08035d5022754807604f45800680804f25024e9880ca080774100147c802c080047f00438480160800c2f309d5080485a9000000c0528a8000610476c003202b4a8003a08000b5080036d07b99d000e0432b800100a90f80020341cc8001608f166f000054801407921c0106856ff800080800595007798800a86ff7c006e019fe800dc08125db0001508140d12f1001c0080090505997080a2080ec69000714818c,
  0x4b6cc8000408006f15d2c108096083fd570000848006086595900004880083e4f38005a08083d70026e4800a08007d3013f808012080a0bd0026ac801208002ab02620880d8080008308003fb0a6b1900122d1f1400120a104000300563a0000c080368f0057a8804808d0ac900001880440db83000180800233009b80803603937401320800a6f56ddf0804e08006ad04e7cc805808006b90ae9fc80120801ce1002040805401d118003e080132d02d16482101fd1740276b4adb000a0080033d75507080780801525001b60806c0801271002508804e080019917a45c801e0866727000210805a5c74440006080ee6300051080064976040090093f84003c0800d2d077e2c80187f365c00060801ca300e7f0800e0802ba5011984800c17aafc004e081075d003440806a0863329000024824e080274d0100d08144085e0810000b8802e08020c503f234809008e164002008013270a72c4802808ef09500003c800c,
  0x28e7980014080cca7000710809403694802a201c67c00042ecdc400320801d9f0059f8806a081e2c90003b4804e03082800600801c3301e49880380b1d07700000885940852bef00029080160800c9100d3748008021d34008a081fe3b000fa0801604038c001e02f898007401fbb0002408038a705621880c6261e8c001e080075705e1c080165ad43400680807e4700376c805208008050268e0801817e950004a080010108001eb00df3d000a0803ab703aa28802a08002393448ec805a08005cf0b8740802601e764017e0801e0102aa0880440530b0004602c12400d48afcdc00b408006650031c481d45b5c0400061eaa20004e023864001601e3a800067961ac000c082739700015c80440f90740018d39bbc004c08bf00300003c800e082a703000088828e08001b70c638c81c20800b7b14865880dc081719d002010808408001f300aed88068,
  0x33b0a4024c032dac00540222ac00bebee16802e8c4801800ea082ef4300006c802a082574d000180802406484800022dbf3c0012080f35f001a90807c08003fd02476880120800eef002d848006095c58005a116db40050080881900f8bc831008abf400200d9a2400042d5c7c00320ef378000c080097700ebf08058080563900090080d40828ed10000c8800a082666b0001a4806e28c9180012102a6400600800161080018d01849d001e0837c07000158859202f79c00020800f4d104a208010100000b0800025d93e0100e008acbc70000408010106e60003e6ca534001c38ea04000e080211300553080100800ceb008c70800208000890fd6c48016080150b08790080780ff6f0003008002ef01eff082b20800f4f00bcac8026080061101100080660800427068024800c080e52500239c803c149464001e06e88800101f9e18003257e79400d6,
  0x3fbb980006080885100552c80443940940012080660700055080280800a9f09b280804a093b3c018c2781ac0432063cb000d28c2f0c003643e7600034080061f028cf8803030cee80006080ac0900129c8056080025903322080dc080023b0250f8803c080037300fff0803c08054e90007f880620fe42c0078088e47500004c80400800cf7008184803008000618f1eac800c13af3400060802089152b80800208eb96d000014803a08000ad32bea880a208001eb3828cc80b68d423801a24872cc00fe9689d8001002c71800fc0829099000300807a02c66c006a080016f0a6338803208008ef00422c824c0800c6100cc3480462e71f001bc0808003000c18810e084a9bd0000fc80440800b510045c4800c01de54001608007f701cbf08024670f98002c0858500004080397900568880325d6afc003c1b39bc00b4080db4300315480045604840014,
  0x877c2900014c80a28a633803d2080058f03b80c802a0801d990029608022080051592d4a4802c080097749d134804e08001c908001df01aba9011a08007c382183c8010b653ec001e091ea21000048800c080001d07f800805c5b0198002e0800d3d0265a48056080b37d001ac0801c080016fa4fb38802a01e81c004e089a480024080004f091a10806e08024bb00708480520780f000d208000250b23a4c2be080017f0b4810846208082bd0001d4800808014bd00ed04802808028d500ffe4801a0324b80010399f48006836f1a80174041f00002a18dcfc004e81d3f00022020994000e0801279000d108016080357b0007bc8086080481900050880540a3b50004208039af0016f4801e5c663000280816ebf0000c0800808085b7000a90800c08748250000588072080309500379c8106229ea800c2083c3f500028c803614a72800420803e1103e5f4804004b144000c080224f00be14808a,
  0x800683303d8c807a080014b039170813e8c8fc4009c08003a9023b8482f208066e3000798800c08003b9356c4080020a7eac003408038050026dc800611d618002a0800ddb00534c8050080076d4d53ac802a04c580004c0801609066828812e087e4a900013480120de058016c039a50013a0808ba30002d48006080912700295080b2083b7d700018c80120801d390b28188008080e9690061b8800a080a745003c9c80360824e83000a68800c0c58e00194080095f08e6b8801011e1e8014005369802ce0801e4f003f9c8134080017f080020b0ade1d000c0800d4f31cc9480100588b4003609a1d0003808001a503830081da080632f0158a4808e08001af129ff080540921d80020b05d38004608008dd134fac804e08023510c6ae0802c080015d0c5758802e080061f00665480203e95f400a83c7ff4008e2f9f40013a977d4c006409f5c8b00000c807e0801b3b004c68804e4bd0440068,
  0x813e1f00028c80040808a35000ad48014080166f01244c80880824313000324819806dc5c0206913228007008a594900001880780550f8000c0802c9f001890809c0800e0900bfb8803617418c000e15f07000724887c4001e0802cad029cf08076623f04000e080009d713ed88030593618010001da4803a419a50000186aa5d00036080562300064c800c080094d001e8c803a0571c80006080037700ba3c80264a46800016080003b080024b1b1add001a0800071074ea080840b5d76f000008802808069b5003a3881460c536a100000480340800a6f0d5b4c8044080050b019264808404dd140340080060d0de234800208000a3092e40805e0be98c002a08033a1002fd0805a080023b08003d701307500020804e850137f880b408009ad066770805808003a90178e0805a0800bcf1453d480486433d400c6080005308001c905703100c8080013d071480828c104298000205ad540004080b9dd00162c803c,
  0x1eacb0035c468a18003c2c6bc00010080127d010fe08044c59a38006408724cd0001b0802a8bacf4000c2cd87c0032040700000a11c37c001e08061cd00063080f81bb0c000b8a0de50015c0811e15000198801408e75350000108006056774000676fdf80108431b1800a001dfe800c27e2e0400282e923c0032080009d080050b01ed910034445c68004a080c18d00706480423dd81000880800061137f40815c0802d1d002d4882f008002772d791880f084f4b8004e086980900020c800624b720002e19431c00200856640046081531d0000d88020080142f039398804c08a2a0004a0b248c01800800ceb00770c814e0e7030003c032bc800c80fd258006a0800e95012984801e080074f03e62880024d9d74001c1f596c000208020c30059388016080101f0089f4821205fd68002a,
  0x46da00030080009d07a580800e0806e8900f7cc802e08001e793b868802a06be4400140252dc007808008ad716a5c807608000fb0143708078877440003c080a289008b38800208018ad073054800c02bd8c00940807f8d0003cc8002080042745ac008010bb5c6000621ac5b40126080f1e7000d108046330d5c004439ae2c001e080066588568081ce080023b080044500a8dd04b00c4207f000004810201a680008e08379d50001bc800814fadc003402db1c007428e3f4000c16033c00ee080013901f470801e6e6c4c00143283b400160800a390fca80801e1122cc000c0d4d9c002a080074500256880540800a4991e09080ce0811f63001d0c80107db55400a208006d9008670801404898801a208009430ef9ac80184f28f4002412698400142c815c0004097014005008032150012148060080230b00aeec8040311fc40366,
  0x800259021c48809208003fd02089c8018080022d07ad5c805a0a6d20002a08199af0002a48004080067f0091d48002466cc000a8114d90005409dafd9000008801601cb54001a0801e2f19c9b8803a0e6afc001a0397c0006a44a5ac005c022cdc0076080047f7a80c8810428a8c004f8080940900353082ee080ca07001a7480160800fd10010088018084a0a70001088024142950000e0805633000e0c80040ce3f4003c080ddbf000b3480063bb098002a0800b2d01a61c806c0800259080026902648500180280740048160af4000608006410dda90801e0800de5037bcc801e080045d080089b003e59006809359800122081d4002a08082b50007f0805e081fd990001ec808487e754002c080051b0092748036028b980024036b60003c08003a10070188022080149f0025748042080518f03a56085d2447ed400460968100078083c9e30000c08024cc2838000c,
  0x434a0048e08215d10002ec802408039ef00101c801e08085a5011b40825c4c6f6800480800209006f18801e063aec006c08001850b02ec80060801349037878801a080e7fb00175c807808de0110000148030086140b00007c80100c945c0078080092345f8048062896000006408000ef015168800c03f7e0001202e224000c276c9c0036080a90700c438801e02c3f4001825818c00021121480022b8fc14007e080b69b000c488014093692d000020801e0801b6518d9948060081490500076c808a0916f0000a08020a101d07c806002d1bc00b0080f7690001cc806608228c5000a90804e080321d01c3f480cc7ae65401e4086971f0001bc83260804dc90024e8806cd2871000f6030f4401180816ae30002c48072080036d01ec90805a0f4b9c000c403a640036080122b0055f8802008018df00df4880300800223080023908da5900161029e40098080a11b0008bc800a,
  0x215e4c0064080102500108c801808000e90101c480240274bc007a080006102aad0802a4eecd4010e080133700bc008028d5c8d000b00f5ab0000601cc0c00d20800f0b008d2080360808b5d0013e4800478291c00420803fad02e3f880200327080040152568001201a31c009cb9dedc000c0800a9320f45480e00800dcd25ce9480b8080069d0166ec8078081427f0002f48048080011b080032b01a965000808084cd0009dc86be08005090122b880180800bb76ddd188074052a2000120bac6400340838a070000fc804a0809ac3000d0080702f99a0001e080253d09eafc801409698cd000014805816347c008c08a471f00003480f608167230005388006080045d7d611c803610002dd00d5108010080071f0400b080aa082418d00006481600800935044d9c80746360a4003c037c64000406bed4009238537000160800d3d7a277c804e0dc128002008005f30043a88034,
  0x72678002a080250701005c80140fa01c0114d899bc004809bf3bb00001480187ed66c002409fde4002a4e372800580803e8100232880020800ce5007a0c806a080118107d0d080ae1c619400243b7a44000c097cd4000e1eebd80040880d58000c92e140002c08038cf03dfa8801e86fc44001c03576c00060808a4f002748802a0802141007314806608321f100013880f20801eef0c8d1c81a208014bd00b0a0830e20eab400220aeb40001a08007c9002ac48022080064107fcc880ce01b82c016602baa000f0b09100009c0800067044c888038ad4ab8004691a13c000e0421700022a2c99c004e08005cb00b1308050080006d1fa5908082174ef400d4caf06400120800679010d60800a0808c890009248036121e60004a1bbd5c007e1ca0f0008a084d8930001e483b85f7d740194,
  0x80183506580080a608011a5051f6c803008006410102548062081a6a1000190801c04ef18001a08004270f8e4c801808021a10041d4801008004c10361ec8044bb3f94002e0803c0d006c9082ca126e94004e847ec001a4080023304f9988372081b03b000d2c805c0801273002e24803008067190057dc804e08081af0006e081420800d0308e1dc80c60807a57001d1080445726a800240ddf000010ca90e00050080091d0503c080481c60d0002a08016d90009d480060430300028080001d5d750080206e63c00076080f18d0005dc804a083b7fd0004c080120c466400521302a8000808007db407b78801c020c100044039f680024804e20004e08005a787f74c808e0800779009cd880b408001af08003a9011c410056080037300b734801c0d37f401145310e400244ee6ac000e08020c500d0f0801e08000a30a09ac8012439af00174084159f000388801ea5b254060a,
  0x800061956a0084dc0f38f8006a080223102dec480080800b6f040214802abf98700052084667f000084809c034644001a35cb0000220a23e4002007fef40076082324b000270801a08002dd08570c800a0e1f480054080037100bfa0808c0800043080004729bbf9000c0c7970002a2a9b840058080012504e00c80260837cbb0002e0800408007090a864880327a2f6c00120800e2f008570801c086319d0000a88122039adc000a0800b89025500801a2dab7400281a103c005001fccc004001fd7c005ada36280084080064900942082e207c4c4025a080eb8500011880fc01a0f000480800ffb0013a080a803ec30003c0800335056d688046096bb4100000c804404e64c0016080217d000be8801a0f3be400040800269028ca4801e08001ebd4e5608062267ba4016c0803db50045fc806e021c88004208c6cc000a0865ad90000f08008,
  0xbacab400300816375000ff4802408061cd01a5b4800c30df54004e08002c566133080b802cf400092081ac2900070c80280800e2f08036480780800f4d00b28c8020579004001608001cf014610803c08072fd0013088026080177b0046dc80840814e09001e2c80284e67bc0062081875700023080ea080021d867ebc83300364fc02340bbaa21000004804c1b7a4c001e14bc200012080011b05fed4804208004cf00aab880682854a801c808277cd000b7880d0080da230005b88008080648d001978803408000e908002b3025681007409e9980052750e7c001e08072cb00dea880300802b970011e8804a0800241019574801c08002a508bf7480180ef034002c080bfe10044b4802408002872a4514800acd0d28005408005e7097500800c0800f470a5e88806c088887f0000308006080019108003fb021bdd00320986ed70000208010043080000808006fb7102d080a63153840108d0277400720800943469c508198,
  0x80173326f4a8800808006850153b8805e08015910057248024080fe090001148050081843f000a9c800c08000f101ad74804e03aba000840801517001a6880120876c8b00007c80ba08000bf02c900804c2081b800083d99a800340801a2f00fa508002ab858400dea06390002805eaa00060080014b080029500ae6100020800b11029254802a080033b008998800a0800301da916c8038971d8c0022080047f25c200800e0808df500ea34802411575c0006380450003408004cd003378801209a4ac00500801ca3035b4c819008035170590c483560802afb063b08849c5eb360007201bf9c0002080143b00cc88800a142314003e0817077000748801208004eb0042a480280800257560d2480080801e95027ee4800c08007c3003304805808003b300804c803608005810066908008080428902d320800c0a709800240f29c0000405b54800200a3628004208e261b0000148040d2af5c01f4,
  0x80089b01f188808c1f02d000ae081548b0014fc81f00802a8b0041ac800c335f7c002a302538000808041150382e8800a080026900dc1480502fde74002a02c63000a808014b1002da0803a604b9c00a4542f24010c080141b03fd2c800208004ff017d3880521d26d4001a08029f309da3080127a27e4002406eaa4004008013930222e480240801ab90008dc80d808019811391c48020509314056e06d05000b61c2d9c003003908c000c08209b700014c806a027df80080132a580084080a421004f1080122428c40046081587100108080060803469003aec802402e02c0012080055d84f1c88060080357b020448806e109f24015a0813627000d98806ea67c8c007208024fb003d8881000800607013b78801215f90c0056080188501244880dc07eb1006181c46400024b369880044080698900079080183af1c0001c,
  0x847a530001bc806e023888001e08004ff0ba8d4802a0738e8001608006d313f9a480420818d6d001818800651c51c0044339e0c004e08000430800151996449009602199400120816403000238800c08971830000a08012a6c3dc006a81a9c8001408000a3080020b019c01003c0a12a8000609c0be300001480b40804a4500e2f4801231b850001808003770bd1c0811418be2801ea0830b6300015c80aa56be700622080062f110fac800c0802b4b0008ac801e0803ffd012a98803c376860003e825bd40010080e8bd00435c802c0801dc5009afc8010080529700087c8024080010f13c13480140e9a94003c1099b4010208194c30001a08016080895100ab0c80260804ce700852880120800611042b6c8012666920000408000bf043a28802021fc6800300803dc1012178803aa1708400081e3b14029a08008a5009bc0807603bbec03320803e570009b0806408003ad0151f88030,
  0x2fd90000602040c001808aeac00186887ac000863059c0058081003f00024c807208030cb0405c0806c325a28027e082512900029c803601b380021030b920000ab6fae400660800133081480803810721000ae0836a9f000224802e08000c15bda788014080008b01b110801808006d91e5900802808006ad004170801e174924009c39a4c400380800e87003c7c800a334cc8003c05f7c0004402570800e8080012501cb7880ea48897c01d609c303d000008800408000250afb608048080044f075750800816b7c00010020be000a20574a4004e3d41c00002080003505eb14800a2b73e8000e08097a5000bd4802257688800180801db3026ad886ae95136c004e424e6000083111b0001808004bd004520803015dd80007808006f7039490801c0801b3700e3b8813208007c918b0c4805a08000e912c5408036,
  0x802b55003688800a62fcdc02d2080100f043c90812433cac8009204649c004ed9bd88014eaf99ec002608069a30073a080520d968c00020801655040e88805408007e100545081aa08470b700011c80060800295080039701d3310016030324003233dbe0025804511000ee080187107b354801e080cd09007f088012084d1f500017480060805dd70007c880722a71ac004208030550843c0803602e9a400fe08005810032f881064f49c400e408006850086dc803803366400d80801df901ac2482ca371b90001601d394001e0800c25903af8802c08001df305b30804c0800727c0bef8801851eb98007e080051b499cec8026080026b014c00801e080159101f15c80cc8eb154018c2a9cdc004608056e7006498809c0801517017c708006173694004806c36c005a08002570d4400800c021d380044080013904ece080120208dc0360081b21700047c80d6,
  0x80015db5f334800c08021f5016454800c1b839c002e0804327007f50802a02538c012608000670a7eb0829401c1b8048808007c3015d58802208094090004d480508a38fc00360775e8000601dfb4007c2910b400420431a0003c8e0ba8000e0dede400300800329019b2c80040979d400180800f95087f9c803c69d98c0020330824000aaf822800fe0801951141c8c80d0081fb7d00078c81aa08804b3000048801a0808ac7002efc8022080035f2aa68080200800053080025105c6c1003408000c50169f8813408003cb095bf080162f97b400aa0800dc9001150808807de20010a08000c1329a64824a080931100034880ea030924002c0801d750dbb74801e350ff0007e08027ef0014e48018080146f003b5c800a1000025553fb0801a0808e8d001844801c81891c00261e5258001208005d100c8cc8028655a94002a0800dff01095080b60802803079f3c804e,
  0x80546d028124809c080175d19c1e48022594708003801e608004008018c100e508803038fb0800a80801e4907edf8805c0800059074c2081ce0800c07002434804608000f13dd6b880600800d8b003b288054080007f05abd08056080127300fe14801044d444000e0354c80064080555b000c60804808000b31df5b080d22c7aa400180805897000414802c17344c0016080079f0051188002080003508bc9c8058080430f004fec80680804a5d000a9480420801e6d001270864e0244540010122c1c00020879b91000070802808257db00012080060802b8d054b94801808029650125048092080337f05e0c0801608000290800119122b2d00367c5d38002405a5a000fc04ba38001a0d35d40016583518001e14e95c001e08000a708000bf914b5100440807c3100c7488022081bc9100036c803208012790a2ce0808208057a10006b48056025a50002e080a70f006abc801208002bd278370801208072ef00038480f8,
  0x80658d000e108026d5593c00520e010000300844ab9000060801408001b708002a100ef4900160806fa300f30c8008043f9c004c455d3c0054080038b008d9c800e0804ea100e8a080f00801a17000b00802a08002cf08003a900a4a50046081177f00102081941b059800ba080050b04cb4c815a231bd0006808012c106d400803607df740280083d09d0001ec80200392ec002808000b308000e304ebc50020192e0c000a080468100d53080480817cdd0007e080360802da900447c803e08014210078c8811808006c512d608827ed6ca8c004017eaac002020fc54004e035f90015a080008305ae94802c0808ec70059e4803c0d1b6c00460812f0100132080200a70e0001223b22c001c08009a9175f5c802c03491c00a60800089080010f0f3a21000e087e44003c0800d7900287c847408044ab000544805e026b6800240e77e0003808009850050f080580801ac9018fc0807a21ecec000c,
  0xd3368c008c0801cb5004484803407715400080800e590048bc801c039c540002080008901e500800483d9d80026082d28900054480880803a6302b6448020284894000a133ff8000c080110b0111f08042080d9d3005bec806032844c00ec080040f103d6c8318095374001e08008230034d885b018bef8000608ab2fb00006c801e0801709000c0080180314100060020910000e08007cd05042c80061048a8004202acec001c0356ac000c029f0400124e3ed00054080c8f9005538801a08372a90000f48078080249b0e96b4802a027bf00012100001172538c800a3956b8000208005e74bafb4803604479800ae08020ed00100c80460800a6f0a13408054080191b000a08823c01ada004962c391c0006080201100265880d208005b308006650038dd00300800371011fdc803208071e1008c8080160808a230022bc80a8080028d010674805a080024b10a0d08030,
  0x80115f1fec90802608035710004c4803a027a5000142ceb6801540278a0001808087a900c4b080060800c9104b54c804808004fd00b4b4801405c83c0054082736d0000ac8078a7acdc028e0800c9d01f28882f80800481111258802c082301b0009d0800a2f5bb4008008013ff0331e4805a080011b013bc880400813f27000c4880300a5ee80042080035f8dac2c802008003a906f78480ac0803bad00059480744a06fc005e031578002608118db001004807292f6c8014e93908400720800305080037300eb39006601c1940008b441cc001c08000c50758dc801e07e97800080800139170eb8800c0988a0021a0801fe116d73c8356507e80001e081b7c700031c801c0800115080011b050eed00140804283000ba4800a08000a306621080180803419052aa0800608025f7000c6c804a1007000018080c14900013080168450940392081c35b000380812606bc14002a080014b067160800a,
  0x8003470148908042080025f034cdc80cc01bb9c00240d60e4004c08006d90917dc851808001e701b3bc80a60803761003888806c0800db74f8cc0802a1aa17400140802875006764802e080001d087438802a08020a1000bc480023880d000ae0802ce100a04c8180596e94001c069b04003c0c00e400b408003c7012444800e01cd00003c47cc18000a080703301a60480141cb58c003609836df0000208052027e34002c177e8c002e4bba18005a080026b08002e302718d002023c00c00c40809faf0001bc80b00815a91001454803008013af04e694806a0807885002ad8801e118cec000208011f5435008800408007450a6b908078080100f383ac080067da654000e0800fd30078e880100824f53000078800c080015d080021d02c161003e0803d0d0047ec801c1e50f4000808fe39b000014803408000df05cebc8012080370702af30804413388800fc185fb002140844887000378803c,
  0xce2d70000898c600001c0643c800660824305000fb48054db69b40042221910000c0860e800382170e8002404a30002b00839e7b000060804208016cf190d6480480800dcd06bbd4802c0802ee700a4cc801809c404000a080018d195b7080360328440066080057701b85880367820f4002008017cb02c2cc80040838f3f0000cc801a0801dd70b6b708534587ff801d40801b3b001f40803c08c8d91000028803608001dfbf1b548036097005d000010802e0812ff50000cc801a080973900302080340332b800b0043078000a081774000c22fbb4000c0c288c000604ac2800728e20840008084166f000244805202de70002408018a701a778801459c5c0002e08115070000fc80540de5340222123fd80060100001f080008b22e4f9002a0614ac002410113c00320828c690002d8801e080468d0022dc802804911c000e,
  0x800cf7799e24803602662800380801d1b0e157880be03d7ac007a080247d00c0288016025fec005a795a9800803b0458005a08110810017e48058c8472c010e080071f05e7b881e8051098033a08000fb02472c808a0800a7f13b2a080440838f4d0002a8800c08007270d420080482d80f00006080298700fe7480960820bc900011880220f0c9c00c208005770066b0822051d6b00020139c30004e080004935f54c8006082ee850000e8800a74ca9c00540801d9f00090c805c088333900011c8046032b0800421946dc000c0891cc004408003d7028424804e0804f7b011b78800a8fc88c00600800ef900117c800e08008ad001f288028080013d0c2ef8801e099418900000c807a0800679037d98814242d374018c0822d6900045c805c082004d0001f480e45b067c0124080011b08001a5028e9d008004d54c0018080047f0078d4845614a098004608027ef0005c4801e,
  0x419dec00a8b59f6c016e65648000100800dd300a1a080360277ec0032036130009c0830e51000418803608000b505713c80100800e5d0116dc80ba072768001e08048f701296c81a60807669000ef083fc08a758009c08021d700fca08036080685700d364803a199ec0006c588ac8004a024544002808041770034ec80301d1294003c08001af0428c4802608002c509422080060800e9b085f1c800455aa9c00420805a950002b8801208049d30028bc80244095e40042080351702746880120add84015208000a308000f10f7c11004e031aa4001008111a300090c804e08000675d2ce8830e0810229000434856202c2980024080569b000b70801a0802ff50054a480107fc07400188391b400ba082528500007880020fe41c0024035ce400360f6ee00012a50794005e08005bf11c5808054080166901177880240a5bd0004a08003c700955c80ac,
  0x4d17b00062082d91900007c803008001b70263cc80163a7ee0001a080151f2f4f1c80de08014451669d0803a08ce5c002c080646701226c80600800e9502e5d4809a13dbb0031e24edfc00020801a2306ea108034052e4804be54ad2c0150084b70700034c8010aaf154001e12e4900002081a1470000bc8052080aee500ab488018085128004a0245fc009c0802c0900728c80340806719004f7480080e3b04002a1e1ae0001c0813e8b000408800c08061c90002d0800808010e74947808084080059f11645880940801f4b05d69080c808082930002c0822008000671c4280806cdced08002c0801af31cc6d0802401d858001208001f7060a9c805a0488300028080004f08000e305c0a1042e080118d02fc3c800408006b904c524808456e94400080801b7f005e1c803086d3640054080038f016d848024081e55900079480ca0800599dd0280808a08007bb05ed94800c062f6400d4,
  0x80049305aa0c807e01a450025008032ed009b70809e0d66dc001208005b30a6fd0801039aa10002c0800cf11edaa8800a08000e5080045d027d8d005002039c00900807f310004b480dc080035509b274807e0a2750005c086ba110000c881da0320d400107e7944000c080675100fb4c80740802ab902e6f48040081f83b0008dc80420837c5b0000c080f201d16400ae080011b080094d00e201005a080d50d00013c801010593c00120792d80006080055184c4a4802408001eb07ef548030239ab4002004ff24000a05a000003008000ad080015d0283e1014a080c59f0072e4805c0861fb1000244804608026650012488098d644b80042083598300004c802886579400c808000bf13e2a4806018db2c04ba2f5200003646263c00c0080a351004efc80ae0acae800ce080376100445c80128cfab8001608001b10800565008a85005a081a9ab000f7880140806caf002d508022d2b67c001e,
  0x1ba8c008608017e10e98a8805e0800cf101c134803c05169c00440806e030150f480040835d8f0001d4806808003e58f4c94816c45b7fc00b60805125001a0080ba2595f4002808010b116c1dc800c080356501e63c81d408004c791dbec805c731b54002438dc1c00060959b000360efb6c00480800ad9005d5c802a0b56a000a20800fa100322c804e056bc0002ea06bfc00188e034400120642300098421e20039a081ab9f0000fc80500800f2503b71c8012270ae80052080076d04fe24803c5d71c4005008052730236ec803c0802fdb00ce6c80100831d770000b4803202d550003a0380c4009c01eabc01c20801b3701d280809608008e901d19c80142cfb040094080219501038c80d8082bf1f0002dc8084080136700830481400801813000974801208002690d73c880220643a4007a0800647045b9080960703ac002408017230614a48018,
  0x335d4002e08069e501e930801a080029594b8fc80be6b316000080800581180e90800c08001bb452bd8803a0802f0503dd04804408001c1265e44802a8bd6180076080137b004d94803008003370058a4802a08001eb03cca8800204312c006076446400161c3f68006c26b200003c109ae8005603e8fc015c080510d005584801c080004f0800185342985401808003c70206948012065b3800ba081234005a08046c7005970804232343c01ee07565003a6080085d1dd9fc80d43f6fd4012c080e4470003f4800a3e65500024080004f08000e5523fc9008c0864db9000230801ebb225400040800a57001b54802410424400800802b6f0c30ac816005f58c008a1c2630006e2ed674005e0802867006a38801e1d5a9400440800b23013e5c800408000d30188c480746356b4005a080013900b63080c6094316d00002c8036037f18023808003a90552a88252,
  0x129cd00022412f14005a080045d94c5d8809c080018d14e3208038080001d0800449294d1100120ecc2c00060800ae7003880802e08005db0e1bac81d4080af090014f485a620fe500014047dc80018080229f0312e8801c080224b000960802c08000ef01ee98806c0805281015250804808043930129208028080cb03001050806c0800511009288808c0889c53000020812402fc28009c02c2e0003208003a9d1b744802808001750167c4c00e080018d080025701ff1100060800623003cdc8016093b58003205197c002e080115f00a18880240800eb101f4d080146742b8001e102e84001e02e75000b80ab00000380a568b500001080b408002d700597884b602a9040052180001f1da6d883e00803aeb002d8880040c2cd0004a48c6bc001c03528c005c09ba1f900001c800a0800e173a1b688012080f7630001a48018099b9400320800d81008600802208877cf0000e480240a7b2c0044,
  0x6618e000e80827ae1000090805a081172f0013d483120359e8000212a37c00ac0804fcf00b634805034b4640006b9e2b0003408000470800287056ec9000e080059533238c802808001b17b16d4805008013191de34c801e08a236500008080220800ce51459bc8018a50cfc001a0803cc7000cc880102647c800f8536b5804ae02484c01b09daff4001a038c7800460800b1b050bd4803e08000251404b0c05a14a0dc00467fd55000902d6f3000740590d80234136ea00022080013708001bb11d0850018d92a1400020801f4b050678801c127650003e0804bbb00428c80a87601fc00a81d5d6c00be081d13d0009d881ca080383500940480f00800b8d00145c80520684c0000208003730126448060864134000a07a6b800a40808b070005e080d00ec40001b808019a905eb5080460800d81014eec80540800745933b94805a66ec58002c,
  0x810c7900016884043fbea000240481d8006c1f858000120800977003f3480162cc0d0007e58a814002008011a50045c4801809ab0db00001c800ab798d000740853689000118814e0805957005d3c81be0801a7d01fc7080120808f450124cc803608064c10003a0802e09300c002c2e966c00460804919000ba0800608024af019ac48078080c133000eac80c0b145540030024654005a279f9000140800e710a92888028080161b0da808802c080370300238080c00800139227b008360470b4000780807cf70020f08016035cdc008a080017f025ef0804a6bd34c01b62525b0000a080193100989480ae0800d8d0437a0809277f894029250be4800240800f0b00efd08014080c325002bb88054081a07b000f40801008001a500e460803c0802aeb041bc8802404ede0000e080b9dd006ea480040821125000b4c805408004a3004aac801e081dacb0005b88024080044501c4708098,
  0x8206470003a880060c833400320811ba5000b188064080037100555080680cf4a000220c10bc00aa10aff8000c09a79000660d0654004637c63800324f5f640106081ce1900010883ce080166909a3648072026cf801cc1c8570001e0801d0903d494802401bc3c00200acb5c02b20800de5002e18802a3beb2c00240e0dd40078080092501289c800612c250004008020ed000ab0802a080006108003b30267b5004e081ddeb0002a0801e674a3c001a08019fd18bbf0802808032d10071a080120809a7f007a34801a37bdb8002e0800199080035901e4bd007e06a59000961e8994004808683db000174801a02d10000521b42fc012c080015108004ff02376d0048178524013208020e309e8508240080384b00063080503aef10001c5c89680002046c7c0006080059502ea188012091cd7900001c8064080110b005c648050080028110cc9481ba,
  0x7e40c000d84cd0b0003006e0b0002e081781900048c8258034af40038080028308002d700a385000a080f2b9000960800808021b30733f0801812d4600012556dec00a81896d4000c346f3400280854dbb0001a4800cc8b404003e08003f12566d08036222f44037e05021803ae9e6e3c001c43a934003e032c48003c08009350b1a008006086c46d0000dc801c080011900f81c802a20c718003208046c904197480280646a4000c08015370200648038080a9fd00046c802ec754b00068081ebe70001008022088710d000024801e080010709e28080605052c0000c6e8ea80168884b68000e0800a6f5a1ffc8054c39124011e07141803b6200000b1d4f8c8376080013d49368080ae75ae0c00440801f670008548046080048b00633080480800133080025700e281008c080018d1a8dd8803008096a9007bf8802407f84000463fe0f40006,
  0x8034c90072c4800ca42604000a9588d800440860b00022080017b0c783c8056080005359d800806403e8c8000e108bfc00046a18a400fc4a09ac00301100ac002c8748140048080040706f4f480c40800a810128f480140baa54015c0ae0dc01cc0f710402f00808261000eec8144081e62b00055c80360c950001b0080007f080017f07a9e100661a8dfc00345e500c000608001fd08006c500e2e1001e083533300021c8054260de40024080005908000ad05de1d0054080d169000174805408ebab7000024804a76c21000be08026f50018848012080017508001cd035bb100182a8e8000420800b9b00e9ac80180222e4003208f7f8007201e74c02f29422a001982cd3f000140801bd7000b1882200324a800e4080028d0105c08150081bc9b00042080420802b4b05c22c800e208100001008026830040e0802c48c6580006069574001e,
  0x80662900094880600334c80050c3fc0802208aa218000e26cdbc00340801bc50d00d4800e0800dab02ac088018184bf8006408000a301af10806604b8ac002c060e84002233fee800020597a400225bb840004262b9d4006c081739b00045c80020802273003f20804808006ad08afd0803a6ebe3c003205a20800160805cd702a50481dc1a4b8401b40800a49031dc481e85e3e7400480806f7d00b54c802e08008f90357f0802a08017b3044364801e0800e8f001920801a08343b7000194803c0803be100040c802208344f3000450800608220670006b4801a080161300403080044749a8003c020010002c0801fb50cf03880be08001af27b10c81980896b2900003c82ba0808be1001f48804808009eb0033b8816c0232b001dc021c28003a080033d15c3248140080d0ff001904800a0ddf70003806fee00022083ffdf0000e48048080052903843c8014,
  0x8000bf08001b1013e5900300801c2b0057f8804053e6c80074ac53500034099ae6900001880c6080090702ddd48008080089b1b293c800604198000400800cf1004200801a316c84000a08240650000a8802c069b2000a22e06e4000a08009d90697f88008030e7800183aa00800300800059080028303aef9000408018c704596080540882d80074080203300671082c2080074501719c807a080042d0083a8817408001372618f080c42cafd8003e08030df0008bc80302ea554003008093d7003bfc83ca0805e450008888068087fe3500006880a6d18b24000e08594b500016080340813f0d0004988006080058f16775480780801b6502ccf480020815b47000728803a24390c00080bcad3b000004802810e1740024073164001808002c50252e4800c031ac40014030fd400a808003fb1b75bc806a080035902ae28817c10aa1002042ad5c80064080007f08001914137010134037e080178,
  0x8024050dd7d8820c08078350008f081b4139ab8005c080b100016132924002620d208006c0800191303940805a080570b00214c819c0800e5700a6a4802a080049300c900806c080009d080042d0351d9001e0800e2f0109148036080019902d48080e00800f25005cc080a6352e6c002c0a529c002808e07400900815ae7000eac8044081fa350002bc80180803d370581b48024080008308000d30445fd00b8082644d0007148102080010f06298880c808094690076d88118b4c9d8047a080010f065bd480600be8b4002401a43c0026080033701ba9080482e6120000a36e73c006e08022e5001630802a18b4f400280882c910000248078030a2c003e09a1acf00002080d2094c77100002c80420800029080004f4967190018082e1770000f880280809acf0001f880c20801c1300299c8024080c81d0001c481c608005ad07afa080b40800b89017f5880b0056b28009c3945e001cc0585480444083db3b0001808014,
  0x30d8400485f480c003a09ed801000018800c0815e9f0003f0802c08000ef0ff5a8804008040b702b42880f808067cd0183f88012088b43300013c8066080097100192880a0080b6e3000e88820a02e44c00f008001cf00b3f48002080029302b42080108de280005c10c4680012080429700071c80040800f950051fc80503180f4001808559a500004480480800a49ad93b4808a080ef9300389880900822e170001888034080025f00c660809e0c7774007e4ebaf80034080cde7005a0080bc0887845000058810008021350013c8834806bec800240ebd70000e0497e40030442ffc00b2080268f0011d0804e15305400140808b09000314809c080188f0bdd6480541132cc002a08004431dee58800c498ec0006408005f3003768808a13d45400022c6a20001e0c497c100000481ae080031d130068800208166a50026748054080038f0130e4806410c1dc008c080429d000a4c80fa,
  0x2a88dc009a77b3500444080275f011c88815625967400de080048185c3e080180ab210008c1ce398000c08c3c000300801b410013a0802e08045a3000ad4806201ebc00048021170001801a98000820eb584006e08005110261e0800c08122e7000758803c0801d5d00bd1080a2343dbc004c08367550004d48002080023b1c45d080220be3a400084a1e84003a08176d7000168803209b9ec0004080d537001dac80620800ddb0442488016c9c384000e02d290007801be00038a080486d00059c8012861248003c08360610002f081d408007eb0971f88028528e88000c0800b2d0a8b40801a080348b0023ec801608002ef6f95a08050081b9c50008c080f408001cf080022d0afbd90330080049d5e21f8801408002dd0099708016095d8a10000248006080042701a3b8804208007db09a97480361a3d18007a080240b000974800a08121b10001e0803c08021b311a468803e,
  0x46059c00560867517000118807002e63803861f8a0c00364d7980001808009590e0f5080700805fb3018870801a0802beb0280dc80120805d670055e8800c080005902bc008012080e005004dec800c128644001c06fa5c015e080015b080028106b091007e0810e89002854822e2141f800b2080c81100030c80140809da90004c48004080fbb100123c800e0802867013cd88082125ff400a40432f400f60807705002c308004b985a800060812be3002b74803e0800be91103008052080153d1344b480608326d4002aca6bd8004e080aa5d00060c84580802813001b448156417dd001140801cb510eb08800a080d4930030b4802a08001a502db4080180806c730008108036080158f007944801a13dd70003cb837c8006c0463a000160bb9d4003010e8dc00800810e6500161c800a02df00002661ce640034080102b006504804ed664d00156081a4c100021c80e0,
  0x8000d302fa54800c097bcc0038081b13300008c800a0800acf07f35080680614c0006408006bb025e4880d20802ce300384c80244ea6ec00120800e3b009fa882fc08023dd038750803409b0523000018800e0800b8900694c800c68527c0036080085980bd98802e0800abd51dd9480180801d350ec97c808a08008e901b07880440857947000140803608005e7002df4803c2ef744001e082905d000160808202d39c00e40800c73001c2c804e474f780098759ae8002a080132d00120480786cd86400400ca7ac025404b83c020e080002b08000d309ab010014080236b0387988030082f0ed00009880180b3cc801240800bcb008a0081da021ce401500800493016d0480141b707c001c18654c001a08b4d4900003880103d5cd8000e0802cb30040cc80186149240016080064d07608081460803f8b006ff4804e080142f086b48802a0a1e4af00001480280c8604000c02802c000c,
  0x800a490fa230802039b5d0000608030a900a2ec808e080008327dff8c04408000a3067100802208000c70800199030c2506f208008f9354698801e0802eb7003944805a4266e800280800f950027d88002080024100d6cc800c349ccc001e08009430c7cc0801c08004490040c8800231df3c000608006d30066f8800aa4ed04000e08252b9000158806a0800ae5063e34800e08015b50027b8801006439800861f2544003c19c46c002491ee0c0192080125f083048804c081c6ed0001b0800608014bd007c8c809e62f798002e080b2130012cc8066080017b0666c0802a0800779002a84803c03d95c00062ae0880018080030151b5988026080cf550008d48058735c240056050a7000760800bc3007644804e6fa158007808252df000438802a096e93b00000c818651d3c800aa08a97410000d483e413c58c00060e68d000421e47cc00365a502000220a04a5b00000c8018,
  0x8019970059f0802820b380007e9ec24401f842e9040008893f9c00960825bdf00014881ea47dc0c0060080089b0022bc82820201c0000808008ad01dcf0801e43a4ec00460816897000df8803e0cf97c001608001f308002330750c1000210bf2c00065423b0001808017bf20d800801004cfe0005c376ca8005a18785c001e0a6aa9f0000088034080009d08003350c5071001a13fe34001808038e10096ec804c0810e1f000744804a0816e7100254080220804021001c14801a1081b800180805fa100290880700800679005d48813a08015c1272864861e08091030038188022da3ebc006e08003f101e178802277b7ac005a080352d009cf08032077f44004228de48001008059800b6038fd40064654fe4010208297190004b08054264318005a080029504e0e480380927fed0000148022404e200018080605f00153080148ec04800ac,
  0x89c75b00001c801e045418001008827630000d880320803139000784803a0800061080038f11b80100440859d0b0002f8801cd4bec0000604050c00f08ab70c0092080017b05285080460800503840c2480080803a790005e48016080101f001068809008007cd0607f8808a113b5c01ca0800a97054e2081a22dfbdc000608074e70009f0801e086b4a7000144804408244210000ac80240800d8b12cb9c80163aefa80054080548f006870801801c8c001925f571c002c4cadac004c080001d080002b1200fd00a808095cf00027c800e08f540016e0c20cc009021518c00460fe5c800c605166c0116a14f80010ecaaa5c002a54a33002e208004253a49fc809008000710aa044803cac74c400ca022fe00006080006105265c800ca65da4003055224c00786b6a84004a02e77800f00923c8001c08000c5022500806c08002cf0260e8802c,
  0x166c200006080028d00648c80a408009ef0156f48060081d0b7000d34800a080006710de988030080366b002898802005e7180034529cb00012080067f00d2b4800c08050c902b9ec80380800fb30024dc804c4acc1c00d20530580012080011901af94803018cfcc009e08018ad020e2880cc17609002b80802a6d01e1008252080801d00041c81b64e2e10002808000a7285d20802a0800923007854800608002f900c540801803bdf0000c13cde800960801da7001c8c801a0a0ca8004e7b529c000ac231d8001e40377c007a0800ed502429880220816e830000e4804208002a500e1f0800e0800d4f03efec8028115dc4001a08039e50021708012088056d000074809a08154d3002d188060080028d006318806e046b8c00549d06f4005a0800029080020b16a501000a356fdc000c095a0c007e2409780036035004002408002dd1cd70c801e080091d008fe880da,
  0x807f31001dac8068087fe1100002c801608004c713bf3080300800043291c3080841b7f6800300800269069a688012619464000e75cc08004613b66c00f6080012550361080e007c0f0004c08032b7007b48815e0800259080025f029c0d008408033670004cc8514a4cd6c013e081fb3d0015908096149664004a1343300030568f7000120848bb7000154801c0540cc002c081180d00398c80060801849246190800a0800f5b005ebc804a50ffd80012080264b002d6480dc08000f1533d248030080e243000c0c800e6ba470008e08052c900060c800608099bf0008e88018065d18011408102ad000870806c0727c800c8114cc800040800851131400804408004ff097838800c831aa0009c08af4db0000b881bc08000651df870809608003d100d31c822809243403640abfb401203eb14c004a08044510008f8803608028df002cb4804808031c700143c803a081127f0006488024,
  0x800f6b00cf3080304488f0005a18d3440050080b1d300254c8028946fbc003ea5613000460b2d04006e0888613000028804e1a6b9c00cc08026290359b480d81f89ec026408562b7000064837c08025970014c4807a08011ef1098d080c40800a81034a58805a5a1a04006c74c094001408008210031948022499590001408040f7000cc8804c0800d3d001a1080142c307800720800b89002d4c800a206af000b6083809900021480540800125080071301865d004610c7d0007e08005fb9ea6548044080017b030d3480461c80000020080e84f000440807c08010af17a888806e08000e51a43ec809c705a040126080d6850002d8807c080eacb000b10800608027c50a6c7480860dfbc803a8b5a578008408006f11130008028080059301905080901de770001808000e94a69a08038080782b0004d0815c08006df006a4880d00825939000168801e4aee6c00320800e090011f88076,
  0x1f59c00da08003f100b1d0810e53032c043002af2400260d973800b20809e23009c9c803e0804511001ce880340a88a0004e08000290800397079a05003e3aa978008208017e103b67c8032080115f001660801e0800419080051b0042dd002871f10c002066d444002e0800ed1009948802a08129dd000a5c803e0800683002a28801c0805ea50012f0803e0803b21020efc805e080063d006cd8804a0719cc007808037f7001fdc80a864e31c002208002f500dda0800ea16c3c0034244dac001e08007e1014820802a0807879001ddc803008000e50bc8a48180083ae970005f4874c08631e700007c800a0802653083e80804208006ad2e1e8c802c0b57e4001c0800bc371109c8012477eb800385a89c8008a4901e4001c0801f910053ac802c0f2fcc00180bb8c400600e3aac009401e024004208000b5080023b1237f9001a0803ea1000fc4801208578830000408010080036d00e7608048,
  0x922d28002c080534b00421080480806317000b20806c111a58001e083a55f0000c4802a11f9d8000a0950a7f000024804208004cf16f2608068020db00022081b09d0000848018080222100078c8044080070976869481806a5fd4022207c15003ba0800647115b1c804e0800125415f40806c276c58002208044d7049a7c801e7dc38800420800191011f1c8014080260f000794805e912000003c080236300f1c88050238ee8004201fb1c0004080047f00b2a48038cee6540066228320009608036d10052f4808887b8bc000608438c10001c8800612026400300801d1b003e348032d075d8000408000472f160080120a1cac00840821ad50001448002512150004e08174e500160c81ea08001d3366a20802a08049190252fc803615ab60000633dc7400a80802e8500f4bc803808013570273ac8016028de8000c0801d95156db0802036f1700076,
  0x22ebc8063008001d3201b488010080061127c498801a08005ad007edc80400800223015534800c1b74ac002a33ece8004e080044302ad8c80020632a8006a0286bc0002080732b006c20801606e7b4007a13d180001c0803bd7027f18803208005f3003c448070080836f0079bc80140a4134002e080016101338080120b0d6c004a4832480034146a600044080399500074880840800295008f308022506a0c001e080047f2680b0804a0800e7d2c448482040e174c049c524f4c002c259de4006608021b3068c98801c0800f5b005b20801208000fb01faf4808a08061cd013ae880567dd964005e0f0180013808ff700138503a6001fe08f5a4000201cc60001010002810b4780804a080247d02599c80420801faf0021e88022080acbd0044dc8032080159701864080060800c730021ac803008004ff06a6cc802208005d50064b0801408007e101ea488010,
  0xa7b9cb00000880900818239000178804204f9cc03ae0800d0301650880c67c1b1c00840fa564000445ba54004208095b9008598801204089c005a21003000540800a1f2cfbf880300803ba7002238803c04989000960aa49c0008082f7c002e01f4e800380800e3b009268802237419c009008007ed11130c8006080eccf000198808c08026cb00f0408010024ea0000202e42c004e17e58000340801039018be8806277f3e4000a080babf0047408048080066500b9708006083325900048c8006080016110e288809cc54ea000b40215e8000c08006fd446760802a3c19740044252f4400100872fad000054800c12f17400545d39cc020c086706300004c800617900000065b6cc400a803706c002a0800047037ff08016041cc4004808004cf28cd048006080b2c7003228805c569570003a29b38c0152,
  0x8007f73b77cc80040800d0300746480360802b6f059bf880420808e1f000abc805a0cd0b000a208000530371f48032080011b072a88804e08000e350f63c8006135460005a09827c002408000c527c6bc80b20810f0d000300803208023ef00154c80540456040010080681100849c8002061c100034082f9e30003a8801208069650004ec800e35c3f80004080009708000ad063c610726d6926c002008006df01912c80340800e594a99348002081713100051880180ff74800780de068007008001a3009b28800e08013f30f7e648024028fb4008e0801813019f08801a235f0c0028521e7400200bd164002808001b70104dc802023407c002453018c000c5a959c0048087a1cd000094801008055f300078c80480a6a7c00480edcfc003001b06c004a08082bd0049108010051090017a045054007831ca34005c080006708007e1025c25017208001eb0f95108224,
  0x94f75900001c804c0804b1f015dd480f811be340012080121d00aaf081200804db10004d0800a0817ae50005c4807a051bf80040084056d0000a8800608b19bb00003c8018080594500a8e4807e0856b001f208151130004bc812808059f5007afc8448ccb76c0026080033700a040805a080014b20cf5480240c6544001e0801741180bd88010080073715e028802a02dc84003c08090c1001704801aa5518800a208019cf04e8a480461e19c8011a2a9a8c002608e97df00002880162d162c0024085bb01000084804a0800d851a1ef08042080211300164c806a050b08000e0b92f35000004800a081b9b90001c8803808003e501464880040800bcb00b37080140ab0f51000008804008a0e3500001880625edb840070231774002008015cd094d0c80400803c7100093c8042080332f000a80854c039fa8016a26d164004608017091cef78803c08006df0da490807408003f501878881d8031038000e,
  0x8110bd002b40819c08018e5068538800c139ef00030080296f0011d080120804adb00e2ec802c01aecc001208007f732b09080b2097704007e081db15000270801208026cb0009548020080071317ce3480305347840010080d4a5000ad480c0086c6df00003c806810c9b400ba082b6800160800c5f1277f4802a0276a800a402336000180801f1b044f50803c080883d001268812c02f1e000fa05520c00c808df1d100007480a80800a31008264801e1252f000546557d800940801bbf07c5c0822e1ad45c00a208000290626a0802608003370afce480461018c8001e08001cf095c7c80260800ec30040c080ac0821be1000ca883aa1e958c0016056fb800840843c2b0000608014c1bff800340916323000030800e08000ad11ac7c800a08002ab00f6608038becc90007c0801c450ae5b880a408078d3001610806a080013711d1748032080417b0007e880040808405011550801a,
  0xb90d00048080011908005d5011d01000c0800a5700538880480800e59049518803c08048b90098a080601946a00050080010f080015b10a6810016080002b0800125072805011012c8140076bc9718005c0b2150003008030d70217308028080103f0095a0800c080a0df00181880720f95ac001a0802c870024d0800408051a7007cc880180801af308f628809205d34400c40805cc900177c813a5c595800480202d802b07a65f80138080028d1f8ee8801e058c8c003e0800a670074c0802a3b65ac002408075b500053c80360806cb301509881360800a63257ebc801208002ab02fbf88014080021d098d80800caac1080012086ceed00002c806a0878c1d000030808608005950114dc803c6e6fec00b2080006d08000970bb789404e08109d5004734811408305fb00075c804a0800823004e50808237f7dc001a080038f0f4a9881000800de5002d78811c17b040002e0817ed900189c833e029798001e05763401b6,
  0x8019a300480c8006ae69d80026222434000408001cf0c855c800258a8c0001008004bd9052e0801423c0a802447d7210002a01fc14000208406bd00003880469fbbec00fe08010730048b080040825f930002e8805a07fc2c00380420c4001608093dd00e6288026a4eef4006408ca86100008480486f3dbc003e08046e5004748804e25e28400ac0800c070c567c81ac0800d8d00256c808e080141b0300308330080068305f6d080069037d4002c08003a100a8ec80360804165031d00803a080239505dda480da080a63d000278803c167c2001181376700042080b01500c5c4803c095021500000c804408007c3596bdc80340a5451f00000c8024080dc6f000ce48008080504501fd3c804808028c10557bc800c1cdb54005a0fb5d00318083e9d50002e0802e02565c003608000f1014cb88092082e1ef000244805407c4e403f6080120d375b208010723fc00018,
  0x805cd1019cf88068bdd44800d008146a5002dd8805c08007b5026ff0816ca11e8800fea4b7ec01980804b590003d480220801025009e588060a58d18002c09615690000108028080008b08000c70f150102402c628001220806e890003348034080058101704c80442a4c0c00220804c79006558802408000111e21c0802a08ac0eb00002480140809d27000ed48060073c7c01140521cc0064a0f32c015e0801da701190881481754e800b00441f800520800fa319af64826c080001f08dbe480180bc04250000048012a9c0a8001e53888c0028097c74009c021d5c00c23658f00228037a800006a32884003a0800dd5039c00803e08017c9001e8c804e08001510325a880180800977002398803a11637c000c0800dab008a6c800608044510073e0800c0800373176448808a3eed7c01100800823002b0c80ae08000b5692d9885502126e8000e081a0e7000194804c,
  0x68a3c001a080020b03f1d0816cc6a78804588690c8000408005819896a080060800aab769d7c809e0817851000128823a08016f714886481f62392080006081607f000564807a0832d7d000098800c0801c4f010ee080060849cd900026c801e062ae80058080747b0006d8800208aafc00520802e7f004080807eac7ff400183501cc004e0802851003f4880140800e27501b30801e33737c0064080013d08001b1041fdd0002094dc8008a9c467c009a03834000543198a80078080524b01ca288158100b98026a16858c023e28e9d800080808365001ca880640806ceb01c7d080440800067024068803a09669c003c08009550116c48090246f2401f44af374010208011a107bd908016d325940032129d40000a0363240030084ff1300021c806c06eb74002008006bb487024800a1456e000680e2b10000608001010bc9bc8136,
  0x4a4914003a081a22d0000a880bc08010210409c08082081609f001284801465eb2c000a07e900001e080139d06462c8026082d7870004a8801e0c2f2ad0000048006081a11d000a30805e52fdc4006e53dae8009a08023b100de8480d408034bb017e0c80b8096b09700000c803c08001eb23054480240800647008cc48068af9144001808d314015c0dfc6402640802b7b002dbc806c4ab94c0036621338000a08004d5005b8c801208000b508002ef043891006c080004f080029314b9c900c0080010d86c35880841bb5b000780822cd90000c080246f41b8003e837884016e080325d02c7208060bde56001120721740060032304005470fd940042061d100080091b70001c04c7e8003c0800053033360807a08139150000c480760803c17017340802a132c9c003eda8370004c080026b00cbe8803202f7c400760803c53000f48800c0807255002fd08066,
  0xf547c00460b6f8800aa079ebc000c462a1c00184f0e740012080013700e0a88064080390100f5d0803c080063d1fe1388008088a68006c01a5f00034c1ad18002a0838e6d0005c48020080a1c30001ac801e08001510688d88004038430007a13728400660800aed00ca10802e080080f04b75c87a00804e19009fc480a233d6d000766bb32c000c5a417c0042083be9f0003a8806808008bf064e08801008010bb000f18808c08081890016c0800402aca800421da9240038080241900b45c805808174a10011348014b9500c003a0800a6100d368800e0a8d0c001008332a10001a4801464e13c0016075d68003817691800420813019001c94803a4b6600006614cdfc00ce0800883088018814ab32f7c04420808003005280811a0801ad7000aa4803e232510005802d660003c037248002408002c50103e0801a,
  0x801d7d0082b0800c0b2bd800846d6e900026080975d0005b480360802e9d00078881c0a38768026408a90cf0000308038028fa0003008130270002c08010080031318ae60806808000b3014170800a01c7040002022448001c087732300018080a4080481d0289e880300800ceb71d2488078ad8d380052080467b0034a480b60802e01079c28847e080f66700377480186bda44003c04889400500b8a73f00000480220250b0000804c7c00048260210000c080bfa10060c8800408000c5026cd080140802897054e78808801d508001208006d90523a4800c41835c008008004c705618c8016080071f0035d0800e082550700055c802a0800fe9001180800a046e24004e0cb670002c0779f8000a1d1594004408001b102d8fc81021232c800c414f0700342081190500044481d0088593d00002c80705b3e6c016e0800119c3c990800e186c7c0018,
  0x385d000340882bc1000048806e08008ad00a3f4801006fedc00020808023002e78801605639401b857b54c013e0801f0f0bdaf08028108120000c1ced3801440800b8d0ee080802a442d340002363e080064080403f000420814c0803bc3002c98801e080013900eb0c803a08001d300bf58800c080002b080004323d90100380808c5d00023080220814563000504804a553be80010175158001a080445103b3e4803c080bde3000a64809a0801c1305b038800e020f14005206d998000cad3b20002418000111f76e8806008174a9000ee8801a844a54006c0802cb70a2d7c80e8080020902d5dc80a21c510801ce68285401d008000b502bf6482a459df0c00ae76eb58002c08cd93f0000808048080159103b0908006361b7c0004080043f005cf4802408000c177b71c808c0252c4004e08bae00024080f31900029880240d223000843205e8004c,
  0x711cd8000e08019310f572c802a080755f000388801206ddec004c0809c7f0001ec801a94fad8004c0813ecb001860801830441000ba080135d01145480140691040112080161b016ef0801a080091d013574800c087309300004c806a0804e8b0006f0803c080045d164e08800e080026908002b300ae05000612aa500004080072712a3f880c8080592100f14882fa0800c83002494804002b404000c0606e400120800dff2ea5f880181bf6a8004e08200b10013ec80200800373080063d0043ad006c0808a23000334810e69cd7800ea08883b700002c82c4092f740070080006d0800083af12ed001a18bf7800ac0800f6b03a620801e8d158400c00800f0d14a3248018080fc4001e080041b0d477880060801459005a54802406bea4002a080011b08001b10c249100600800c7302a270802c038708006603ecfc0010081fd6b00102c816808001d31b0d14800e5e95e000a8080079f0051d0804808001a30847008288,
  0x80078b024690801a080df99001f7c800a03b718009e081686d002c3c8006080061f0297e0803c080023b3104a8804c081a663001d10808c080035f080044500462900b861def8004214ed1c004a080387d0246508562081978300195c803008d78e100003c8014080031300a1cc80f408004c700570c804a278db800903612c801ae0800137080016111d09d004208004a92659688014080a9a30003408070072f60003c5f9cb800141b4540003c0309080012085211d000074802a08001af0c2bf08082080017f03fcb4808c0b3a74001c06a2cc002a0801ec50614b8800e2ef804001005364c005a0800dfd0350e880140805fd5002d50804e0802e07001fb48016123108004a080ee73003e14806a08001bb08002ab0212a100020800ad9003e0c80e4080025f0800653007545001608005d5004878803201a54c002802ae3400f80800c6118b35c801c0801e6d0049bc812e019e1001ba176dcc04d0080720700182c8022,
  0x80033b0ba474806e0581680036083513500028c80ee080004308001150618f100ae080a6930001ec819e0424f80020080a9b1000b6880460800a850133bc819e03f81000f6080004903170483208227240012083a38d00016080400a27e0000823479000040800abd00fe588054080561500d1a080b40801ce101cff8802024a3d80070259cc800140800185ac4330804808000971410a0804026e0e000144db528005a01e9d4000c080258d003fd4804e0801faf0122908004080444b001ed88056080069d58b284801e0801feb0008e080100854400158080102b0021b0834c12ee9800141919b0007006da700026080039719e31480581962fc00cc080110b123ccc836208183f5001a18801808001df014a98801c050010003c0522a8001a034b64008e080260f00b56880da4e3f14000a08000e901d1608018cd6a7000084ceaa0001808040db00383080a0,
  0x800bfb053970804a07f654001e0806f9b001e20804208041b701139c80720c563801a208107d100012c8528080812f000654803001f92c0024b1018c004a08071fb0003f880b808502bb000048803205f2f40024d4776c001e080029301e470802a51e104003a723c1800066028bc0026080b5670030508024069ff80034080002508001f31ee10100a20803ba50176dc806e0800a49b91520806608e925d000044801c3b52240020124f4c00245fb75c0028098a6c008c33edd402560800af1212f40825808000b30df470846a054dfc000608116510002b08010080017f1012b08030094d15500003080140810f69000c68809a0803aa9035904800208001013c72d0800a080011b027744801208052270005e880562f2ce40096040fc000362a57ac00be093dae5000018801e13bf84000c56b9bc004401a36c002a3abec80094081736f0001808006,
  0x1f78a400a2084b7c90000308060129bd0001808002e3da0f4080420323f400861499f0009c3ad82802340809f91000610800a080475100045c8038072d4c001808003b901535c826a0801777030db8802208018ad003dec8024b68dac000e087c8cd000020806a143cdc001e0803c710013b080363ae4d400860801835000c28835408004250ade30801c08003b9123af880780838a19000558800208000490aa97480301f16a40052025800000c1934b8002a080082301989c804a080062b00830080521160ac007a0801b47003448800a03c354006c1ed23c004a080067f007bc882f49a420000f4a982580012080115901716c816a20942000368dcd94005420ca64002e081ebe100033080603f0c300014080071f154ad881b41199a0008c080941300b428809a36cc6c003696c76800180800463007b188006080729b0004a4801e,
  0x8eee4003c7361640038080ac7f00cb848052080015b00c4388014036ad000060d766c0048080021da25e5480ac08022a3003b048006aa4b100084027a38005008001c90200088052d4be3c002601db7800ca0a5fe400080800a6f061184805a08055270029e0804e0ee6640018c68a94002806e844001404c7a40030080040f005654803c084424f0000dc80c00824f53000194817801d4cc020c02b42c031e0800161028a00804031f680002401c45800147738f00034030588003c08007c928b4b08062692f6c006c13f6f40114080026b02473c80cc0cfd6c00100800fb502c8a480540802f8300186c8002080f9cd00011880722389f40028080757700303c8102511f500030122910007208016b5014a6c80189bf3c40144080c95f007ee4801a0808e7f009fe0812608001a3080037703c64502a00b167c0010,
  0x80ae6b0005a0803c08000b30d29d88044807d6000060806c2b01b5148036160d380082080893900b67c804a59e99000309cf590000a0800133011b5c801e208e6000144baac8000a087d51f00003c805008023ef0b3614826e0803edb00ac3880488543b8004a01ff94054008e694500005c801c37f17c003e3e551000120f373c001823b714007c085ff09000054802a0800167074130803e1f1af400240800c8300d484800a08064f9000c488038036db8004638e404007808074b70007148032080248506ce18806a08180490000b4800e080aefd000728804e0818c970000c480fc08023f300628c80063da01800d008023ad000b88800c0800107080013702b5c1002c39e54800941362c0000c0800f4702ae8880180800b3f130e18806608032ad017dcc801e08010c100d6b0800c080fe63003618806602cba4027c23f0dc020c080d34b001db4802e080013d13f920828e,
  0x80d6610001dc807c08002f50204fc802499ea84001a080078b0132288010065dd800c8220bc801bc081fdd1000d0086e408085a5000328800c022f60006403df68002634237400280812e7700039c801803729c002a62bf080012080064d066114800c06d5fc00140dc43c001e07d6c800040810da50021f0800608043c70305048042080035902ee00804e089c37100006c8006083e6b30004f8803c01a4600018050c100068080146f004120801c080025700601880980802f5104b8c8801c1629c0002601c3ac00160281b8004e08103c002a1498f80002080148d044f54802a0f5080003a08034e10613bc80380814cc9000e5c800c589bac00542011fc02ac1331e404241ac3c4001e081dff3000900803e08223190001f480160f1a88000c9e8ec0001e080f73100018c800808016c3016e64810208d84090000508028,
  0x8022210006f482b008005ad03369c81a60776f0003c3f1ee800ea0808225000574800a08075bb010e9080060341ac000c03135c002a080091d0f9438809c41be00000e03509c00643b25e40212080127d0012f8809a028b6c002c0b888c00a60d1760008c0813c430028a880180ed0e8002e6631d400020804f67000398806c045ca00016199b3c000e804da800721f6ffc01b408005d12be3fc8438080014b2effd48044080080f002204801209551000283296a0004408002570099c8801808027af010e88801c080db670002d0800e0805bf30023e480220800191023c70803606a74c0002083e31500016080420800f2522e6ec80bed9ba200020080002b080006506cfa100060802735041c2480a60800a1f001c3881a4080004f2163008018048750002cc3aa1800065cf434001e100001d9fb21080c0080010f02aa30801c055bd8006e,
  0x7a5bd4002a1a66e0002e0800e9507c854805a0205500054095b15f00001880420216cc000208005cb0a5fa0800c0add391000008802408648490000808054080015d041fd880f60f103c00220510d80044863260001c080243d0019f8800c080003d1936b0808608017bf036194802e08021fb006c4880186edbe800ea0807e29000aec809208d3d2f00004080f4080159b00433885ba08003cb080045500cdf500d6162b880056a2de2c0126d7cec0002408000d3c4c9e88006085f4f70000dc80160771c0008c0802b33000818801c0809985000690805001d330002a0a0684000a0882b41000138800c1a4f3000960805aa300039c804208003a91b26a0803c0800b29027948801408000c5631a008052080ace700a044805a0807925000408806608009070c1fbc8018152334002c07258c00461b9d68000c0801741012e7080428c481c003c08017e10202ec809631792800e6,
  0x7c449000de3162e4000208029a100ce3080ca0808f83001b84807e36e520001808006853789f08068080092b079fa0800c0801cf3003d1880cc06611000105a04b00012080007f08003290216b50020080321705e4d4801c080030508003b30058ed00140800cf14269d480420aa7c07000008800a0f836400fe080018d0d6be8809c080229d00b200802e27647400360800eef014e9881140804bdd00069080800803167001f3083700828dad000930800e0421c4007068898c006804114c0034183e0401041650bc003c080758b000604801c18b5440018c43e24004e02a918004e0b92ec0036081351d002430802008004d5021d30808a081d741001a1480c6080f06b001c7083241a9dc80012062374000a0800337053550800808000b5036b0080e40811f630015c8813008004b1020088812c0e3880019a0c4b4c00100320c4003c32025c0002cc6f50001e,
  0x8029d700093880280800e9b408918806c1c9320004205a3e4006008000c7b577b481341fd4dc0160080a7d70010a48054081676300018c80140800fd1002d44804c08078070035ac806c080bcb90019ec80c208085510003d081560800679015e448042b647c0007091986000020c6e5c00d0080060d0eb68c801e08000a79e010082000b990000420803335004394805e03d8c0003808002330288708082080043f100284816208000953247c881d01dfff80004080024bc399608074080e87900239880463da31c00380808f9f00065c8058082ac6b00018c803208011590067588096080025903d5dc802a0864987000268803c08007eb0056b08010370f50003652518c00300808fb7003dd4801208003550547e0801237a904002a080b23f001ba8812e508d240664218ebc002a0801cc90ad43080020800829085b8c800c1392c400b21697d0000608000a3021384802c080345504823c802e,
  0x48fc60006605e35c0042087f9000b408015cd06eb38800c0807af5001b3080aa042af400fa8e2a38000e1301a402b20497a801b608021590356b480060f11b0002e0802b3303ba6c801a080031349ffc080700801051520560803c8224980030080160f031b788012080015108005930219cd000e91db18000608032b703e48c8022080185501bdf88006080ff650036b4801a08012730011d8802e0800cfb00459c806e0803daf001b8080840801afb00144883d0080052702425880ae08098f9002574803c080410b00e154802424cef400680ce43400340872df900015c80086d4ddc00960816b41001498810622535403b6080b07d0029f0804008001a3058470803e085a84001808018d7005b6c800a08003e51b36f0800e0801d35000e6c800408013d90859d48012d32e5800141e1d6000582968b0006e0805dd3001184826e0ad3b801520800223080062b00b0b5004802f224001e,
  0x802b8d004d9880346b5860001208000970800133035f950012c92d18004425a6b0008808000d308002a1019441003007a22000660800ab501008c805408110b100015c800e026210001e0800e8f0a696c808a0803e41003e8080340800b650b8398809e0802d43023974803c08072d90003d482ac080366b005e94818a080002f1a25188006af8684000e0804f9100eed080ac0817573000168804808005db021bb8800238a5ec00e40800b2302383c813607bdb001344d9d3800040801fd3012e40804a19831c003c080065300367c809a027300000847ddd000482927e00030041000000c08a21af0000e88094080016708006d900b04100540800f0703481881340809e81000ad0834008002a513a6108014080010d0dc298800601fd74005808062db00048c80540800da3021744800608000351770d88020080013d017318800a060b940002121f40008e087883500014481f4080108702eb34800673a0f00028,
  0x804ffd001a1c800c080f583003da4800c441c3c00060800a75b106d88060054cd8009c080033501176081ca601a5c000a083a5470005888056083610d0005248006080048159eac0800408012b300556880740800685ab3fb085469360d4006c0800d8b001214808e02517000300800f2906a9b0804202273400360810279003000801a033cc4002e0801247008070804e0802cb3090504803808006bb00633480d808023a7005f8c803002479402ca080ce990004408010080305b0056a08014c889280004080187f0429308012080a9430001a4803c08000471038e48032a26430002811b3e00078dc4b5000540d4e3800f80801169001688806c08007510b5cc0800408022870820f8805008005d500299880041d913000fc0807991000348819408010af180710834c079c38032608150c10002ec80100800347004e848036403c8000421ac91c00502cfd94000c07f19c001e,
  0x62d96c00380591dc04ba08000c502b548819e080d6af0003cc804e44ff40001e080001d08002b31824e5001413d674003c18b1bc00300801f3901813c803c080030178ff1480360801cf90034608130080019152e9c0802a080017f99eae480120904b75000018802a08008e90028148018080009d060bc4806208003cb003b80800602726c00040271d40096512040009e03311c007608001b194546880aac80504004213f0c000306edce0004208008530c7dd480480801c990056a4805223f358004e148b24003c339bf40126022938003608070a500570c80740801a690aa1c480ea062fe004260829dcd00006481b6084e08002e0800b03bb70f4805001c0c400460b3fa00018080009707c590801e088b8f10000e48048086a240002080010f0d37e08010088e3330000c0801a0815f0b0008cc80720b1b007000008809c0804c55011c3080881c926000c6,
  0x800b2300626480e495208c00de0ba5e80008080e1250001d8801008281570001f88056080116f09e80c80cc1a905c02260802a6d012fd880b64c183c00dc209d9c008c08018d10016e48030080178d0043ac8004080103d09b99480060fa8a8008c05a7c003902450e0000c0830b4b0000e88010034c9800060805435003ef4804408002650a80ec81f208002a5080035500df71004815e0e0000a6708b4007808015f7003d74802a0800509b69ef880060800e750013ec801403d78400160801f1b00d3c8805a080006d08000e58c8f4502060806a3700ee4881740806949004180802408447110002188040a60488000c3e7d20006808018130c7a9080242124280088272658003606171c0036733aa00024080025f4d54e880182b14d8001808a3181000018800c5017e000060806a3d0002948108080033d0a54a4802ca31d8c00f61000161081b80803ac1ea8c0048,
  0x3fa74000c05da140018085fa40036661ce000480625b000685dcf8001ea09866406b4226a7c006c080393d01ed44802095936c008a1300a8001c08004690f2b208002082b6fd00013480060418f000a209d0e40034080013d080017508b50d001e07f5d8007804bf18001401d3900070a167f000120e607c006607b9000026090508f00002c801e08184670010e880c44cedb0000e0804f7b00106c800a080042d0767408080080026b149ec080960802b7b0b7bec80160807dd500bcb880f20804f8501660480ae080c37f0004b8823a080010f2465a4829e08264050003a8801408004cd8317f0816c036a08003c0801241312c00806e0204ac00fc0a853c022c0800e3b0260ac801808163c900014480120800841019980801208000610368948044b261fc001608000e509d968802c080931f001550801e08000c5031ad4801e08004810939588046,
  0x292ec4004849cf64000a23a8e8008a08005cf0035948066081239d002aa8801408116dd000370805a08008a507d12c80e81010c4001208072a300025881a6080c39d000d7c80480800d0138fa94806428c44c003c080002b27363c8024080014b00e754802c08042f100130480babc5d6800520800f6b30eafc800608f0e5f00001880140800f592e9580801008197330004e0813268568c0012419958003eadb18c00c62aacd0000c08007559408b881b60803fd301574c8600bf8db4004e50a3d0002e01b5f4001e09da88000e0800b650017a4801c38fc34005408c2d9100002480ae09e1c000180803b530003f080260809f230011bc805808003ad02967c8048081259900021c80320800359011120801e080033d030d5480160f4428000837a618002a693e3c0006b20d780016084954001808052eb00042c8018080c9e30037ec80361874d0001e,
  0x9d15d400de01edb00044063e98001c080247900aad0806008000290800923070f51001e7d9cc4004a01ed60000a0800cb3006aec80180864e11000174801a0800b93001858800431d2e00092076d3c00425eee6800a608000df08000f105ccc5013408005111a3adc858873cb04001e0d25a8006a080c1e7000474804e039a380014037e200066080005303c3d4c02a0802d1d00db8080f60800c11005254800a08205c30001808090517c200006080912700b31c8054513564001e0800a970025b08096080048b01317c809e027628002808001cd008c28806625f35c000875c39400664f981000301b57b00058054000001808034910361b08074175258008eaed7c400fc0324b40060085262d00024c8074a9c634000608361b50000a0801e08006b96ab65c8004039f54000e216440004610d9640572082a91f00079080ba,
  0x80080f0462cc8050024eec001c0802be700099c801442d6dc00521a6520007825af7000140800a1f27e3f880940695a000081139f0022884ff8001ae080501b000834801e0f81d80098080065b011758817802f2c8002008094630006b8803608026c300d8ac815c1708dc02dcbcbc24000a38a70800300800ed540d898801e0814be1002a9c8042dbbe98002c08003fb34ace08010080000d080095f141c01000651030c00ba045d8000440801549093578804c080010f0719a0801a0800463004dbc807208125650013b8807e08001eb165314804008017e101968c8036160560000e089ee400a201f700004c0800b5d00fbb880540540c0000623b82400c62f2d2804dc02b67001f208cfcd7000014804008004eb020a8480060801567003c00803c487038008a08529eb000054800608000b508000bf0427f900140800151080016f1d85410024080188501ce088046,
  0x8b090900005481b01340ac000208010af0e3d08808408003352ae170802403fea80036080055d00b4ac8024080553d00d19c810602a9a800b47d35e000f88e78d0005408070870003888024080079f0433008022080004903c48c8072050ef8010a2c064401d2080958f0005a080a4315188002208070ff0059dc800616e52800bc0813f87001670801c1ab008028201ed2c006604c6c800080803cd10012b8800c080224f01be2081200806c67000260803092e640002a1ef0a40058023c9400bcd0d92400660808c3b004358801e0802f810008fc80281f33440012080663b000b2880140800c8300aea0800403e59804380794e8000803fc2800960808af10002e48028081acfb000ec4804a02d9e8005a080033d01f1b4831608043e7023bc8813e08051a100ff0c801a6d808800421486ac002e08004250254b88012080019923a57c8018,
  0x1b0c78003c110a000024100038b039828808c0808a6d00032080309cd940001e0805a4d001d2c8016080004f5f9bc8805408044f900579080540a7bc8002430d440009c3f43c8006e43fb3400a81b9c94019204314800402fcf5801dc08010510a078082b0088983f00012083440be178003c080074f0bfde0800a33e43c0012984f78000c040cb0003001b4b00074080bee7000818801808000e901fef8801e08000c717efb480280c594c009c21507c00d813cecc0036080949700055880c29abb5c001c0802bcd06776480680865af5000164801808011150032bc806008002f54bd15c8058161e5c00ec03b2940112168f30017408f1d5f0000188032080031dc911a4808208019970a77008026786bcc004801d74c004608031b10026b8804a0804a45002ee4806a024b700008082c9b700092081660800449955e0c824c,
  0x27b00026a080828100217c8370098ec390000248018587fc400ec7e489400a008004c100402c80480800083033504819229aff000060800e5d00984c804a10dc50001008027730025b08002084365100008c8022083a187000678800e0f7ebc000c0803199026df480189a97ec0046080365303571880148df2b0004281bf1400400582e400f808094e1002e3c805201a268001e0800281080033d00d5e5001208030b900c40880480836bef000048801429e48000ae080bfcf00a6e4803c08008f5478bd4816e080429d000fb0860c1d1ff8000a14cf040062080107b0069a0801c02ca1800320800d2d0b11cc802a281590004608000d314dc3c8188080024100d7248042080554f00b2d08040080097103b2b08030922a700062081d15b000ac4805e09e7900026080013726735c801608004bd00310880240801993017310800c08006f1185268800c080023300dc8080260805125002ecc805e,
  0x25d558002208091db005cf4801e08127bd001188802a46560c00120bb980006e02030c004208002ab013760806408063770181f8805c08012af075b2080160800a1f00d25480f0d7aa5c007a0808a85000260801e0827e270002848060059f9c001c07e8f400200801d7d057224801c055a4c01d0080181d0031b483dc86705401acb0119c002e080b0690021a8800e2ab074005408001071568d4809c081635b000afc802e0c5a90006c0b6f2800600800c0b017f2880c00800883010d88800c0804d2700036080140803a4b0005f8803062b67800040800b89001710807e12960c002a08008f50265808044224548000a047784000e430a78002202a924002aa7cf10004e144a8c001a690fe0001008005f3c1e6c0802608006c5077ee48048080010f1f9a3c804e0df2f800c401b84000e4080158f011658803204ec34008a,
  0x805c51000d30806a080876b002fdc8062082ce80066528a0c005836fbf4004e2a8fa0002a01e8c4000c089849b000024804a1231a0002e0818695000c9c800604b25800ae029424058a09f345100000880120800665d1329c801c0bfdb4007214dd98002a045a440036082c4370001388024080202717d6c08030080041b0fd4a08012080867d00396c80308151cc00200803145009f74803c08002ab042e3c808412bc5c0076080263f0c0210811a0809d1500063c802008012b9004f6c80240800107031f248030078a1c00cc080006508673480100295d400ce08001b1009d4080640804fcf000e28801e933abc002c03d4440028080201100f1d4808c0e231c00100800d810547148008176ecc00460865b930000c080b0c3fb600052081833d0000b481f2304368037a0800af102503c813c080149927887480c805bc6400640801181020d0c800e,
  0x6d3a4001e08001cd009930803012d1d0004e3349a4002c0824001000674800c0f400c003c01b7f4001208003b91e7c28803c14cef000847c3b38002402a9e0002a0c4bf40024080148d014554800c5addcc001c0802db50025d4801808001b7056de481b608002a50292988278035158000a553614009e0da4f8002203a6bc004a432640023e0800301016d3480aa01da5000460801e9501c014821e081316f000598800410dd60000208053b9002d14801e292ca00012080009708001a5101cfd007208032d1003c0880707b70f800360801a89004d34802a01c5480090034f38001403c47000942c2008005a1485b40440080023900995c80d008032350350dc802a080010d042720800210ee0c0042080b20100a688800c02dc8000040805df1012e888036081136b0000e48074ddaa4c02ac3aac5c001e,
  0x8067310004ac807c080028d026cc481f401f244006a1224f0018c08015d7021138807a081039f00016c803a08009eb115cb0808608004c700f2a48040081f84001a08016d906ecf0807208016f9013b94800a080e615004e188038043b0800585c8008001e02b1940026767b9000ac0802e0100b4d880140805a7700d01080be023a24005a062fa003ae020d8400083b6be4004e286298000a0800565b82dec8134080036d04b41c828209486800761ea4040024026eec00e6094748009c092ea00066080149f01aa94804c0800035c9bab4801e084ca5d0000c08060080109114c28080440801319002a38802a080535d010e4480b408001b105038c801c08673c0014096f00900002c803a08007eb012318800808002e381069880660a0b8df000014800c04645c001608001a5140f5881c808000b5bfcc28844a08a79b70000cc832c1f8d1c002a08018b913eb988046,
  0x800407004e70803c080074510808880a8ca80f8002e0983040038080013d026ee480040693b4005a08028610a8420809c02fd78005a0221dc000c725b4400620240b80054081169f000470803615ca3c003c035f44001608004810178e080300800097080012519290106960287ac0042021ed00138080079d00fc60823a0800acf0151ec802aba361800062734a4003e082955b0000d080240858dad0000f8807e0818c010016b48040080931f000e64803208004cd11ef58800c01abd00012080263f000bbc8024081cbaf0004f48042080027728f1e0801c43a778003208011ab000e8c80180801c130c32748030081558300053c800c0431bc001e052ae0002801c770008a0803a0300288c8002d68958006608009713a95148028082826100048c801a080625100057880122545b4008408000710fdfac83b4422dd4007008000a3b1105c8036262b780032,
  0x904c4000c0800da31a543c801808bc8f300002c8094080040f46bffc800c0815f91000204801858890c00ae05455800501a89b800d008003f5080060d004f3903fe080ec1b0002b482c823547c00241eb07c00f00d0c8c003208000ad080010107cd3100280800a210021c0800803b39000160256d40020998084000c03125c00c63cc860001c0816bcd0008e8804e080074500be44801a0802f050082d8802401fc7000763555b40002c20ba000d0080026b03a740801808254690000908024080139d00685880145bb8200054a49918001213d0e400340a1bbf100000c8188025394021c0801c4f0775cc80761131d801e80803e09008e58803022776802e87103d800304e87e800640801ca50101d08036083a66100036c800ea27318006a10b09c001208065c50041d0803c0802a7302710880120801459014c1c812008104990003b48002,
  0x8006b90176a080b08b150001720800185021ad4804801ac0400240800595058164811c1571b40210080915100051481e408307c70001ec8272080016704e5c0806cb8b358004c01cd10003624ca44000e080de3d0065a8801c08025e1000a5080080800823145600803408000431502e8805a08001a500daac802c08000e5527854800408002ef02b79480aa070ed000040899b05000018800608013d91fcddc8036081045300015081220804409003dac81ea1f1b0800125493540020080015d028c3c80d017019c000c080a6b50006e48012ab97080050080018508002cf04d0a9000408000a708a5108024611b38015c043e30059008039bb017710801608032ad01230c8068081f55300069480040800b3f00f4148008081076300562c801e08017a5253b40800a080042d0120fc800e0802353006a10806a02ca9c000808d1a8500004480be8a69f0009c080035b026ec880c80801ebb02cb488018080085d9040b8801e,
  0x8006850540188038033368030c0815c730000d08012080011b080040901270500521e5748005409a08003b608009f700764c800a080116f007500802408094c3000318800e0801e010007f480880809133000cfc800856f29c003c08004930e66b4808e1120f8006e3b2c1c002e08b830004e0800b11343374802a0803aeb029f40803c080630d0008e8801e1ac73c00508508a4005e080002f14d2d08008080574d000c208060574ca00016b9ad5c003c08109b70001a480127d0bc800d43a59d001ce080159b001994832a086b18b00008082b008062950010e080080eb9f0000408091bd00ae78803e08054df000e14807e08002dd2f1e3080461e371400260819c550000988004a6cef00006080612d00036c800208004c700cee0801e08050450003ac806640ecf800340300f00012819c9c000808001cd0d2d0c80dc022f74003616e678003208076210013f4800a,
  0xb08c3c009049445c002a080020b080091d008f21005e0800e4b001adc80320803c43001a80806408005c91e9dc880440800f59005a10806c0801b830011a8801c093ae00114080652f00028880187ea7b8002408017d50c5e8080540807f8d004578802005363800301af22800a2080399103be0c8046080881f001e78803c04e57001b8024b8002747bd90801583d26f8003a1a4b7c02a20807115001c10810008010e700195080a80804e91031860806010eba0000e0800ceb0023cc800c080177715098c80040811fa5000204805404ce9c000e080138b00b060800c0adf97f000008801c0800aed11cdf0801a05bdd400420f45e80064151b90008c080289f001f48801c07e00000ec08132e9000688806a14dbac0044080139f00253c80ca03ee98012608000b308000c501545d00fe08009d9030af080de19e5d40012264f700006081268f00190480160811407002aa88030,
  0x801a050008dc806208021350008c080306c15a000700e0880007a06fbcc0012064ac8002242b87403ce08020a1006c8880600804a0f00f958800a08004cf067e9c803047c10c0012050eb0011c411a5802ca08927cb0000c4800a0801e2f0044d0802a0803c01000bf4818e038f20001808453bf0000d0803a08000c7080033506ed85000c07ee04006208024bb01d7e08166098a71b00000c80140538c40084080fc95004ccc800a08011470b8290802c2e0948006c0df5a000f6080307100496c803c08080cb00ae2c805411eabc000a027c000012063bdc00125d74e800d808e6903000018805a080d2fb002334816e0804ded000348845e080305b0a2cd482f23f23880006080170f0020c480022b220800163b357400141956c400520800d8d0606f080260808c0b001d44807808031db007504805208266f9000c908026080013d09ccf480285f412c0020,
  0x80007108000ef040d1d005cc826040024080b8190003448036053870000c08082f90010d8845c082364d0012208156090724013c0801d3500770480c0048d1400360803e81019c5080060831cab0003fc80ea3bd93000360eea04000e0800c2f00716880060d46e4002e08000b56bca00800e4c6dfc010008002bd0358d4801e0e704800c208004630922cc806a036f9000300800bf505fa90802608009850720ec802806c9e4004808016e501d2ec800c0518040006080028d2bdd60807a0801b650102748088080055100606c80140ee90402465ad5e8011a080da23002b4c801ca41a14004e0803871000420803cd3e8580078090ff6100001884c806ee08003008005d5004308802c0825da70000b08028080158f33d7a0801808000e308001251bba91003808006fb512ec08004081c14b0012a880900800371120c488014b3971000120800e717562b4801e08046450163f0807203bf5c0094,
  0x297c800460540b4004821618c003608021950184e080180fdd10034e08000c5080018d01641d03c81a134c006a0802bbd0057f0802a0456b400f80e5964000a0bf8c80068053a08006016f048005e081645d0024e4801a4c1618007cb33e2000440825ad10007a8808408028bd000b30803c0468b8007008000110f2268801401b5900060080009508000c70cd371000a84afbc0008122dbc004802867c0058080490d02a0cc841c082c9f5000ab4803608088800580800515bb50d8803e081e7ed00069480d607767001560bd7a402f60804a7d0070288028080010d3dce788002080187f12193480160800c113e0448800c0b4c000032796c04000a69b08800140744e00090080143b1898c080180221b0003008001c90151d0803c0802f0905043880e8028638005a033ce4002001a084006a0801c73024ea081c2,
  0x80135d07422c8054081825f0012b48042801b1002d802e3c000ee08009f50021fc80720800047035a0080740b4fc8007c01f020007e03224401708c28bc00a00a2819f00000c800208002b3005500803a080e01d0019ec80180800e21003c9c804204a598007e08006fb01c254804e080001f08000b30f32410048031e3000600800649576390803c08000a7080019101a299001847ce38000e8c2f24018008015b5046edc802a046e28006c485e00002a0d2e6c005e0801ee30da01080020801349026cb480fc4f623400a80872b5900008c8276082780f000578810e0518ec03364c93f0004202c51c00ba4edca8001c340200003002d96000543d55e8001a32acbc00280802b4f04d724801e0f9768004e11de940092080030509f0c8801e100e74007608002f9014c708014ca13c8001c080026b080063d0098d1001e01abbc0026,
  0x80253104035c80380800bcf00556c81b60fd978022e140a1400c0091834500002c814a13145800069ab85400160800cc70a04108012070974007201f4580080080279d01565880460801a51028e9c80180a163b500000c801e080163d015b1080bc08001990600f882040808ca7000a308024080366d0042e8801008011e7103e488072080146b000f6c801208041bd00270080020e113c00a008005110893c48024080399502358c80120324300018050b2000240800b9301a898805408002b30074d0811a74549400fe0800acf1eee0082040801c8100086881c80800883b96e28803408026cb020a00804208038b7003954807a080025f0ead5881a439bd4000120c0cb1d00000480400801fbb00734480561154f00078080017f00d300805e74c5a4003208000ef10f3a08070734700006c084c74b0000d8809e08001fd22be7480540802f57000ebc8010080022d153984805ada2b90001e080015d8b3a1c80cc,
  0x800a2108475080660801ab90032dc80901308b4001a0805fb30014f08034080baa3002fb88012086b3b100003c80323bbbe0001224436c0010180504004e08000670969008024080156b056c2880020a1a04003481c1d4003208003ad00c368800a9f2f4c002a314880003008018f5016b608080193de0001e0399f400c00800b3f004c0c808e08010030a56a8807e08000bf0277a4806e08072cb015b308036080010d0149a4806408043bd01025481f2081b5650003788308080a3fd00b768801031e498028808010690012a8805a01a4cc00c60800eef003318800e0801181002f748054080891100a6fc80287a76fc003c08004ff487fbc8066acf080003210000970217dc8048080049d00461c802e0de690006e08066cd0006d480be0800f5b1b8f88803262d0ec002a0800b150d9c60801e1afc5c00d20877381000140800c9389f8006402af60002608019510094ac80d0,
  0x8027770011048084080016f07fc74802603f0e00070080005908001610cb701004a0801e1708a2848006080026b0470e080220800067080017514a5ad0062402998009608306c0012080281f000758802a026aec002e6a3248002a080040701c85480544dfdfc005402756400f208196f7001db080cc04d84802a60802363004594852e02def0000a083f0fb000144805450ea1c001292d33000260825213000094800c080062328ea4c803c0802b330081ec804012ed54003c07e99c00360808c99006cf0802a06a20c003c08003c73b5a4c800e19f4c80028080027708004cf013399000e08060d900b35c80523b96880048062328001e4dbddc0060200cf4000c0802a89001be4803008008ad0020c480060801b91010698801e080002908d714805a095658001a080015d0d46fc80361bba68046e0803f3700040483ba042668000a0801c2b0080f4801e0f54a80024,
  0x800655021650828808050ef0041e0804e329114000c085b9330000ac80e20831c790001f8806608002d7010c5c8018080004f03fccc805a3b8c98003001e2880024355ad000420800d79030684818c0ab5f4000c01ee940014080aac50025548012080309500181080b26cc7d400500b7cd45000004801807940c0190080024b19b90c82280629c4006e0d9070001811dc20004c08021b3000c48815c0800cb5047f10800608008e95191d4804ad85990004868912000d848da5000d00800e5d002bb081140b36b80074099700004808001f7011f90801e381c14005846ac1c000e080045d012d488018080102b281ff880364f1e6c003a6ec6e8008c045ec0002a080337f00619c804608000c708001bb01a4610182a3ccf403ca08000fb080065500f679002a08003d102565c800817f2c40040080118d0a7cac801a090fd000a604f8fc0018,
  0xfebc8005c080032b00566080100817c95000600802a080006d02ad8c802c084947700036480060aa4380004080003505754080140d5f580064080d04f000390800e083e0f50003948010131dcc00323852b001f0080007f0566d083140832ecf0001a8809c04a710000606d4d4003001fed4001801d4a400dc0807bb300186c807a15b60800e250baf400480801d4b003864802608013930549e8809a080926b000f84815e08590cf000058807808018eb0e1ab8804c082439d000e10804849b480003803fcb000340a6338004e04389c000602cd00001408013d90f857880f0080189b0009c880400800c77004ed8829003de08007805b708001e0800e57003064806c19e8ec00467528680128527458005a01dfcc005e08001f30734288044080e8af000280800a0e6d0c0090080759d00066c8030061b9c00145ded04002a,
  0x3c2ce0004e080008916d7bc8018080303b04af5c8012080202d04391080300800d8b00bdb080520c8004005c27947c001008012fd00fe4c80680800dbd05cdec804008011c5059c348018080b5df000e048008080202703a91c80a0104424004e07e438002408030fd000a208038080229d00aeb08066192a2400ee08016eb01e7f883a4702b80004208002d7080049d00c0ad007e08020ed000800807610ef0c021c080d033006a7480fc08079910059dc80d845e5d400360cfee8003208346c300007c804208002810208a0801808009f51ae07080725f6a1c007008001cf083a5480022ffe880058036498002a08a4fc5000084802608279b5000118803c0800bb702ba2081a209cc75f00000c82c0080023b007d5c802808205c002608001f708002330422c100120809275000194804008041ef00075c808a061a5800800800685005af8800c0c6e300094124e7804948ffb60005e08030a90840b48006,
  0x80074b0938a0803c1a7d68004a082c19500040c80060800d551b005880160807705018c0c80300f0f3c005c08001a517228c801e08009233863a88024046b80000408017d5035478801e085680300008480660805539005a308176080004f072cac8016419718000e08008db07c78c801008049730026ac81940ee18c0040080cd3100060c83f80801a2301060c80a683a018005a0899d5b00003c8162046440001208b4781000084800208018d9001498801008006a1185088801432c35000220800cb5001494802c080085f0c253480420809b1d003df08024080d6c7000208806c1cabf00042080031301997c8012083b00f000188807608002dd00b70c803208030bf0039f8807c207a20001e0800b9b048a8c811608002e3017dc882c802e12801580821889000178801808acf8005808140f3000528802a78df740348091b840026080692901eb18800c080094f3e89f08012457e8c000a08000b302f508805c,
  0x80071302e444808a080aea70034a88066086bc110000c480e428db9c017a4e17f002160801f67001e7c83300562c402ee02b1980070080002b080004fc84ee9001808043f100e118800602d1a40036057960002c1400180004080011543b5408006411a14001840013400020825fb1000380802208080e10048b4803c034c8c001808001c100abe4800c73944c008a0802089008628805c0809d010001d0809c080033d436ef8800c339a6000100375c000482da7d0002a0801d63073e3c804801acf4003c08001a508228480080c11bc001e0bc9d80174080e37700016080540b41e80138036e48003408b88f7000060803c024ca80048c02c88006c080004908000df10d94100303e3820002a0800c77018f3c802a0801b7302392880182f3778006008004a31c7ec883f203338c018408021950104f481280663340010080b25b00579c8006,
  0x800b511fba40802e4a3fdc00a884fb04008c08002690079ac810605a39002520801aab120e6480fe08003350056308070080006d036630801408079c9001d688018080015b1c7f38802e8d6d2c00ce080129702bca0808e04e1a400d4080003b0800191235de5004c088f00500003c802c3f847400f008005112138cc81c208010251ccb5880ea37ab3c01c208042dd02f4d0803408008ad001ab88012bc6c34006608554ef000078803c080079f00816080143b3fa800401cec48003802ea680064033180004e0804819001a1c8146077728009c12bba002ec08004a905a0d8800c0800101080015d0a4971006602df240032080430f00070080100826fc300012080542d3b28006608008710066fc800608002a50131a08012080013343acf4802c1e842c004608008f500418880480b61780086080015d017d64808808099850013d480260800c5f289660801c080716900061880360bf2440008,
  0x143d3c00300800137080028d01d3f5005a503f28000808001671715d880220329ac000e6b733800480852c80030532c2801ce2feb1c01d8371334006c080044f096c6c81ee080517902c488809008015cd002638809a027f6c032c08000f1080038f00fbd500a00259bc001e1336b00006388ca40018a5b064003608c034d00001880560223dc000401bfb4000208001b7080022d0775110012168d7c002a02d118002202d90c00424c5f90003e14bb2c013eb123f801863b009c014208051c1006738800204f69c007e086deb3000118803add6694001a0b272000a6080667300470480bc08187070001e4803408004a901467c8002080a4c300869083280801b410b41e080f008000c10aaa0080e4028788000c08005570135608002080b729004c348042046508006408003a15ea310804208129310018e4806e14c7500018,
  0x86436d0000f88052058c8c002a08010e7002e808008080042700799080d008151ed000c908018044b2001d62ae974006a7cdca0001a01bbcc0024080051105ba54801808003df00c89c80c4080203307b4bc801e0800c2f01095081ca22eed401d808016b500a6a48126080009d45c66081280800acf01b8f0801e55eac400b20858ea1000030805c08013ed07eec880340802b8d003db080024b4d5c004e059cb000841f8bd8001c176e50012008022e102175080ea0c0ec400860808d410004d08010080269f070d1080c80f50600022080ddbf00033c800208003d1139b38803c081c2c70000a080ae0800097509f54822c2fb8cc04c20204d800e01bd0d800d00234d8001e08091bb0083048020a81d7400240800f0700577480420800095080013d037e4100044e58c8005027ec38000a03452400720359a000020804bd90004b4801e080283d0210a0800a,
  0x276ef8021c0807c8b004030805e19575c003e2c139800585b660800500800c73001ef880046e89e000300ddb8000980832b7f000070800a08758890000e480060829b09000450801e02d05400b4080038f017454803208b4773000098800412a6e0001e0914f4002608055a90002a880040806b7500039080320354c4009417d7a40026061af8000a080236b006e64801408011d722e37c82c808d57850000548656080087134ebc0802201ef0c003630c6300026080058f0e2bbc80280250bc00180801609009b04803670984800380801aa71844188006b0aa540046080082313cb308014023f78002808003f50058988014080159726de508018080128f001a80801e0229dc0010080062b0026ac803c0801c33018114802a08000fb0ae82880480802065016fc8808a0ab37cb00000c80b0080015d41f8c4807e09fced100000882100800827ba6ea8804c0805c7700e3a08014,
  0x18040000400800167010c80808408002810091f8806c0803ebd00a560801a080775d000824801e0295f0000408053ff0022f8800c618b100036c797f400aa086b0090000d0860408118e5004b18807408013810030a0801c08006bb034db8802a08084110006248006a6a0b8004a0640f400b201cfb00032082fe490002fc80341622ac010e08073e7000648800e08066b50106048016080018d08001b10ca9e1003e08009f500b5dc8016060d68000e080011b00e32c80280271ec000c08b163d00003c808008050e3000a7c803602661800120800a490182a4809601ec0800160345cc00560800b470aeb608006080293f00e7d4802214bb90000c2145a8003603966c00ce13f8d0001208001a50800301008f2d00700801d95041ba48096bf4b40022a087ef6b00004480301000e4005808000e91f7c64800c0b9994004805ecec007e0cf55800d48276b00174,
  0x252898024a080e0f9000174808008046a900a304804c3f93cc010a031438012c026620025e01b29c00043eaccc0006685a1000180820357001560802c02993800de080202d03230c801c03338400480835b430001a4802a08000a342051080840807cd500d3388026de0fd4002408b286100003480100479ac000e02ad180028080109109aa2880240e5800001e0530dc0060088126b0000b48002080023318bb00806c07a3c8035e08008050283a480ba061fc8011c080201b0250c081fe080b08d00148480d208004eb3c42a080781dc030001ea35a3c000a08012b90bbaa0805c0800a210584d88010080ab19000708808408134c3000300800620fb74003846264c000a08055f3009b7080303558f000240576a8002008004a3048238821608002f507676c8028080109d11b734805a02f2c800121a408400060800f29001f388014,
  0x4c438006613027c006608007f70063d081740497f8013644aeac001208004fd302a18809c080002f2979c0809c081b7cd000888802c0804d2f000670803475ab48001e080079d2bacdc802a08001330305b8803c08838930000c0805c08131530028888012080c1e10008bc802408001af01bcdc8090021fec00480800a1f046264830c13ca9c01080806b59000a6c804c082575d0001ec81fa56ed4802a60801459002c5c803c31a6cc002e4de878001a03ac3c000a1c8630002c025fe8002e086314500012c805a084d68f000078806c01de5000068747c4006eb561180046c77a3c0038080039701ad74801608007270d7b80806c0801105101c8880120800b03002bbc80380819a3b0019cc80a6074568002c02e730006a0802ce105d444802a0892080218a7bbc800242257d0003cad5fb80004041f10003e08000ad08001e702f0bd004e,
  0x82943b000b58800608232070001d4805a085385b000048804ea4115c001233d8a800501c8748005a08011a500b48c84ae819108007e7d301c00080332a4001c07272c00023a9000000a0804be900060c800c01a10c002c08001c1022d24802ea8072000f808003590105b0803a08004ff01e654825a080055107146880dc1ad990015608033b9025b3c80084e9ff40012054bf0000c0807dad00257880700bce38002c4c2b200034080969d0009d8800e0801d7d000de4804602fa90001a02105c003c548314004845f994000c080061f00e93c803a6895c800ce5b135c008e081fd4b0000f080fc0ac42802c408005f30672f080801ade50007011af30017a53042400200e82c4000c08005e7003704803c13546c002a72b7c80042080033708004190099ad0034080b4e500563480140800eed002cb4807e,
  0x807d9f0003b480260803b7b005bb8801c0d6170002408014d50072188012080009708001a31dd47500303c5dfc00e608005ab01a068801208147790011ec8046223cc800fc08001d343d9108002080184d060a1c801e09e7f63000010800c080384703ed3880180800fd9003d7880ea0800a670036d486fc0318bc02fa08eee80006080f2b100085480100713340036020b5000320458a40010029a6c00361621800024080011507f3f8801209639210000248024080095f00e43c800c080025f0203dc800e08005b307e098801804ab480072080010701157c8006081a02f0004b880160800bb94ac8748048748f2c007e1335c000ba8609c4013a08294c7000068804c0800a310023408018080038f3cccf0807e08574c30000fc80604d88fc00320800517003890809a0800dc9133f2c82a8673d4401960800c5f03ffc0804401a708005a083705d0000f4800a0801b59001650802a080058f0842c48012,
  0x5559800060c0aac000a0081043900108080680801979003830802a080067f0a823c80164e969000200801b410bd770803008e7d8b000010806a08013430931a4801408037a30068548004073944001408002d7010dfc82380819bb90000b48374045d24031e08004e154ccb080480829033000c40802208000ef08004450464f5001a35c198003a080007103198c806c1dde7c002c080284901cd0c801e0800f2501a2188004080c6910019208020080030101a86080961e6d4c004e08003a900b588801601ff2c004e492b10002a02e20c003c08dfcc001408003c70776b480160e631000020800f071fa21c80060541a0002ac15b8c004c26535c0032505150000c4dd2f8005e048da4001a083d6930002a8827a082d787000054819a080ddcf002560826808062ad0004b081c203de3c0018087034900006c803221440800240a2df000189b42000076,
  0x800e6b16c9588024080103d0871108040108db00014144e68002e0802bf30049ec81260973200024baf5e8002408002f5b04db08026080399500104c813608012710a9668801a5b652c07f2080546d00fbc080760811b1300021c80020809043008f30801008005ad04c890806008009ad1436d0801a080015d00feec80940801d1b014d6c8054057d7400240801f7b02a654802a080009d511170800e0800cf700b3d4803c0636ec000a0801bf70009188030100001fc1b34880146bfd2000126bbda4001208004c1bbbde8801e02f6e400160802a9701df108054080235110d598803c05be30004e0819b230001ec8002082c8b5000310801c08010210022c8808c081e9df0009a0877e080006d02952c8062081a5970000e0800403e928000c08006650b250080260807f630003ec8052080040905c79080f608016130f84e480080803ff100bca4807e08012b50567f88010080366d047928806615e04c004805c13c000e,
  0x81a3f300021c8018080226700e6f4801e08016db000bd0801208010930bfcdc800608007c90e4000800608b26c009008010bb09dd04802a08023ad03f480808a0800ffd001c74803208008f90027c880d808011c3003d58806408000bf0d28d0804408006cd019fa8800a08108c1000984806c08002bd00d854803c03e09400480800b3f003924802ab1a2c000120800a97a6833c808a0bc688000e08039dd041c8c801c080018d080049d0113350032080a0d900c8308046080e19700054c820005aaf40054058f9400fa08001d30e04a8804801e078000c02fa00006202209c017402bd8404d80c708c001a556c10002808008050ee920803608000bf71f0048002080ce8f003a90802808017bf001ce0803c0800b23ad70488014056fc00010080010f0144608062082956900089c80f015de940048085b0eb0000dc801c08011ab005364800c2785bc005006e3fc00125b8298007e0563fc0012,
  0x8327e5000534800c01ed1400380800281035e94802a095918001c08008336da8808032080127103b09c80e408c63c000a0805e2d02bec0803c0800eb1003d08806e1667e400d204fca803ea080014b080028700c1fd004608001eb01a8388012080094f012dbc803e717988003a034e6c004808016c325fa1c80200804cf10067648016083e3800361ca3c40018080158300131480c60800257055b9080203412d000c609e6569000014812c08b6527000014826a1b8698000607a5ac0040080690d011c7c800e08006f1b0d7308028080036d1bc8408012,
]

theorem S0 : RSFrame.seg 52999704000000 52999704997582 0x410410400110510514114114115105515554455555555514145540155515155155515545555544144145555515441545414155115154515155555515555555555555555555554554555555555554555555545555555545545555544555155555555555555555555545555555145555555154554555555515555555555555455555555555515555155555555555555554555545155555555555555555155555545545545544555555555555555545555555555555555555555555555155555555555555554555145555555155555155555555555555545555555555555545515555545554555555555515555515555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555554555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999703991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52999704000000 52999705000000 52999704997582 0x410410400110510514114114115105515554455555555514145540155515155155515545555544144145555515441545414155115154515155555515555555555555555555554554555555555554555555545555555545545555544555155555555555555555555545555555145555555154554555555515555555555555455555555555515555155555555555555554555545155555555555555555155555545545545544555555555555555545555555555555555555555555555155555555555555554555145555555155555155555555555555545555555555555545515555545554555555555515555515555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555554555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999704 * 1000000 ≤ n → n < 52999705 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999704000000 52999703991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999704 <= b) (hhi : b < 52999705) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999704 52999705 RSData.cov b hb hlo hhi
