-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065190
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:31.943327+00:00
-- url     : https://prove2.me/submissions/de572c35-0db4-407e-ad54-0abda62530db

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065190. Every even n in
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
  0x288f8005208013f900dbcc80ae0319c801aa87fe34008c9f07840082084798000664c83c00481114ec00141d030c00284a742c002409a80c001a322b8800ae08093730038ec805e081b2db0000c0804e0800a7b019c44805c097573b00001c800a0dbf1801ca02982400c00810b89000f2c83963ebef803340803445065130800208001c179f01c80122e8da80054243aa00022232d94000c080023b08002c501b2c500621f73c000102474a0002623fd7400a6080101f002cb8802008001eb287b4880640800089b5c980800c08003d1051558805008153a7002a98800a0812e2700026480e60cce08001008000f10666a8801a08015cd146ef4807208000e901fa30800c8a3608001e08006d900bdc480220648a8001270beac0020081ad770016348028080094303cad4804a080aa71000a3080a6080016f264f548096172e4815b0,
  0x80d415005cf4831404c46c00240804ee90006748034080949f000474801e1d170800a80800251c32a78805c029540003002096000221b0324008a038b08008a081479100024c801a2d814001484a83b001ec080aef500760880e008000f100f18880ac42c840004a0caf3c0042149768003067f73800ea0207f4010c0800161a7b58483cc4fcddc00440800a6745255480160bce500020095355d000010806008008dd0066d080640835d710007f8802c080867500c190802802be6000962abb8c0036263a78000608002810067a48036100000d080006175c571401a080fe6300037480726f6b780168229a78004608003cb08003f101016500060800b29056730802608007270f4964801e080098500c8988082b705dc01160800bcf16fdc8821ccf7ba0009001b20000a0080001d29e2c08024080bc1d000348803c080038b0ce400808c0800191185df88048,
  0x6dc12000c03062e0001202f5dc005a819c68002ea112ac0018047c4c0032745d98001e080903b0087ac80f65ce7f0029204f41c00060dcb000066085ac8b00003c8020044794012a0802089000d2082de0801e25002444801805c75c001611e6f80018098ad63000018806c08375d10001808002080038f00467c8036ad8d3000480801f1b000c80807008001914366e080420348fc00607149240078080085301e6e4801a10000830ec01880ea082908700016c80b80801145056ea4823a080045d1f2780811c08092f300347880640406800092086460700002c8006038d700010080156b000a50808ca6b6e8019c080010107386081708fb100012a080021d0452948024080010f1d406c80064d7ee8002c080421f00560080460f93cc0006cc5cb800e008018370076b8803c15dc30009c080078b1449988030085ffdd000088811e,
  0xc27e400121bb7f000a4080b91b0011c8800405b6e000f0c31ec000240801d7d001f9880780fefe80030038a78009e0802f2901df74801656a6c000140df558000608227650011148060080f7e700186480c408010731e2db480720828d65000120804e0800239008bd48008080062b0035d4824c4793a4037c0800265423204841a0af23000020805f470110b480120298880018983f3800046102f0003cc057a80006080038b0888cc8018083daad00018c8056339dd00004080a5850004c8802a080099b04d2ec803207049000a80423e0002e0804c8d004ee4800e916d68000a08005cf5d012c800c441024002008047390123ec801027536401260800aa91c9d70836e141d9c002231a550005a01ed8c002608008830930508006080ca39000614806408008bd02c124800e18f8c00058080944b0069f0808c6ef2a8006c,
  0x386ec002201b9300060b6c2b00096080179f072c6c80320fafc0004208009eb1c39dc81da08041bd000598826a618874004208001c1009110803c0801a2f004868800a08024dd0f9e04803c080028d08004d500791500144d0f84005a058d5000220ea924001e080783d00153080303f5d90002c08003370045c88298ad36e802d63f2c04008a08035510114d8801a039554000a02aba0004208120170003548014080014b288d6c808208109b70056d0800802fea0001e2c8984003a08003290c89108080081e15d000170803c2e70f802f236f2ac0080080e14f006eb480787c57f4001c08012790275ac803e08a9e41000050803682316c00a08d519c002c0a49ec000c080055100e11480160800cf10030d8801a16963c00180800d21116d5c8016d9d6e80440a31888004e14a0dc0012220898001e081d0930009dc8004,
  0x8442b500015c873a6aad7001060801e01002274800c080c115000324803c080042d02e1dc80500800a7f00d6cc80160801b4f196b78800808082810002688060080047f0179788048081abcd001298800c24e930000c0a391a1000008800408004c1005a90803e2ff0e4008a243640007008008830800971001fe1002c0ede38004202cca40046580818002001f228002e202be400480c4af4005a1bf378003008028c10535c8802c07f2e001540800b0300e1a8812202333c02b0080a0210004ec806c1ac5ec0042081438006c0801433246060803c080732b00067882d20884d4000608011fb023848802808000b308001192e4029004e08000e300fa748014080b54b000824800c6b4644004e0801319006d70813008018d1017190801208020ef08c3ac80080844d7300022c80420800e7d005d68807e081908500060482da08000e304972880daa0ac2c002207e0f000e40805125000528804a,
  0x800d3f02072881c802924801de080259d00c63c80140806ae10003c4805a0820dd1000e50804605d83400c80801459001bac8028080031d004794806608038b70045d880722e40340230036ee4019010bbf4002408014d5000fb4808c16603400a22fc5700012110fbc00160803fad0054c0804e08422f90002948062209420000602561c0004080571f002cac8036056760000c0e61a80152080169300aabc840c32619c00020806cc70009388190080074597687880b642ef24000a02e8a8000c08065e300189080300805083000990801405f6980024076000001013b120000808028f7034f90803408004bd003438801a5aedbc016208025bd060890801e2796bc003c0806f9b012d648090080152b243ae48034081538f00030c80140800a8100b9148082080031d0170e88050081057f0005c8803a0809f2f00081c804208041bf001b90815c0809bf900568880ba,
  0x8085cd000c9c80240987cc008c0823d9500028c80120419200010c64380000208020e70584bc800a4be448001416a6c0008408008ad19163880ac083207500042080720809fa30003cc80146f7c7c00480801145006374801e08000e3080080f01844900040800133090900800808008051f93f0828201c84c0006594f20004808364d30000b0801e02f5ac001608015c1001c388012c310440026031498004610a7fc00483dc4f4002608016d90019f081e4898248012680277c023c080031305ddcc80160803c65001db8800608052e5009d148048080017502fdb480500800089648d048034080286700cfcc816e043a2801560821ce5000b048020031b04004e080032b00cc10804603adf4001e0802d4d031c68804408000df0abb0080840805afb0101f8801209289bd00001c8010080345501f17c8008080103f59d40c8076080259f0d261880260804603000fc480700bd27c004a,
  0x8040bd00295480340804d6b027a2c80b402505c0032082cccb000400801e10b9ec000a569a9000300814225000c308012715f440078039e4c006008006532563748008080005908000e506797d001c08007c9079e3c81400800b8d003fd4800a080543b000d2080620800dcd0072f4802a082f01100011880300a77f8006008000ad1c46f880ea080110b004b5c833a08007c32de820810a0806d7f00238c807208013f9156d588064083d3f30003608134130f1801060800151080025f09420d01a00801471100cfc804e1d7cb000280800eb715d140803c080c3490001388014093e7c700002080220846dc30003b4803e08316f1000160804c080096b224a48802002dab8002e080199901a544800601d760001a1232d400760800f5b002400801408032b7001d48811e2b3d9402ae0800c5b004c40812608054490029b480ee4d8d58008a0800397006504808673cb3802f808005f32c12e8802c0800e1718373080340800bb761c4e88012,
  0x80099b3e8260807a080006799b45c803c081064300125c8040084c1c300006c8116ae6e7800600dac3801da0e85340028084d2c057808071e100b2548012d22530001e0803bd70069dc80160806d5d011a18807a08f89f500002c805e0800aabcd5dc8808c08001cd033100808e0f0b7c000c0800f5301c704802408000970dd60480200800acf0d415c801c08059b300039c8006174f000030080102b00cea080060a608c00020304d00018081b9b90004a0801008000ad39e7c0801e030d2c003203e9e000ae0800dd3048794802e0808c5d0028c8804e0c0e34001804353c008006d894010c08008e1036864801408003357b02bc807808000a7080031d051975046e08000c1080015b230b7100dc08051e300c048834a0801ad50017a48028b7965400900a326e100000c802c022e6400343ac3a4001202bd7000080800011111b60800ad5e6ac002c0770a40022080035508004ff005491003e,
  0x251b400c4080080f006edc805c4b6ba400460801f3903f6908006080550700045c803e080015d02be58800c03a4f0002a2727f4003c080038f08cccc800a081997b0005d0800825d4e00010081b79f0009c080962e5a14028e08c298020a0801a230165b4802c05df1c00d80805aa900592c80400baffc003e1ecda0007601b1bc0096080a3db000228802028778800185f478800244aef700022080003b08004e108f16d00140e8e34000626ced8014208c4a0500002480303e13cc03de08145c7001428804a1b526400123207400006817dd40090028bbc00480800fd30428e48018c5299c001008009a9025ee480740ecaf40030a55e8402625e0f08016a0800b1b133ae4805a080049d0ef06080189554f000820800065a0bd44802608009fd054b2080a00c34200030146b80001e080cf890061448012,
  0x162590000608945e9000064802a097ed0002e080125f12f05480380801f67000f7c80300804df900764c8028aa4cfc00a8031bb4000e08003b302c108803a086ec3300009c8044028064001e0805f950100908028080008303b1008014084347b0002a88058db3858003eaacb8400180a57fc0046080f6ad0059d0806204ac24004c08045610048cc80149e7844000604e760001809680a1000010802a817cac0070082827d00009c809e08006797088c0801838ea9000d20800fd12f51bc818608013af0021a080e2246b340084161c4c000239cbb0001c09a8d8001408007130cae108012081e8650000dc862a66b4280036083a9a90000f480821f3878001201dde4002608005c908d7d8800a2b5c0c003e21b4e8006408000250800035485d01004808039af00d290800c08011e7004068801e0801ae30019d4801857372c002a0800df300499881ee,
  0x80485500b2f88050081b9790002d880060801d95038dec80a00807e050062ac804a08043b50413c8800a3973d401be76cd480012272854006608003fd501f6880280802659001428803c080005308000ad03bf11005008001517fc6f0802808001612b4580801e204a2c000c080076d011c7c806e1fd5f0004c02272802040800239014010816808000711b25208146084516100026c822608001b79482e8811c0800fad0165108012080546101586c802e02451000aa080084100485c8028cd2c0c000e1fbdd0004c2dc4c8002c03d42000300837d27000140803088eb200010091ec000080824701000fb08094080003b08001c91043e900a80800b9304dce8802c08045f5003be0801e0813b8f0011748048297b2c0040080159b07c374803c0800511af3be48098080003b080016104ef35001c04d1cc000229b4900022043d0400f801dfe4012426c0c40756083f57d00040880300800329039468802c,
  0x80019901077c801e081df27000288804404c43000821be244013e080044f00cb70801e176a9c000e08056ad0016e88018302408000c0802da905e970803a080363700324c817c1ba78401b008000ef011224805407a59c00300805bf3001cb485dc08018df0012048012086ec0000a054d440090080062f0535ec800816866400520801b6b00c228800e01d9e4000a0877807000048805a080026b3f3ce4800c099bc4004a110c6800280801df9071808809c01a7c0000c0800653030a0880063ee79400540800b470013a4803c08ee24f000054801403c86c030c080020b080029503da45004e0e0420005e0814e0d0001148012080551b0009c080127f65fc0012271518000208000b53a9d3c801601ea380012080254f01f6bc803208167cf001f40808408001cf08bfa886420815da9001574802208027530ad130800c080fe4d0003488030080062b09160880060800281080065b005bed005a,
  0x734b2c0056611ae800160821cbb000504801e16d3100044080a6cd002558801c0800d4f001d70807403f26800a602f72403f26b0e180072080013914ab9c800aab08a0003c541878002c080236300275080060862c030001fc8040021954001aa9499000120dabfc0046080004f08000bf049921000615e7cc006e0806fe30008d88004080479900e85080381ee0c0009c0a7b51b00000880642f6dc000360ac072f00000c803c0802d610565d48020165a6c001e080616f0003208072080218505749c81a22f6b6806ec1cfba0000a1ab884000e18ee90002408009a9052d0880121ce2840010080035b012dbc804859b01400260d5ad80048080253d000938801c080206509dc80806e0800aa90b13c480c409161400360a155000482560200002081bab1000124802e03c240005c080356f005438803c2ecd90005e,
  0x8006f7681198802c6d7c6000160801ff315840c8054080319f02bd948008080178d01a1d4802a3bcac8003c08037f101ebf08042080422902e70c80280276b4006c835b3c000c0800ed500c954802c1df2dc002804f4c4001a1920d0006c084f58900006880341a3b500032a5134c01ce2485f001ec080a12f00573881da3d2884027c3a8f3400100800137014c948030080013d02889c801808006fb0199a48012164ec8007208000c72ec0ec8056583b08003ab04e64002cc66c14001607fa70001e02d0e4001808547eb000264801e080dc31005ef8801e17b35c00b40800eb90050c48078080a2f7000c3c805408aac4700009c81c4080179b000a24802408066b5000a3c800a0800043138be8802c0800d8d157c90807cd39f680006044bd400ba02983800320800f7f00512c808408003712419fc804e67ac5000b8465ea002ee,
  0x2d1c4c0006080068586ac80806a080016f25b8c48056080021d012700802ad0c7d400061152e0004c0801f0d0a3f388030057d9800240801aad02fca0805a0803139002484801e081070b000450807a0801a4d0334dc805a08011e700d688801c3684f000de0802f0b001cd480141a2ffc02bc458634027e0803143002f38804808010a5008728802a089d7e300002c82dc08046e5000724804e022700006437b19800086a39e8000425356000060800c95005e7480720801273245790805a037ddc0008d24694007608000b5412f80805c05ce880012080152b000ab48012080032b080380800a353a3c00380801f4b03bd2c8082245d78008a0825cc00260497c8000408003c708005fb004a71006c080030110e408806c0f3de0007a08002870347148190087e30700005482cc0807853001214813604552801080811ccf002fb8826c031720000c1aeb280028,
  0x80756b0002b480126f3cf8005802e8d8004a080125f001264803a080cc41001170803019ee70005408011150052c8804a0349ac00040d08fc003c4b159c0012080038b08005c900b1310048080008307a340801e0802eb70080dc800c4b0a44006c1bd2fc0066080284900079880360da58c000c0b12c400480806b23000f6c801e080094d007908804eba354c0002049018002a08e574004e08038c9047c08802e081698d000e7c800208001a500c418800c080045d00a2b0800a091c5c005a20782800b676952c00d647a9900434080c06d0003b8806c9ad0f00046b48e74009605c118004e08009ad1327d4801e08251d10003c080e00821d0f000100809c080035b07bae8800c082e1b90000b0803c1822a8001c080000b17bb0080ea0800a3dbd4434803608005d50a074080ea1cd03401100800101080013d2c067500287d117400e6080092b01f2108012,
  0x80020903a5ac806408002510061bc80fc080402b0216cc83fc0800e3b01602c80420810c1f000738803ca64f4000de0860cbf0000b4807824fc840002090968d00001080120803cb504b8fc80b21125480002080007f01ecbc800c40088c004e08f5567000050807808003130cefe0801c7159680014021c80000608098fb000304801e925d78003004103802dcac4ce0005808001c908002690114f100424b930c0078080271900633c802c40e8d4000c9b3384006a083ce80014022330000a08034010015548096074c700030320f1000aa08013ed0cc9948006084aa4d000170804e08021dd02447c802844583c006c18db84003e080025703a9f080e8080076d003180810a02c59c018a080b3a5007ab881d008066070010e88072117eb4002a084f5b3000080801c0800647004d288224080017f00a00082b2523924000a080004308000c50b95c9000c0809c490005708002,
  0xbfefec001a1f5a4000180800ec3301190801e819704000a080526d0006c0801e0800f6700270c800e085738004c08000bf3ba9f08012082503900009c801226bf3800200802a130020d88024080025f03338080043e0fb8003c081cd1b000900800808004fd06923080f41d14680006a1276400681b907400dc08010f34c4e448140083c883000584814e08024df00eef8805c080009d2305a081a23155f4015e15b56001140800257017f1883a00807a9b0002e880441c4ad000480210e0002a0a478c00280808f23005304807e0ade80001e3830c400540ef2d400600807b55016404800c0832a9700006c801e08b66fb0000a8801208098cf00fa14808c8c4704000a47f1a8000e140bc400300800bc3181a84807808011c303e59c819c01c92c003808006d397e9c480a00800b9b0065f480c608002331c17d8808c08009a9014740802a082aef300071c803c,
  0x8000df01d310806c0805f6300034880aa080026904eafc80ea080047f0193f0801e03791c002e08007cd0118c8800c0800949003cc080c0062f4000b008024f5000820861008714830000c080320810f3f0006c48016095d900012220eb400620b510800220800b650366e4800e034b08002408004d5009ee0801008000890e2e0080720800e5900b424810a020be801980803a31000d78805e43a55c00060804801002c70802c080020902b678801608322af00005480440da62c0006080026b0cf27880107472b8004a03188c002a834b90002a038a8c0100088333b000054801a080473900035880a067b40800fe9a744c0040080112d336cb48006080253d0022e08014080748d00cf3880287e895800420805f5d022ddc80140804c1b0058e48028080013701041c801ec6c210009c080003b080006b1115e9004a081790500054481f00801a8900fb7c82de136f4803c408011e70222008006,
  0xcd0e4004c080701f00051c801e080013300dec080546ee18800320806bdb0017ec801608a1f710000a880180800283735e588042356e44000e080044fbedfd8807c254c4000380235d00028081f7f30018008050080112d3247a08024087ff800460801583000e34803c06fec40006099c78000809ce7ed0000088018080535d012c8880780801433022b688012080072701efdc8048554f6c004654c8e8010408096310012d081fe02659400fa75d560002a080060d038664808a89c5c8003c415440003208000df7ee594806c0e7b6c004018591c005a080c3c700039080bc08217e700036880580804d8d0016088090d7aa080026080857b00020c826e08001f301a0a081586d7a5000040801ad70e7a3880020800ed10028e4803c395b94000a0801877176c58801a03a28c00464800003669298801208010930041f480de0800493133f08802c054ee00058,
  0x8000c702fa60802008000e31c37208004027978032001bde8007e0801f85017714800a0800c070e620880200277d80058bd1488024c08032f30021008444d0c9380008080279d00b3188088080254f016ae88030224118003803ab28000a0800ffb00282c800e028f88000a0816cdf000534801440a05400a208018c1000ef8800608003d13b2dec80180800a7b01743480280801733011334803635c2200020025760001c0800ed1096678800e080946300430c8030092b3570000148096a4aec0010c0800b1594345880ec1dbdb0000a0f8784000e0839e00016080d1410059c48008098fb40084080050b09437c8012080055d01b488801e1000b57006cf480160813d930000f0802604e1b4003408485b100003c804a72f86800040800883033a8080c8080028d0bd05080ba0bde8c007e91f280064c13b4f8004818a1b8002c0800b6f010f008036,
  0x8003738c5434800208002d7803540801802ae50005e080015b0257dc806e9f1238002868287800240802a65000a2080182c505000ec0a4888004c080e8ed0003c0805a20781c000e080a3e50001f0803609a845d00001c803608010af004418803c0802f270084e0803a0c150c001808c0c4007e14b6800048c4221000321494f400060800a970083808046033864018c0a93ec03140ba6dc00ca2857e0040eac1c7c002a03b6d0000808002e30a02a0801202cbb4003a3b8db80002080051b00440c80582f01b400b651aec8001208006d903a204800a08d5833000030802a081b473000d5c80086bd5cc001602b020001ec8544c00488659740038080ed37002534809c0801f5100115c801801b13c0028087084003c0a6fbc006e3819980010b23548003808025f90262788094,
  0x8009fd001a6880542cbde0001c124c98001e05091c000c0802383000f248050080074b03abdc804622b4f8005425e0c0003e080121d00b6bc802208003974d5c80801e02e4940030082e37b0000cc809e0865a8f0001b88076080141b00465c800c0800161080025100f475002a0b50b0051c0806d3100511883d20a69bc001a08cb03500004080124bf88c000c0801b050c0374804e0805683006d788006c47dec000c03f46c00120800ad90a3fa0802a080f2270014b4805e0800d21003810804e044e5c0012080003b31e9308026080345500b54c80060814017002d08803c081ee93000f80801c05da6800060806ef90007ec808408003b30c2a2480500800509168b2c801c2ae8a400500810cff000434801e0801f4b16bf80806606115c00120dda70006004b110003004bcb0029a1b4ce4053809521910000248038261664001e27f1a000e8080032b0092108006,
  0x349cc0082080003504639880180800dc9007d88803208034bb01fb8c801c080d69d000a5c80300274d4008002b864005408009e30056bc80a008004d5007fd4807e081ab090003a880960848f4003c2be12c000e080357d005e28804e70059400b208000e3080078d01bd09045c01bb1000900800199018450800e080ccd1000fd4801208069e3000af080360919dc00720269c0002207c7c401160802c810072b080460826e7300038480260801837000a48801e09db44009024a1140046096e700078080048b01b66080020802615013d748024080076100fd0c80340720cc0006080035506bfa080fc0a273802f6419d7c04f0080169312be4480265054b00018089ae0004c04a62800543488a000b4204c18000608005c9d252bc8044080762d00e3cc8060080406100dd1480ba2fc510004eccd9b4002e0801393003888800e048734002a,
  0x806731005558800654c584004608055a90012f0806808008210027e08046080103903495c8036080c24b0001f8805a0800c73020b8c810a0fc3e00024080a3730002d880225e5b7c00667c2d3800800807ba9006d18807e080cce9001484814e08042f10428d084140834e9b0003a8806e44ff5400b20802f6f008598805c08008410c523080060b80e4008202f340004acda3cc00343377c40024080099b00201c80aa04cbf80126080061f036d24818a1a9c880036331cd40032080af990010e880060c251c00280e8ca4000e0ea5000010080fabd0004e0801a080122300b084804608d842b0000608006080050b428d6c8008080552b001fb4805a061630018a080467b008c4c8038080366d06f9ac8196551be0006e086fc6500010c843e08016150033b8802208078a100332480cc0801727055a048084080007108000d33eb0d50098489f7400a60801381003c1880980800e71007648801e,
  0x2bbdc001004ba44000e08351ad0000e880ca0800c3161f5e480120803c010178b08048080058f00672080720800151159b4c8036b003d000200843511000190801c082fc95000288806608024170674948012080184d118ff8800208003771b9f7c8078080ad4001c0800a75015dbc809208009890041f880d008052450075788006080177720901c80065af06000240800233006e28804408045770015508018080035900976080a05114a0000c251c580044097f0000880f2d900072074ab400440800f3102d884819c0ada6c033c05ace403de080008901b0a880022ca044000608009551f7678803c084f361000310800a084285d00009c802005279c00663f4bd000280800f6b4036e0801a02f614004288f1d80030303698001c08277210004b0805c08002510f3478812a47a144000e0d3618001e08052a50026748004080232f003504801a080d2a70074308054,
  0x1d3ac004a080023b737a50804c0800b231360f880363e45ac002a08000c10789d880140802cdb09fbf0807608020770009b4807e7f3878003607143c000e020980002e08032b7001e0c810a087413100017081c00b38b0009c1b75a8001403a01000721baf9c00762bce60006c0801b9100c168805c08024850129d080120abc7c000c07871c00a28175b00006083942b0000ac801e08033cb0496e880660347ec009a29e6c8021c6b14b001d4218988012c9b025000b676c9fc027a0805243000e70800e084825900040c800644d1180018080dc6f0077f8802408437ed000290804808127c90001408082080018500bf048066080003b08000b557e25100bc0cf00800760801c81001ecc802a080c895003a98801e080766900146480122d3d080014a82150000ca7361801da0c77bc006a6d74f0026c40e188044a,
  0xc6c840004a0cd094001608018a702100080120814495000a5c801e08001eb080050b007aa1004835ad50003c0b7348002c08094690025c0801608311b30000b480360800449395e988018080008b08000e332821900660814f21000bf4800e0820b970000b080420a74f4003445db3c00122ef680005401c6c8001ec83094009c05283c069e0f8cd8001e0653a40040ca30bc00aa0801a7b1b39c8802a080035b07ea54803a08023dd058d10806e340a8c00100803325061a0480260a05b800100803a13005b98801a08020ed0699bc801c02e1f4000287ef48001c08024430162c08008032690006608004cd003154803408024190011c4804e081276d000ae081020e7fcc006608238eb00015081ca03fa0c00840800e6b001a8c806008003730043b4800c1394bc00a2082948900017880b2080034712f96c8008415f040114080102502f8cc816c0801ef70d15a48330,
  0x8013910262d08064080023b1d51e88024080122b018960803c080011900da58800e0802beb0152ec802e098f70008a33fe1c00086f8a74002808bd55300003c80300efdcc002a05de58004411854000460818197000ccc81fe020e08003e463994003608001eb2c57f0801208e4a8100001c81500963f0100001c8106063d80005c057188001c0800a670728d080480807d630018008008594d90002a024634001e19b8e0004808197bd0000d08040811e9003ce0bc783d000004808a0800ce50254e0805a661bc4000408002a1080cf48018080082100ec1c802a0802a2f06afe0805008014b1108c4080fa01ae8c016a913d3800a2024ac40018080363b000d4c800c090e5c012c0423c4001208009f78f37d0802e0800503003f6c800608b3063000078803001ce1800487089d8000c025380000c061bd800420a779c0012,
  0x7edc8003808008c300b018800c1b4fc0002e025944007408011a1189d84804608003e500741080060811abb00210c802008068ff002d1c806a080aaef004ef0802008009a301e7d080342fffe8006208007eb00472c803a08030a9019470804a360a6c00820802b6d01d6e8837212ca74003208037ab00ebd0804608037f706105c801a08347d10000508058082189300072081a0093bc0b000020812a083648b00006c822e080130701c4d080120803daf002ff48002080236b000ed88022045714001a08000e53e66b0801e079acc000c0b7b140010084f441000114807e08012cd00a860802c08030d70041d8807e080475d00393480220800061067f088006080346d0004bc80c80829f401f209e33cb00000881b608000290adbc4819208028970074088070682cf800720928d5f00000c8054598a4c003c38d86403bc0803a6700043c802803ecdc002a083639b000708800e258e8c00100553d40026,
  0x1f0a4001237fc500020080009508000f13f1f1100049db5580060d24c6800444a92c0005e080091d03ee14803e08e3e8009c080013703c9b083900a64f11000010800c080055d654f08803a095bbc0032128bc0002e080229f019554800c0355d4000c0801669001c8c8012080033501e690806c0a0d28000603addc00060849ff30001e08012b0c244019201f33800e0080acf1003ce88154a0b21000c8a7e960000a249ccc0060024cfc00c608007cd03630080020822bd9000cbc800a10000b317086880a466d220000a0a3d9400860d0780002e080033b01e72c812008000a308004c101b6cd0218080046300d3b4806ad06c20005629980c008208064430071708008080cbb90021e0804c2386c800a4080fff1000340800c080005308000bf21c20901562e693c00d0080a5d90001a480140801525273cc480be1243c8013a789f3400be,
  0x8017ff28f20c802c7aa95c0006080072795d980805e080063d4a6e8c80020b1ac0008208031b100225c80320817711001f48800601e8d402c80800599043284804406b8b401a4082ea3f00080c80480b8c9c02d60437300070064f50001808002a1013c20801208001a31f455c803c09ef04001208000672a5ee080480383d00008080077902fe40800424ea480062093dd77000034809c0800481642bec802e080008b08000ef01fce1002608002cf00c4ac8196080025f0595c880200331a800040308a0004403b728007008050e3000a08801a349c0c00180804e8500133c802209e190000208000d309a18c8046080245f00708080a808004e1048270804a0802d49047b7c80880805a67004944853c114bfc007c081ce9d000444800c080020b007e6c800608007510aedf880720808617007df48030080cb870016d4808a0ff9600032080760f019244801e0800611025d00804008002c512d3808006,
  0x4ea7b800120802ae3005acc8044063fc40064080142100387c801808001e7080026b01968d005601a1580120080384b0139a88006095947b0000348240055dfc010c02e104000c080005308000b507146d00fc78bb74002608026150039f8802a08000a701bcd4801c4b6fcc001e0805a1701077080180847200006080049d00632480189358ec01d02fc05400dc341ba4005a0809463000a98806874ead8011a1a33240006080bb6900318880480495c8012c08755db00002081ec0c01a80004074100001e08001eb02a3fc811c081c85b00037c801eaebbd0003c08003b9006148801c0358e0004e0800d7900a74c802a08001672a9270803c08096a9000348826c080085316d5a0800c047668002a53f374003a0800ceb778c8080f808012df3b1f5080660c0c2c00fa080006b08001af0a94110012080033b00c774800c2063ac004256f010005a0a1394003c,
  0x7f1700030080228505c3d08054c07c0802640800757002220801a08002e73f936480042bee34003808001611385bc808e09982802ae080187f01256c80160dc230000c032da8002062b9b8018605a0ac029a08c306700002880ac0e8f2000022c7f74003a025728002001f3b800220800a4901c224805a080025908003010064b10002a9928c003016bb6c0034080010718bdfc805a0800067041af080120802b99000c0c806642c48000120803e8101cf74801401b30400460805b1f0229f88018516798002ab5b14400060800dd33dfc9880e6433dd400460800f430102c081a4135ee800860800a9909dd0c81900803b5304ddcc81ee03f790009a087397f00006c8060141c9c011c3856fc006a22e09002540962d80028080416b044d788042023fdc0044080035f176ef4802a05bb58001c813ba0009c,
  0x80474b000cb4805a0805855004350801e084b9a700024c804808022db022e84808c080006508000e522667d003604bb0000040809b9f0002b880240e20b000141747a8002808058f1005b0880260803e0f0065fc803a08000dfc24c7880960800aa90f5d0c80780805bd5009b64823a08048b900b478810212bf1c0192080003b08000c705f641002c0801d750066c880720804d0500eee480960870867000058809a1165740336025068002c10ff6000900806485003ec0806a0825ae30001d4801a5a0d78000a02ea4c00da08509e9000070800c95bb880006516c4c005e0800fa100abf0804437fb3800243134c0002a1ceb840004080060d00333c8026a02208002e0802b130009cc80aa8ef94802dc080141b19a23080ac0800e9b0270a8803e08039910069ec8022080078b0085f8800208012b307bafc8004179d240008040564004e051d6000480800c95001490806008001cd08007ed00c1310070,
  0x2289800247765a00016080046339e4e4803e0300c8005e0800133034f2c80a208116c300034880120800fd929b44c80d4082d79f00010481660800119020520800c0800d13052008800c57f4b000380814665000ec080640800265442068803c2761800290080064902506080e408063eb007228829a020a04007c08006c523654480020f25e8002808001a5390768801e065a3c001e0800683002ca080628cd1ac00100801ec100081c805c0beb2c001208003370322608004b73b28006c08000670d8900802a0801ae30054548056080038b04460080fa12c2c4016e062b50006e08002e70df3dc80360c699800b445fb80002a2701b40018044dc40022080041b003ac8802c52d3e00076577ca400bc2e51cc034e080015b00b060816e08008f56cf82c8124080b5ed003f24803e0800c2f0074c08012080ac40030453724000c08022ed0028548010,
  0x5b8978005a06e97c00c6080094f00dd5882dc08096fd0001808104083188006a080010f08005c901d4fd00080b825c00780808f5300019c800aa1f010000e080025f4f6cfc805202d090006801cf000126083a23d00007c81f20424f001ccb2efa800080cbfa800464895dc004a10292800240800c31001640801045b520003c0800f67008988802408000e5112920806808000df0308b0802e08006d900b2d4808c01bdb402d408000f10af494806c1063a401040aa82400b2080567501eff0807208682f70001d48024127e240018324ad40032090c05b0000108018140740000c6cd4c8004e1d9b6401540801d630011f481282580a4016c0a1e2c001a0801741013fe881c0022848005046605800b4080211301348082dc08004450eb6a8806001ac4800221bd3bc001e081b3530001988044080042d1aa100800c,
  0x80c149005ab480f20231c8033a080058f00d884810430e41c001e08234710008308024085c5430000588006080abfd0001cc803a44fad80018080dfab000738803c0800e575f25c0810203cb04007a4cf6b80082728cf40002100013d0632c0807208032ad0007fc808e0800161061440800c9dbd0800560499cc007c081260500063c80260800b5d2bd8d88040269f28006e08f619f0000448010081297f0016448048085b46300009c800602b56000200834c730000a0801e04dfbc008e1a90e800300800d0f023d48808408006d3037c20804402d578003aa89b4c0822080748d00df2080260800fad003d64804008176a70018b48024034554000e01e790001615629400120839a6f0000608038080014b0ad210801e08006f701d974804008006a1098fac8008970e140012068c00002408027370013b880040801169029a30802008111bf004e70802a01a8dc0052,
  0x80031d018ff4801c04fd4c0114082bbd9000054830608bab800f0080185520f3b88192080c14500096c8026732638005208000fb08001370f689501d4080bb0900195c8002354f380054080bcab002cf08034080006102c8088068082977300045880301b6f08003a08002ab18dbfc801808220270001bc808602439800cc0801e8f0157308030225290002808006a1061bc08018c4be7000686e5ac000100807825002be080380897b0000c03c4480006080259f04571c800667e2000154047a4801dc080325d0217a08252614b0c0064082100500039c808a08047c30125a0810a0998fc00ba08054f70032a8801e080150b0012148010175e6c0044a1d64c0048080a105001d7480e828a09402d80800e210134fc80040409740006082230000e08032ed023a1c801e080f937003fc8801c080115f04f800808408013eb0e9dd8810a94a8f4014224e5e0008a,
  0xc8a48001a26e51c00364fb09800121afb0c000a0cc2a0009e0803d2101e244800c08077ef000634801e0818d1f0000b0805a26d6d40006806ad000100804f0900711080380670c000f4081880b0002288068080263b0469a88022080277f0110c4802a0801c45007ef0807208007cd00bae480560828a00100080006108000c13629a100501d5c40000a080b8c7000654807a08013df037b888016036b1c0014a89014003cb1a874001eb3707000580802a4f00090080380c7ed0007801a1e0026423598800cc080033d056bc0843608033fd00246c801e96ba78004424f4f00066084370f00030480060ff008001008003fd11ca78803c080a76f000ae080240826cdd0008e8800205f7140016080055d0e6808803808042230016a8800406735000ea0848e5d00042c800c629db4005a0801d7500e970805c08027a70b48688010080040f047118801a,
  0x6c7cc02460800d8700d6888004081db7f00009080180800a210036c0802a08013d90040ec80020800bcb375608800608e2f0d00007480040804783031f44803e080184903b578811408000c10800335027fb100401a25900030050070001a4a4a7c00d608000c51703d0804812bd60013201af7c02ca083d2490000a8813a080955d00019481125d87f0019a080014b025c04813c12396c00560837b89000268800408003776f885080020adb24001608009fdaf7c40801e6b64b4003840708c001008001f309b00480ce088896300011880040a8c90002609aaba500001c8012a929a0006c08009ef017108800611269c00220806e9f0004088074080012508fe708004308c2801b01e37c801d6125fd400640802b6d00d6ec8002b415700034250ba80032131bfc0036039218031c18a80003120801cf3001284802a4f0bd800026b38940046,
  0x802e8501aba8803a0822d69000e7c80185b6884002402ba4c001a0810753000418805408356d10001f080240800067080025f12ac490030042188005a081e77900029c800a34d2200038628fd00036080244d000ed4801e3a80980042082a7ff00031c804023bd64002a08000c1023f708032080864101424c803a08001eb019e48809608319c90004bc82960800cf1016ac0831c080009510f06883383f47680028083b38003682bc3c00240806a8d00d0a48008251c6c004608009492151488056023c3c0018154bd4008245568800420a28c4002c089c11900001c801c5d0f840066074f580008216f38000c28c330000a0800529070434802408045130008dc800e01fd08001208072f500085c804e2ee69800360801eef000b6c803008000ef0311b4800ac36798006615b55c028204f33800440806ddb00026080c608000d3249f148288,
  0x801613020f88802608013c316957c802821960c00200800be14f714c8012083ea430000c880305e001802bc080152922bdb080d8d799a0000808009c7041270805808030bf02832080b42778d80108925ea8036042f3a8001408005578e6cc0801e089f5b300001c803608000e5726268808478b5700042080031300c56c80dc69ca44008c080011910f66c802a072b6800060800b151e3d4c80700f1fa4000c080010d04a6c4802a082a1450001508074080138b21fe0881360890a4500003c806e0802e6f015d60801805f2100012080a41d002b24802408000950905bc8064080b2c7000f6c806809027400de04a770000603bb3c0016472a88009c080043f0081008168080008b01a8508272160bc403ca07741800ce0918e2f000014801e0800161080023b039261006c47774800160802af10472d4807aaf0268000a77271c0030042cfc005008012b510421c801e,
  0xb2e518002a3688040060085588b0002bc800a0800761003660806202e21c00ac081e5150001a48050b48444000408005ab040a948060047874001e01b120001e36f2f4000eb14dc8008203b10c00601a1f6c0080308efc00188b475c00482f3ffc04c28eb140031604ae8c00aa080059f0082c0803a08000e91e3ad480c8080ac3700382c80360802ccf01607080240fa528002208007cd1f1afc803608002dd290c88803c080039708a720801a06145c00040a28ac00201196e400160801697047ad8800c080051102ffa0800e269aa400b408007ed01d2b48028080051702262c801e080049304c0b0802adb3f6c002c0270040054410d94014e08002f508004bd006661022408067510002a8803a850f4400b602c998005a0faf3c003019af74006008014b10020ec8046080142f0091088102db5bec0096,
  0x23c628001408000ad08000ef02560100600767c000220852fc00c01813a400440e912c003408088a50001d48062026cd80028644e08000c0808663001da080421864740002080011596f658800a2177f4006c02f2ec003608034bb001380805608016690051a4808a081257d000f408040924cc002240800ffb02541881380804a8900266882e60806d9301bcfc82a20845c350001788024080432700f490800a080028d06b93480068fb0b000500a6450008ec73e0c000c2f12940024080018518d0bc803608085db013008807e08a94a10000b48068082ba5d00005c804e9ad720005a08052ab0011548208080044f0e1dec803c0800d2100681c80120800125515f40800e2507d40006090f1f5000028802804f1280066084009f0000548170505a8c005427127c00e203e0d0000c0800199a80d3882d00f8ce800b67007a4000408015bb0ea57c80fe,
  0x973ac1000020807008001c10349808086023cfc00541b0e5c015a0800a6f2f99e8803e1b4ff40084080387d01a5b480302b550c0022379ef000120800a7f010044806c08000ad02097c802a081de9f000120803e2e50bc003a080c19700027080b0080046307f8b083221c724401340801093001034803c080df5b0009a4804005888400800800ad901511c803c803b6c0016081a737000498803008107ab000e8880143419800016080307d05be0c802a0805071001b008042086bf9f00003c822a08003fd2c4668805e66dc8c0110080388f001c8480040936097000024805609909800340808b0002016865000240800aab006518802228d784008a10f050010aa1c3440064080de7d0012cc800e0a47c39000008801c0805383003a2080862e43b40154326d3c00800800dbd003e0c81c8082c6dd00089c83b808002ab00a794801e0775b0008009eefef0000108004,
  0x3e4c88001c080b443005fa0805008039230035c0807c08067cd0014b8809208006c5080075700355d003a6a71f0017608000b3080034702ffed019608000d39956e8805408010930065108002156b9c001c0208ec00020811f8900137080220545640084049a34009e0800af3017998817208015cd00141c81aa024c300126039fb401b2556b40000608051cb0010b480060a0358006c087b58f0000d0808408224f50004a88076080076d004adc80d26f1f3800a8587898002608001910179ec800408015650bf93480026ee9300040756ab002fa0af794002007e794001c080e357001284800e0560f8009c08000e50800119109af1008a02e5bc010005c31c02ac08122b30001ec80f608008e90041588044080049303f05080463d371c00260801085001e28805a23030c000c0878bfb00005c80420800409005df880360806fcd0021c4806c09833c00ee080010f04a1d880a4,
  0x7b600005683261c002406f60400229c8c5800f208e872f000064813807047400a2080032bbdf910804c08002c501330880120801ec500f3cc801e08f89b300004880c00807b9b0067988002082ddf90000c4856a08069d3005a20802a0800af12404dc80520800b3f004ed8805c0801cf90008b080460800b8d014afc803608098c90003788006daf4fc00900800b1106905480ae1ff830020608038a7005adc804e41d9880082080011509021c801a186830000a0804c4b01542c80122fe908000c0800061057480801808075a7008310802408006f70c856880420802e3702081480660808ee7001398804208024f7004bcc8074065b0c0028080024b047fac802c1cc19c004808007d371fda4801c08001cd0b7c6c80f6a6a430018e14dd940172033390009808012b30039408024020968007608046d5027e04803e080076d015e5080462dec7c003c7b75b4003203eaf80048,
  0x5262f4003c05a814009a080110b4bdab880ba0801073000e94808421dcd400140800d8d010d74804e080ba410098c88124080519700cc608270082ce010001808060080023b08002590128410428025db0015008015f72c6c308018087560005a0803e09039b6c804e0801db7005f9080280800065080011b02dc01005c080476f00d8e8803608002cf005c0c80360813ceb00077080460761ac004408014210158ec8016127ef0002a1450ec00060803f4100a5f080120800d812ae934801802a65400020800dff0024f8800608072a3005384805e458bb000361c59cc007408012310019848010080004f56b47c81e0b6e734011c0800f29001c54817807b78c0392080024105c450800408002e30a21c880380803a510025b881fe37d03c00300805c5102c3cc8006080510d003190800408010af002e98802a3cfbdc00443c6d9400820800257a5c6d8800c1017f0008a081f4cb00018c80087e9adc0016,
  0x327c48001a08006f73f9cac803008a1b370000d480666ebd0800183d0468004202adfc0006043648003408009f7452700803e0804483003b6c82920800bc301062081a45348880044061990006c553c1800540800b235b87308034082d01f0003d8804a82f00c000a08000b308000df063301003c080002f0800067061e79020c080027758f4b08100b73a50004a08ce3d500001c808a02eec800ae08000b5440f2480460804a0f0026a0800e0800ce500ac54800c24ca34003c080033b02a65c8082337110003c0802231003e588036086a8cb00009c8030085e9c00380856c71000034812402664c03ea099960007408009f5119ae88060080819b003cb8802e080074b088a7c801e0802f4d002b20821e0808c89000f34810e081fb31000e4881480806295000258804849ea9800480803cdd00a4b8801a0538f4001208052c9007dc0800c08059db000578804808007cf0041a8802e0800829007af48014,
  0x3106400420a29b800160a12bc0044080652f00035c801201e4400016080009708002ab0e2c5d00f0080051505a7bc808a08049b50011a08014d213b800607e168800721945b4014e613ae80044080018d1e0cd087001ea59000204cee5000420631b4002894c79400020800f3100312880104830a8000e2e8eec001e0396e0003c0534380030061be80030080163d21e2288018066478003408a4bc900003080144d0218002e08002dd11ed4c81ee080b165000ad08022129edc000208006df002198801606bd240012258f78000c1a4fc000480802bf307ca708342080821f0066fc8054318fb400200815db10001dc811e0800d6906b23881080807b3500046880b0083bb670000c8815404047002063115e4000a08089d1000db080200808333006590803c02271800a0052ff800680806d610012688040,
  0x9c177c006632c1c0024e0805c4b000ba4800c066c04003a080065b118b18801e68633400180831ee900024c809608039ef000d8080143eb4d8048608030ef002c0c8012080531500af7880040804eaf008d608014056188002418d67000163189b400660843ebf000108801e3e09ac007e100001308000e310d881006c3c3a38012808052e500a568803029eb080016144234007e0800355255f30804e1f15d4000608034810559c88018080006b07822880600800c61008c588054022050001408000e308d038802a0801e0100076c80d0d15a1c003208027950c0e30800a41d9b4006008403450004bc81da080062f008ec8825e080028312f33c847c0800e2104886c80284f6a7c0044082f39900044c805203961800200800e710104d8802208001f30ae2ac807403d6f4001e0800be100559080280800d4f03ed60807408034d3013948804e14b2bc00480804a23000dac8018,
  0x801d99107eb880460a0d04002a080ede5005568803202bcac0018080e56700101c80460801517004fc880020213a400483523dc00760814e0900043880080800c1126639880b40802a83000ec0804607a9ac012208002a508002ef00b211015a0821451000354801401e7c4001006b63400de0df428007408097b1000ef080420800151a317bc8004080023901adcc801a080565d0015d0806a1d3ea40002080001f07e7a880660814855000dc4806a193368001408083ed00631080ae082f15b0002548058083f93d0000fc825a0806db100a5d083e413bc5800520823927000a2c80025f7640007208406fd0003c4805208008f506a518800c02fbe0000c0800e4b0a68a8800e067aa400160809bcf0003c0801808b0783000090807402834800f401b240001e08000e9027d8c8006529c9800841c419000560800de53ed5e48018047744006a0801a110534c0800c0811f750039a8804e,
  0x8c06cd00002480860827c49000098801e6dfaa400241bafcc000c081e7af000adc802208000c17ccea880060f9d44002c0800ed515dcb480b83720cc004a0a9610001c08002dd00bce8801408009f50bc93080460800ce300369c80860801ef7003518804e4fd714000c36ea2c0072080017b05f9c080880800a990b4b7080740809bf9002b488160080ce51001038804408009a915590080780810aa50007d0809a0502d400360800e950019b084380ace00033e02329c003c182b34003608002c509bde08010151c8000140803e2900078880600949d8004c022b00003c080160f0cc58880543d81e0001a0aaf3c00280805617001af4812e779b00006c080199900ffc8805a0431d4002208000ef0b41b08006081594d0016bc80481440e40056080010d0158f8803c0f75b000a00800dd502a2d08540083d07500009080f80803109012d408070080017b080023b01b7e10014,
  0x56d3000380800dff005120806a082ca1300042c800608000b308000e9096781004a0800d13002bb4806c37f18c01c23daa5002b2080c49d00050c84bc080661d002e64809c0226b40048081a4c7001574800c0800593004a4480b2080118123d03080120800c3100ac44800c08b65c00241e522c000e08000430a3f308016032b740018081b5bd00141c801415d1fc0010080023b025bb480420800049092388800c08008f900bc1080020952e400181cedc4007e1561a0005eba56ac000cb2fa34001808040eb000ad480360800e9b0039f0800e876ed4003a46992000480806caf000630801e080011502b614801e08002f915bd48804208009230046bc801a08006d313bb60801c05c29801a408005c9006ba080840832a61000138859408005b321a470801a0d058c0022080284900c7c8805c0858a3b00004080224787dc003212bf08001e1606c400ba0265880022,
  0x85d08f00004c80ca08021c101c3e080f8080139d2e615080700809ea1000690809008002810522308080584b30002e3e703c005c0801a21037fb4805201cf3800da08010030037dc803408001df06b49c8078cc8a84001a08040a30007e8801e0583b4004c08e6ad90000248042080ac39001fe080200800821007a2081b65bb9f4011a05eb4000de8cce84021008007b546a60c83360804d95012c88802403fbb0003a080229d021a2c802a4920780020029db800be08007c900f41480f2426668005e40eb1c003e080035b17cf50803a0812973000144803e0840f990000a08034093148b000018800c583aa0008a1396a400120800827022d58801808022390023b880440b1d1000ca0944cdd00002480440c64357000004800c18335c002e0800287046aa08018085ca6d000030804e08031b1000ef4800205c1b000c408000df02ccb880e402f100000c08013f33b6898800c,
  0x8011d7090c90803008008db00a2908050080260b0da63080166bd7bc004e1552c8018024ec28028a08000b36dd89c8012045a1000780852a000840724d8001243786c002a0800acf01cc60803a080e8a9003d2c8054081d4ef001674805a461d30002408291f100007880de0ee8b400ba0800833034608806647ff040050405754005806dd7c000601adf0001e0801525098394800e024508001e08009e300874c804601c23000140801efd00080880660800ec3244fdc8082080881b007968802a080132d009e7c8152812ae000d0043980010a0803463001cc483100319bc01fa01b608001803b8d800480269f8004608000df058e6c801425ef2c000c01ba64001ccc25a4001e080043f0cbfe8803e080007f02d4f4802e080ed1f000480806e08000b3337b5c8036080018d01b3b88076080059f07416c81560349200056,
  0x20d4a4001a08001c100c76080180805d17004ff0806a0819fd50000b4840808009a30b508c85280860c170001ec804410f234009654c0b800480ba8c800521e1bfc001a0801f01000820801c05968800020800e8f00698c802a0800ed500563080280bcb80000808084f10064f080286b0b20000210f67c003409e454001e02f8080024080051100933080082109a0003c08042050104a8802a08003b9006284801801ee6c004c0f288c005c42950c002408016f90080bc8042080299b00333883760800029058494803e077c60003401efa8000808030c70065d880160801b3700dfbc802408048cd004164806808396eb00004480465aa15800149dcd90000401bee8008c08bdf890000708048080098900d48080fa32571c00c20d0738016c02fbb000320807b1900564480220746e800626cd84c020a0807d1b0001f080d0,
  0x1afd9c02f046b854005aa096d000a21fe99402b8055d8400720a1332f000008801c2f3880001e08013870872f48060084b10f0000e4800c081082f00021c80202b14dc000a026ce8006651e994001808036b904623c800c080a75900227480540805d31000c248134080636700334c808e084ac800080ba4a800240800593106e8080be0802c0f007dc480ae08021af000a988056cbbd0c016c9ce8ec02c425ce0c0096080025105f730802c17d8f801c02202d8012808003ad017a388006080020b00949480360a153000520941c4006c0819883000204804808009eb67a91c8138080c71900084c800c08011450310a4801e0804261004e00808030410000420400340054080033500ecd4802a044f8000185fa0d00006080127921b5dc80548f53c4002a16604800280807441009678803c080368f000780801408001510220888022,
  0x800cb904844080640cfdc8002a01a67c00420800277103620800208003df10f9dc8016080eaad0002108048084ec1700006080087a06f0000a0802e1f002754807a080110b028658801e0801229025d2c802e083ee5b0000f08048057960007a84f374003c03a9dc00d0080577d000f54800c080055794b144804e79782000e60803b7b0069d4811a7416e000101eb040000e08005fb024f4c802208014cb296220807e08036ad008f4c8038080a81d00355c800c453b14056e5c688000127db98c000c080398b000e9480a22a96000030080031d0a7be08008bb157000160d0c440030080439304167c803268a6a0009641a2bc0022080f1a50009f0807808004450564c0801208003f125d9f48008080009d03de14804808031990009148034071d2400cc08009a909bf1c81d608011ef0874d0801ea19e7c004c0800065080040f08f185001a0804d1b000b68808408018a7000f4080ee,
  0x8002e3006248805a08006ad0fa424800c08000df3995ec8082036d6800840ee4700012084666700015c80244c929c000c073d3400262762e0002a080074b024f0480460805a5b0003c0801e0411cc000e0854af30001888018080138b17f038800a09dbcc001808023c91048bc806e0806023009bf882ec08001eb1e4740807a7425bc002e080165500123080ea9c711c03140807edf000bcc80183797ec0040039dbc00480201fc006608006a1002e3880420800c3169c6b4810a0805bc9002a1080040841897000108806002b998005408006ad018720807a4b49ac0048cbffb400280de03c00ce36df700040020130001a1f0ae40004080395b02240480260800c9d00d1d8803c0802359007df0806c0e5a080004080184d021e708078080041b8cfca0802608198190001f4809408003e5192a148272171c58004e05a13400d80cd4f5b000004849e,
  0x2fc064038401a49c00e4336da400f602ebf00050080113905cff0800c080f1d50003e88048080986b00122880420895e4500003480540226cc001eb2cac0008463e6c80130081682b00145882ea08001f30b72a4800a0861f55000150806ccdb7080008080136d009a888022081013300057c801447bbc40012031598007808009a3002b88800a0a41f7300000c8030080e77f0012fc8050026494003c087b7a3000064803c10985c005208aeb83000060805608483df00009483e22c8770000808000ad0438a0812a04fa64002a2a0468003008000b30f4db88018080038b01ca2880080481e80034080b69b000ed0809e01db3c002a283d60000c40d9d8007c45e91000140857f4100005880163d3344003246a708002a08074b9005fcc80e80802903000624835a080062b9e0b80806c080380b000438810431d62001260266a403c6,
  0x801ca501344c805a0800281021f008066b6e32c00300802359010ddc803808000bf1186c4802a08024cb048e90804002f7f0008a0be494009c0802e03004494805608014450027e881c20586640202080045d00459080d2698784002008003c784cca480460b18a00008080036d010d3080280849b670000c0800240eb2400160f9810003c2a6d38001439e030004214a29c00160801529003fc0803008001a3008820811cd7447800780c0fc802d008185810000988174080311903c1d08018080187f001a808018081c6130003d0801648177c0030a076940060080328d043dc4801843a16c003ece946800cc0804729008e4080cc036328032808002e79df968804a0877fe900011c8010080055701665c80180b51f40008080fdf300013c8058081ed730004ec8066ceadf8001a08079670023a4800408022ed015eac80301bee140054082292100009c803c,
  0x33ac3800080239f80024083139d0001d0806085b9b00054080e2d9000d88801e09a10c000408016cf00b55c801208010250be50080500836f0d000320807208000972accec809c2dfdac01ea08001a50800293010d11001245c2c4003e0800527013330801c10b528018229222c039c30abd40222032c98006c08008410108408028053d3000080802353027ce08022080134f30ef048006414e70001e3fe634003c080a18d00056480080801505044524801e08034c9009ef0800a01b144003c0f773400383dcd3c003008064ab01b6a48136a8b1d8002a080024b06ba548006081c933000168818e635764037e0af330013c08002a50174d880020810b610001048004080045508007d300372d000e08056830005308006084c7150003048004ca4994003e21c320014e0605ac009e080292100486881360814c1d00072c8200c5882c00580801e95010a1c803c,
  0x272fc00a20800c5b00bdb08064d5adb80036566f7c005a08056e7018cd88092205a4400302362dc000c08b253500008c85320801a2305c14883140800b8d1d578080420804e35002974807e080068578dc00800c0496a8000cca5d900004080037704eb5880200c375800761673f4001e08004930c522080560e04ec00040869dc000cab89ac006637c5480032057a4c000a46f170001e071c4c000c04e15c0008080146b04309c802a03fd2800f601f07c00c6197ea00022080a59d00162c810a5c3c9801f008042cb001098814008003cb05d478801208003e501d66c805a0813e0100013080ee080beb700092480080ca9c402025695e002d0080014b03d500800208011f500796c80400d48a4000c032604009e53e4a8001e0802519038c2c8060080025908002d701fead00226e28a8000c0802b990015908054,
  0xafd737000008807e080040709069480243983fc009a0802bfd005ca0806c08002ef0125888006080425500d86c8036126ff0005602acd400ba6bcd50009019e61003a2080a31f002df4846e080024b01e110800c08002e7004dc880040800c8302ead0804208050030023f4801204cbd8003850571800040dfcb000a20a6f8f700000c80362f94c00018085385b00009080140804451004988804608003371bcbc4803270d3d8002408056b10082d08034080009708002a501f9c90066513f84001e08001c1009b4080622b6664003c1e670c0084031874001c40a0c407161224c80324289f3000220803b5f02a36c803826515c000a08009230100988006c2b61400302fd6fc00120801343070d28801e080048b00f30c801808001750409448014080013d0280ac802408001df080085f00a03d000a08001fd035c28804a08017f500ce9c801008019ab021ad4803208271c9000d70804e,
  0x16fdf000340805dc1001e4880205e7458002e01a8ec002010a87c001e082ebe300061080604d46500040080101f2f127082e40801763164eb88024b181a000fadbb90400c2080033700b2b88198080010105ab188052098c340098628fc4013c0801d23039b348110081039100014c8010738f6c0096718ec00014100002f19be38806a0804fb7001b5480a8080120d0016d4802008bee4900001c807c201234001a080102b03da08802e06d68c002003a7a40030102ebc00940e699400920801127035cc0837609117c003c0510cc003e0803d7b001460801c080c6650002588014080009508000e96cb601011208021af00096c82160a71f0004802d1e000361587e4008ad9bba00014080052700b8e88012080069d0036c4803c08000b308002331a3bdd0012426358000a08030370177fc803e034738000c86aef0000a57b5bc0092,
  0x872e51000020805a08057a901cae4802e07b69000600e7bd000360802cb703fce4806e03d7d8005a1078e4008a0800107046a80805a39a9ac015408006a13a1d9c814a0813c5d000390812e02406402e00855a0900003c80ae0804a890004c8802408000e9076a70804a08002f5024e7480220805a0d009708801e06a9bc0042019e18002601f4fc000662a2e0001807da70005a085333300020c80ca04273800740800d8b001180804608000970abc0c808c082302900008c801c080098500381c80d8079944001808007c30740c48048080668b001dc4807a08002cf08004490112c100820800a8102fd5480142039fc012008014450956b4808a085b87d0002c08010080345502412084e6080162502721c802a080035546668080840803aeb00508880420832dcd0000fc800602ad08003258aaec00221542c000900392a000fc08044a10313c8809c080109d002850802009e1d00120,
  0x802e2d0965c880660812503000314800c02a7fc0012080082737577080dc084f13f0000a8826c08402c500004083b202280c016e080035b009300801210e684003e03152000300806a93007c00801208007c30c448c800a0800c3165083880b4998d60000c0801ad5003be880e4621d8000205786c0000608020330011b4801e082824f0003b88048074e28000adb6654000266cb30001c080003d297048802c02da40004e08000e901300c80b20800ce5075e4080500802ee70ac760802a089320f00003481145a06d400108b4664000687b388003c08006533ca5008030080715f000720805c08f944900002882e608033a30133d482ae080002b080008b154841025e0ec924001c0800c950e243480060820f75001140802405bff8004408000bf0a92b0802e4fb2dc002ad58040001e0c1ee4000e69d7680088080012578232880201cfda800640809a0f0003308038,
  0x6e2dc001c064b9c00240802e390170f48066080003daf1838807a080178d05ec6c81560801115001d78802407fee00004023aa8000e08020e3001994800402c4e4002408172630000fc806608001fd08002f9011b21004e081b1c30002ac805439936c002a0a1d7800440802db5097700801654387c00080844d6700025c8028034554006c0c51fc001284b268000208007bb0064b4807c079c44000608009ef001ef080360800d2d0086dc802608042dd00479881d808006ad08632883fc08030670006308164a8efa8000a02637c005a08000df129a80802c2a4da80022b92a34000c080006d0380f48014080051b314084804027564c001847a09c005608044ab04379880545c3560000a0802ab9014f3480020718b8001234bf64002807f794001e08016cf1668d880d40868e9f00005080d0020370001e0801a1700213c8020080002f0593bc801e,
  0x80c75700054c80420804bdf000ff08138080280300fc6080380f7a50000a1433ac0036305cd001340806c7d01e6b880480809b930029a882a40c48f001f80801ac90067808062080316705602c801c0807ed3002a9c805c0800bfb05b39c801c08000e501f26c80aa08001cf1334c0801017916000500800239092c808060baa040001292632c000c8b4354003c07141c001e9fda30004008008ad06e7f0801408004190445a8803c117d1000c408006fd0710e8801808025cd09718880321e8d4c001e05c888006c081cb0d000e80809c4daad802281476e8019e08726a70000c480042dde3c00020804c79035c508018080abf50015808046082258500006c8012367350004e03d02c00d2080010f08001df0176110036080023b03488480720858c00060080bc5d00018080543d49b800680802795004c788204080422300350082a003fac001bc2bb3e8005a,
  0x231f0001a080c82900247c805e0800bc30b5c8080380800d1f033d108004080015b0b9f5880c208003d7006ddc800a02415000060f9fb40044081516d0001ac8190080059f003fe4854e4bdde00058080011908002e7053eb1000e03af240010100974003c08004d507715480600810efb000174800808624c000c08017cb0a2ca48054083a8d700011c805408d20e900002c805a125b70000c0800607004868801e095640100002c80580821d85001104806c08006232d9e3480b40800ae701539c805a0801d990cd0c880326538940390af6a1401740803f910085dc81e408154f100045c801408002dd17089c8046080166f14be90802003a1b0007c698dd800060c6264003ece52b000060806b5900043c804817df2c005408052130053ec804c0803c890024cc80c60aaf5800c808005b3080075500299900700815d2b000ca880fe981a4c000a3803b8001208012c101026c8002be32200046,
  0xa5c75300000c800c08005773bc5d48006080026b08002ab00f5a100500832c3b00028080360804b0b00214c804e06a31800820ae4a400c808065b9010814804c0801d5d000d2c80200f36c4003409992a700000c806002118c02760802e570005b8802017d1a8018a483ef400420a64a000b6424e44004608db577000048832c68255000fa8332bc003c2435340026080abb900080880060418dc000c08011f51ba864801208008e9015a30800c08020c303504880160ecc6400c80824c370000c4800a4caf88005c9789b00024080125f060388814808e93ff000018800e080aabf002ca4807e1b934001066a1f1c017c0963489000014809a81ffa80090c5b2d8005c0801591011e908018080254b01970081004137000116115fac00849def2c01ba08059b102a7f880b01212e800063a3bac007e19663000280800133080019116aee10018,
  0x80253d024d84801c0ac95c00c008057ef01a2ec8012081ef29000120806606c48c006e087ba80046085ff1500008481ca0806c59003ad881ce08190970009f481e608085d5015590812008796bb0000b08276080087132e30480f608001e71165788058080085f003108804e08001b14b9bdc801e023cd000c60801393057f548002394b80002a080135d08acf4801c0800fd301dcf4804808007c9091efc800845c734001608b0df50000488066dc07dc0030033ce4004e080295d0256208008080276d00bbf08034189228001808012cd00b5388128081e4a30004d8800408003fb44b320801e080191b03f7d4800608000ad0496388054080006b11aff0802601d264003c0804f8700106480eec2b410001808e02000600800371056d608054541f3801761edb6405a4081cd290012cc80d4936b6c00720800827b48a088018262c78002e01aa240032081580f000508800c0812e050007d08016,
  0x816af90002ac800e118450004201bb6c002408025430260d4803c08004b1084ae480724a4988021c08056f300a3108316760524005a0800f2500b5b08036086d9c016a08007d301cd90800c08003f5080080f005d89001c0952e000e4080007f2643188036a52dcc00120800581080062f0039a900440d4fc0001808003fb0132108060112e1000be08002f90992f4802a63fd80008c0802923002c38807008008ad016cf8805c0800f4f020e108030081a9d50000d08064451b4803b608000fb04780c800a0334f8001e08344830002348038081d23f0005bc8042092458002e0f477c0390080b98d004b6c80f0081193300158480380800be90588ec804c080e35f001e9c807208004bd865cb0804208003718b9fbc804208038570199388018083240d0002288008080021d00bde880480310b8001e05cbe400280806779001c748056187d600030963040000608026d5002be4803036bb84000c,
  0xfd71000247ff21800c207b40c00241810cc013e08a021d000080803408040db04930882180802b6f012ea883e222005c0036081abff000498800e08faf40082455a48004408003971bcd3080460801d391bfabc803208001f3007c6080300e5dc0000a08002c500ec648090080063d011a3c801e080004f080008b06f5d1008a14eac400d406212c00481d8bec002e36b9880048871ed8002a0804561004d7c80aaa3f630005808454910000c080560801307044f148514080157d03d1dc82d00800a570fe01c805aaf2bb800324e95cc00345f1f540032072e98008413cde0002803d4d0007a0667dc001801bde4002208021e9016428800808005c9010a6880549af91000460801e4f0050f4802c11063c001e08003df0042108018b9dc20003a080120d240414803e080056500c79080060800ffd009e3c8010033bc4003c,
  0x52cb8000224710cc000608023c50768f0805001d4b000ae06dba4001c08002bd0099fc8072070d88003cc40ce0004a080260f042bd4803408046f9045e348180c54ef4001a02f710019c0740e800080802029004088800a08d2ac00080cc50af0000048052180000bab3f6080f20271cc00c00801df5002df4841803dfec00260802e3f003980801223c5dc0036080096b170b90801608076df003c9c800608001bb4f35a8806617afe40002080283100618880240800b570074e0808244b254002a14ed2800622abf0c008e03ff7801b8049558022603eb14000608001cf056e208014465f380010d65078001a01da4c001e081dabb000118801c080004708000f105b4d1000e080059f0066ec801c08006a3069b7c803e08001bb66a7e0802a040ae4006a081412f003138803c080135700b040805a110d3c00da23ba480064,
  0x801fbb001b78801a02baa4005a080009701d320800a0806ff700483c80329ff63800040807eb900066080325fbc7c001208082330002a8808a72ff44000a050130002c0838a80052057bc4002c90e7a400ba080258d008528806a0801a6b0f963c80f26fa1f00052080015d06eff480fe080031d0056308202080027708003f100c9fd048e01ed100004089b3050000188008044b8800048ac7b0001e15978c00260c3698002e1068cc00420800095080041b022bd900720800e3b0015e480420809a61001800803235527400220800061028068801a4e1db4001c09327c004e08000d30842108018080b885004c20802613a65c004e0800a7b008368818609d70c500001481920800607059d988048464e88000a0800ed54344248024081ac5f00012c802a85ff38001a085f81f00029c80ac080038f007ddc804e0802f050138608108275670007e0807f43000804828a,
  0x1c7c0006cd4ea180052081cba70009848020080041b5c5b8c804608b6da30000188042080002f080028d244795006c15789c0020081dcc3000a648082080001f080029516fd2901400310d801441104b002620947f9b00000c801a09599800c00805a7700cae881140800ed116aab0831808061ff00028080a808006cd0025108066118834001c035dfc000c0d03a400d408003712bbf04808e080872b01251080242af648005a08004a92fd21c8002ab7c90000c2eb368003a080010f0f615c8060080241901632c800c08031b1000ec4800e080038b5c0d108004086ed8500004880720800bf50017948024080098f3fea9c80609c6dbc003c08174890004a4811608012c10ca3188030061918000464e09000300808c81012ab081320efe14000c3baaec00440801bd10014a4800a0800b57079d5885be2f97b402222a1d28000608090b9007a94806e5f9830002a08006df0020d4800a,
  0x4bfa44003005525400120886c1b0000f08020765410002e0806b9f01eaa480183cfe7c000c0800827009d14804e6999f0036c080035b08503881ec0800175022920807a08236150010b481360910800228081b515000090809008018d9003d508018c4152000080803eb9001c708034024a38009e03695c000a02f328007a3f54ec0030077a74004e19cac800361b833c0006a642900048080062f00d2a08030080015d458fc0800633d714023816152c02d2080f2270008608006080b52d000b2c80b226f5b0000208000c51c14d4807c0801c2d00342c80740808f8d00026c804e071cb0002e0800071089c64806ccb520c00320809023000bc880ee049c1400b402286c010804a154004e0800e4b31f9f88074144bc0004c080008908001f301bf790062086d14001203b740005e98163c001a0809715001db08048,
  0x19ee402d83db56c00ea308308000408036590257a08068080005308001514f0191003a080079f0ee9448048503ea40020080062b02897c80a8080091d002c2c8034c118a4004e1d45b800200801a110016288028080080535acd8800e41ae14000408009590368f4803031f3bc002a59e290009e0835b37000334804603eaa800261a680c00ca049db8009608001a3391b9c8020080189b00686c824c0800b2d006c3484b008217130002bc826a08023c9001d90800408002d700547880384384280004075ed000300809373007ad0807a03608c00100e9f940066080023b0aeab08002069274000608c42000640469680018dabff8001e08044ad001d7c80240800d8102fba4801a2f65f000402717100066020454004e080097700da58800208078790044d4801206532000040839d6d000048800c776940007e0800377006f548018,
  0x2c324001ec51988003608035c303234480460a4220013240629c045c0806c4005c08045e3010cf480b420ee5c01000800bdd009c3c80744a13a4003cbb9664006c340124002aa3ffb8006a032244003009a3140024080325d071d6c806808035bf01ae048018167e1c002e080042729d54080140811359002e78802e08000c703adc4804e080c1c30092a0807e286fbc008c08200270001e48042080728f00047880360835aaf00027481ea30868804fa4681ac003a0286e0000808001912c73d0803408001398e9f68c18e0804369004da480b81a6934000c080055127129c8042080049d8f91c0808608019ab15d154806a0804be9000d20800219075400280800a2100b5748002803bb8003c048f7000902126f0004008133790033f0802ad9670400ce08002e327ec0080700800727019c20803e080817f00b77480222c322001da,
  0x81686d0001a4803ed2f628007e08008e9074944800c1b533c0070037d94001a080020901dd4080700811dad001860803c08000b303b9e8801808002d737bdc8806e9a29ac00460801a2d12f6f08050284a700010080038b69c7b082a03c033000208652d0000a080094f0151ec807208009f786263880540803ee7001b90801204e2dc006c08008c3020ab48066130a8800e00561c801261a9f5c01d8080b6830001a480fc080017b1978d480806db85c00de0800a4905a008803a12816c00361444f8005a08078770005ac800822b274005a0355a0000c0800fa7001448806c8da8d0009602dbfc001e0872233000068804e080357103111480fc0807ef100022c8082080014b08001911894b10008080011904eb6080dc4f5a380014a00000004e08b62db00001c802e080521b01651880440800c31024c808082080048b5979e480961869f000c6080097124192c8158,
  0x94664005a0802d4d0020008058080030100fff080e408008bf0021a8816e09641e3000024801808084230001ec83c09164ac01263dabb0001e087fbfd00015c80301238c400a40a243c001203b158002408023dd08806080240803e33000bd88082083dfdf0005048080025b040120080e675003cdc81020ac370003601c67c0076027c180176ce87b4003609168a5000020801e026d64001603f6d8004e08087dd00063c800cb1777c011c684fdc00040800ceb05acfc80863dfc5800280800239047118806e080875b00931481e008000e51c7c24815405ea940038094e5c0006020d68003c0800259009530809a04b1ec00420f2cb801a408000e9080046903a1d100080806c97015da08264082c531000ab881ae05e37400f801b8fc0016085d86b0002a080301db98000249608580002080003b316e4c801608016750564d88012,
  0x80035f00b8c481f2036a300016080033b01aa54800c08022f700a0ec80420d8708000e084bf4700016c80060807079001e8080060999ac003a080077307380081100198e000be080fef5001944809c89d654006c228234001e0222a8002a0800067080076d03fad5000208032f30007c0802826751000800801085001130800408028df0032b8808a08009c700789c801401a944001c4dabac008670b6c8014408037a3009c20800a08db4c055a08c0f3700003880363e909c00c60800ae50343a0801c0800565014a18805410c140000605dcfc0066080033d02aeb88002452774001e020d380034081afcf00144080723858fc0068738544006a0803a63014688809c0801a870535808036086890b000174801eca9578002a08036050156e4802c0802fdd002b7c807e1ddc10017a0800ec30011ec809a04b1f80062077e0c00180805b790007348030,
  0x8009f50076a480022a4f600004080150b004c9880242d9db000683c0bc00342ce3764002a0299180118081ceb900010880620283cc0010084c3cd000144801a094f0cb000020800a03a044000608020ab000f008054931218004208000fb021264801808002090800481016e9d000608049b500403880c008001cf14e518800601a0dc00247b74ac0014080102b171dac802ec966c0002a0800335223bcc801204e8b80012403efc003283714002044679c801b6080b4bf00461c82a40804a8900090c807aae4610002a02419c003a4d26c8001208000e31ac5a48036080219700082880140801b3b1b78b08010080e8190011708014af29f8005208d284100003c800c2ddd4c0030080191b08910c803c08008a503708c803029724c000c080496d0228e48012080044343858880241f6d1000320652cc03a208006a30027588102113e8400a8,
  0x7a5ec00305a8e440018b9829c033c4025c40120742c14052201e408000e150b240006745be0003c081396f000158801208515ab000034800a0802a8b038eb0800824e5a0001808006d32d239080ae0801609001844800ac73200002ca154a8001006ead800560804f2d00040480280800e59004a9480080fe4740012071458008a080518f008a4c80103708b4001a0d2550003c77efe800e80800a850727c8826a10ec6c00020802d7103e510802a0801f750007fc8012189da8001094eee8005c7e4280001208bdd400480828b7d00035c80301738840028080804b004854802c2c1acc000c0803491002d7c800498ed94001808002ab051c248032080b6e1000490802408002a1028e68809c26c8300006057db404b4037344000e01f70000a00876a9b0000c0802c62aad80082,
  0x3aa28001202817c002a080000b166ce0806e08e138f00002c801e0947d80058038a1800aa0800641080064d0025e500b40800dfd1194dc80160834063000270801e01ef2401b0080040f016d7c836208002b306847080e80800053080008908e981004e0807d3f00030c800208002a101eca08060ab0920000602b064000a0800623002a00801a58b13c0012080050300347880421016e4002ecdc96801940312a002880803b03040390808a01bcec0054080cfc50084c4800a01cec0000e0809509004d84801026f16c00360832db5000138806608007570068c4800c0800b3f011b2c802608005cf1b9b08803408012b5010380813209093c006008d56a700006c802c0801b37036a0c800c02281c01741cc31c0042080609d024e80801608009490029048002080c64f0001d0806008038e303c670809a0850063000054807e080ac090002a0805a08005e700d7f4800c0800abd18c8c4805a08020ed001fe08066,
  0x803d97010ea8801a9abba401a42c205400644c0b6c002008000d3071eb484da0804aed00b3c082ac08f8beb00005880180804d05000d58807008b2a9f0000a88012080028d00669c802a0c1e6000300373800048071c1000140848d150003f88010080028307ff0880860800287019ea48004080187d016ee4802a0801115017ac0805a080f3050003fc81d60800d0f03f3e08052b4cb7c00a820754c0036082044d000a8080260204ec00960800281027778815a5e42d4017c0804c790045f4816e08064c7000980834608002e3c1d28c80060804681000b588014080050b1186c0800c0803cbf0512488028081f2cb000e88803c080201b01da60801e815a24002a0915613000030807aad7934001e080062b0034a080360809b6f000e8c80660d7bb80040036be8012808001e7080031d014fc9000c21cb00005203669c002609b4343000010807e049f3c00960800eb7006ff880ac08003d701545082dc,
  0x8003c70b8028803c22ee20057a080f38f001e3c80c07f4f3402e408000efc118cc806c171ac4006c32d224000a071820002c0a74b730000088028056148000208001af02462c804c1f395c003208006d33c0988801612a6bc00020243e8001c22509000440880491000028803c081230b001bd080160592d4005c16fb8c000a08000e9a80f1880f031ea68009c08007db003840801808197e1000930801e08b5e400420339f000200939ef500001080b43b325802ec0801ec700735080bcca5bc8018008216070000b8800a080224b001b3c80c80801319001bdc82ec06912c000e0b29400010020ee00072080114705b9bc804a08b36e900006880180941089000038803a080b903000294802608000e30c864880a60804efb0334d4803c08007bb39d944802c0800c2f00c6dc803608027d100ecb08052080013901d724804e080696500315080e4aa38680018,
  0x7faf70001a08001f7080032901ea3d0034c798e4003e05f0380028099948001e0800167c1365c8006027ba0005a60d34401584a9cfc00429cb1e801fe08006df9bb6e481fe05ff00000a04985400960c8dc0000e68d07400be08007d301f488836e08001b108001cf00f6dd015608004bd04cfa0802e0381e40012080008b080017f128ca10018417ab0000608024b500fedc80320800eb10e878080160805b9700030c8018aed0a4002c080fc730001e480784dc96c000a06fb88000628f9a4006812beb4020e08034f100225083080c9040000c03ea980028080189b0ad5f880120800611006b9480500285dc001e0800be104517880660804fa901306c802808001390463bc804239ba1800501959b800dc0800b2d0016e080060de8ac003c080d5f500069c80362430f0002a19314c002004a28400240800cbb009aac801e,
  0x80006d080017f039d65004e08014cb00ecf080a0080745d006030803201e7cc002208001675f34188024082673100006080180e0af0009e0800dcd0036c4802808000b31afacc802c0800ce51a5d5c800606950000585b0f5000d408039290241a8832e08014a114b26c84a008818d100007c801e03c3d0000408043c70031f88008286658001c295980001a08013670781dc806a0ac4b800141b2ab000400814d0b001f508026270f64000c1ae5d4000426f514000c0800115080022301dd6d002608002330146008034080007f6c0e5880664103c40062352d98017203f71402461c60f80012068e5c003c080085f745734805a08011c313c9c8802aa320e4027e0802db5039e1880b801a26802c008073c10001e88018080d96f0005f8802a08002510073f4806a0800d3f0013b080201c4c50002a0614d400100802a6d0007bc800e08008f9007960801208457f30001648016,
  0x82682b0000d0807202d184006008293ef0000a48036082dbc9000380806c080001d095d0880340805ba3029dc0803c080402b047b988030084f22f000078800808004bd00f788800a04145400207e0e3c002208015cd0219c080500803661001460800408001af0e05c8801a080f80b001e4c805808218ab00045c805008001f3454c4c800c0800b6f01832c809c0800a630185ec800c080e9e7000f4c803c02e9040048080007f089ca48018080085f00ad24803408328e100021c80cc0801af300086480aa13b5e000120886ac00100a6524002c0843fe700013480420828c25000580804608086d100027c81c8065b74021c0811173004554804a026738009a0806e0300329482961468e8006008003712ea3d8808e1e81fc004e080018d05d840824808005bf40217080040dbb8800504487a80004080028319e180803e080059f0d20048024080006508001bb06ba1d00a808001af008a94801e28c270002ab1d8340078,
  0x80ac7f000480811002ab2001860803d9700a15480de5f19e800d80800923172d08821c0800c31128ab0801e15a2a40004080006108e7ac800c8e590c004e039ac8002060dd48001008011ab0ed73880120800eb704c224806008005a700354c801e0267d8005408000ef0488d080660829861000924819209ba60008c08013af000bd88430054dc8000e083a6930001dc804608016250049808060080017f14fc40806e968d5c001cb9649c00021a4628007c080033b0d0bf080545df4c800125a57e4000e080060d24bd98801e0801acf08e5048028124df4010802d87c00aa08005a78cfa08804801fb58001e08000d301714c802205a6d800b00801f7b001658800a0818e630001a480260802a8b001d48800612c8cc0036026410003408000e500fe8884fe08006f10094a481084d8fec001e6adb20007a083b9bd00046480947828a4001a,
  0x80080f002aa8803c0804ac50005a080300809751005d00809008003a10061208218283c7000161a6db400d2d210e0006830be30017a0824f5300022480160800295005c10806008001a506153080c0080da5f000c9080060833a2b00008480740cd78c005411122c000c08000c1bc01ec80180fd4240040039c3c003e080018d08002e30216b1009008000e95f4a90825c08022a3000a98805001a098009c8298e000d808017c913b9b0805e0808dd30009548012080014b011bb0800c06604800b408d3bbf000030802c0c477802800590b8020a08002f93d9c44807208024bb00d4408008080004908001e704bd31004c0eb1880024081b29f00165080140b619df0000088054134b000084080107b1ffa6880162238fc003045dddc000e2216f00072080beb70016dc8046080013d4bbee0800e0847daf00016c81aa0801e95001af080700800e2f227c7080e008024d900115081320800a6f2dd55c8076,
  0x376330000a086997f00009c803656aed00024832158000601bc54002c0802acd079eac809c08127c9000bb4805a0804b07000a58815c080215b03f440801c08008050313f8801808018670015a8804a0bdd4c002402a13c02c20803ea100a668811a0ba63c00380804b31004fac80360803f0d00267880465024c40044086a5c5000104801814fcec009c08005c90026d481d81e501c0174dae11c0026080041b02dc98806c4059700082043fbc001ea5c21000080800223084160804208019990018948030019a6c00be080b2d3000d808066080149f00d56c803807e0f402d008000530f562c800c034934002a0806f9d00e0a880120819bdd0002ec800abfdf0000302003a0000c0801a2d0223c8800c07113000c65030f4009804ee0c00f6080191b001838823a0801795019c94801808037ab00b52480462980f80012080013d014124804e,
  0x80092500e22c81e008204d90003fc8008081381f000fa480060800a490146c0801259e2bc00068017300066080070909eee4802a0808cb100a9f080d008020e701059082e808001331dca00801201e954008c080134f0017a4820e14e06801441d4f60003c83914800080e1f28001808149b1002c6880a80b3788001231e12400c69d28180066080030507a6fc8046aedcb0001406b37801080800097053158802e080015b172d34806848c6c400be0800a93032bb080b4aee7d8010e5d854400267391e0006a088874100014480020d17b8005402cda001780800e6b0075308008080850d0050e081c80d9270013c0802a5f007a58812280c294007808000f10150a48016080003d03d1e88006080bc4100054c804808450b900003c813a081247900413880f40846153000180802a11090400860800de76feb60802208001f70f57cc80ce08052090013c08018,
  0x80310300ca98810408030b9007250821c0453880072080016f00e4dc81da080006b02c30080ba080111509166482940d256c011203c0c0003012c5a000127b0fe400900800b7b9bd864807e080044f0a6320800608051cb028a1c80240800035080006bc4e4ed00660802231042d80803e0c11d4001e08000c13336b88024080016f080059501f18100040a05d800060804a45001af4807208006a109e568808a080bfa100075c80420989d000683c30a000b208004bd008b7480f07a93c401400cf184004860c67c008208a83c500004880080807057008f48805841fd7800360801273461a0c800208019db001d9881cc09fc0005b80e77500086081375300031c807e0801d0902a638801e180002f557f3c804cc56cf4000603f318005408004a9009f00802c080694f00b3a880220800821002b2c801233cfc00050080060700ad20800c081a0cf000728800622181c000c08002ab012a0c8064,
  0x803d0d003f50838e0ee434001a0800061053660800c0531e8000cc78110000620371c0034080061101623c804404ae0c000402577c0012129168000208036f701c874804209c04000282460300054084873f0000a8800608001331a250c80320834d1b000118801c08017e102a7e0802c08145f90000f88064bac3000042baed6c00540800a85069ccc80020800511168070805e080283d00069c802c080ae0500c0d4831608186590012f0859408093d7000bb880b4080f42b003c0080260801b2f03f94c8028080095900ffcc8086080037761d128800a19e41400088dd894003a08005ab01794080140879fa50001488036a952fc004292688800600800c1100258880100804d2f004038803001a328002c08059bd008290804e0657ac0004080acf10002c4801a02f968003c0801813149ec0805e08029470008c4801a08009430b7e308022080282104c0ec8032080013901f6e88028,
  0x8000c701b890800c0803215013f48801005a07800120800097061c448050080006d08001151b825500041cc14c001a02ffc8004223c11c00100fdc8c00120801ca306903080ea402e34003805dc4c0004080262907e42c80240c70d400540800fbb00107480240e265c000c0800f25019d34804424722c001e08db500064cf796800240800097dadc0084347ed49803ae08001d3080022d041b9d00160800d2b01dd908030080002b0c82b0804e08187ed001a0480a208037ab01d130804208017230021cc803c01a334001a080238f0332608028080300d0370b0801803eca0000e16a14c001c4b2db400da0b6b18001822dcc8003408005fb00a380801403a658002e0b37cc003608000f108004430328b100500828345000d90800408c0853000048803808029bf013b08804e082eca900019c800617e1f0007c080075700b028817c0f51a001f02d15000308,
  0x806e17017088808a09fbdc008c080038b5499bc803ac82938001e080118d00c72c801e15afb0001a0801c5506d0dc8060080033d7572f480361edf900010041eb000020cbf6c002a0815c23000a48807c21f30001080261300096080090700405c873208000df1243208198080138b00189080420802f7500e12480140ec86c00180682fc000608021f10f4a7880360802ba9007edc800c08551ab0000d480240199c4001e09f4c00004592fc800240800175022290803c0800685083dd880201737b8004801d098000604f2a4002209b1d8010a08ebe950000148018082e9b50007fc801c08b7edd0000548026082ea47000050802a3fc634007e08003b90dd5c080400800185080022d0a164100420c64a400920315c800d2074f0c018602cd88055808529cf0000388070080014b03e4d880141c385000b2080036d00bb148012080006d227658805c,
  0xc8dfcc01380802e3f00093c806208000b3019ea0803008004930175c086ac08002d70209e8803c05bdd000360369b400087c3774001208000c102009080040836f35000108803015a9c8000e0816dc50006bc8006763cc00048237550000608008514ca1ac8010081b2db001d3480620840e910001c081980343f000120826173000e148004d3c4c4002a0446d0000e08004fd177ed48046259ff8003e0846d99000104804608001916e082080c00809e950034e0800808000fb00ff50800a184c8c001825ac040024407c34004e7228c8002006db28004e08385cd0000ac8004080302300813c8296683b78047a0835b4b000514803a187a70002004f5100012080d60f00055c807c083e7af000504806201e0500052081e743000084802a0802a6d0005b8803c08013690095a0801e0dff140026b6549800100800f4f3138a880380802a2f02ec5880d0,
  0x800aa909b7748424095653900002480c2173b28006489fdc0000e08000c108006b9021ac501d80802f6f00c2f480741afdec00e40801f9707048c803c0834ecd0004ac805e1421100008080017510108080040800329080051100cd3900140808f45005350800a4bea54010208fc880038080399b02333880841e08c00034c6e1d800667b303c00300801b2f00108c80800801ae3009254801c999c3c0126080303b015e88814009be04700000881ae02ffac00380250ac002208020ed003018800c080032b164d00800e0801fd302e20485980800043080052705049d00300800e1d0117cc801a089f60002408006117d1748801c08008e162e32080e66e6cb4007c024bc4001208054370083b8800c08000c5090c60801463c5d800a201c13c0030166664004208000651fcdf080d8082fa8300092080640577c80030b44a280038080139d32de488046267264002a08007b57956a8802a,
  0x804d590071bc800a0800b15018438802c0b89900060080015d00a9d080a0a29c300086024e5400360805579001078803a0802b3f01020c800801ca24000608675800460827c49000114803603fdb000c004b4b000b60d111c00160801acf023658804a080052700592c806006158c001c0802c8100e8d480560804a030012808388091650004e01af0400180801607004b5480cc031e3c0126080015101a4c0800208002dd4265b4801e08038b705c180813ebe8ecc004257268001e0b46d400250080044368f2e0804a0800fad16249c8030354bbc00d80804bdd00065c801008154d900036c803608189a1001230800e0950fc004628477800780c8f58001413433000a220096c002e0832fed000690802ab564940084186624000801f2dc001e08190f7000218801210001a501255c804626c6b8010e08008270c40a480a4,
  0x8016f71710f880243c72e000060801c33003b0c809c08013eb00ff14809401c464004a080a3e1008e6080100800293006300805a1b8e2c000204eef8002808066610005288030082e3a30008b880ae2496b4000208001c10227a88088080024b08003e50272b901b00800061025f6880aa7fb13c002e020f88001a0855b4d00002c80240880540016080038f00453080424ec39c02ae08003fb0b8450803a08003730a257c8192167f5800cc080a76b00042080b6134264001816ae3400c405feec00080801c191494bc800608013490015a080d6080628d00c654807a0a25800066080099b089704805a0331000124b1a3f8010a0804e0b0008d4803408015910463748006080a74d000330809008056710003908012342e34016a08578570000988042080ede300258482d408016eb002c648096080079f10ecc0829a1b66fc00680807b71001dfc800a080546b0004c880800928a010000288036,
  0x8003a10107ac804806fffc0024081a5c001abea510001808004257837c080360800a3903286c802a0823b25000400804c0803335001608804843ff3800bc0800061031ba0800a08002390901148002067d78000a0800923067af480060804511010758803e41bd2400c0699cdc01000801a8904a1cc828e084c7ff0001b080ce44516c0160080862100378c823008003fb1ed3cc801e412e680090080518f00e9188004080005908a0f0806608004490033cc80020815a510008e0800621724c00240800757003efc804608002a1039cc0808c1ee31800f408003df11b8c0802003bb00000c08001cf161c98804c080a649001dd0800e080e875006154808408001a5015254801c08003f100fa44801a0824cef000a408070569460005c08022a3000698821c3139f003820805827003cb480544a64b4010203a440014a080029502f994801a0809f37007d0880240801ec10017f080420d111400a2,
  0xc2e98004408111830006a0802206735c00080964c4000a7c021800180800bcf09a8d8805010d2d8001c0801e0701dcd0816a04695401c01045d401b8129adc00ac080048106761480380800f5307786c81da0c1a9001d24fc89c01e88fc1bc000cb62c54001c05dc9c0090d8c114002433855c000265b1c000160801ca30cbdb4800808407a50003d480480801ebb0010c4804e08078ad0006b8805e02c9940014080332b00068c801c0800bf5010f8c8092080891b0007888034080035982d070801408002b3010a68805a08005d133a48c83a2081f8cd001630808e080a71500035480ba0803ad501098080184131900006080595700333c8054973284000627d290000608012bf44f67c8018025b9c0066080109d17fa48815e0a102c00f4084e00100006c82a80812341001f4c80122888300010b784300018080003508000d30e1c610012,
  0x801181006864809c08004e100c6fc822a091b8002ce0800ceb00fe348080080109302c9fc80ae564ad800a8447ba801c808004cd010378801008001c1041b08801a08009d9010cfc80161f6ab800784e712800247744b0000c08006f11c8978801e08002d7555ec4805008030df033acc8022086cdf10000d88036021684008402a4a4001206fd20002408b36d500001880180800f0b030c488018080128f006228803ebfd4dc00120806cc700038882f4080817d0015b081da08039eb00398c833c27a09c000a080061739ae90800c32bfc8000c0806d0d0010808054049338001e08155fb0010bc805a04bd08002a08012b90d2924800e0804613011588805e0800fbb09f57c801808012790932ac801408109d5001d148042186da0000c0336f8001c03a710001e0843117000054806010bdbc001e564228003003aba8002602a5bc004011070c0042,
  0xc23300094080217300b80880b0080c3d100896880600234380078070918007608c4b370000248002080398b018bc8804008004ffd0af58803027f018000c080065b11e7d0802612246401ea0486f00146080a6f10074fc8016100002b1cc2a8816aca07a401187190c40296080031d005ba88022087b52900018c80064e619800380801e9506fd88803a08000890596f48050029d1400220819f00060080028d07d6d080de0de60c00c2023ef0006c0329f800a60800acf0053dc808c08d6a8700004c819c08003df09f9fc811a08025d9058a588080080009712b128801e0804dc90105048096b3d800002205037c001e08046a90361808018027b10000e08034af007f7c8082080ab0d00051080060815adf000a74800208011450038e080540342f80006080026b02077480400800779004fbc80263093e000582924d0002c08003a1d16ba8801e08026c9000c2c8028,
  0x62844000e08007130912a0801008d6000018080043f012990801208001b708003c700ce05006e08225c5000190802a081fe3d00031c80880800ac100c5dc812609bb2000200b79e001cc080cae500046882e402c680024a0800dfd282a44800c9e7bdc00320802f7d0004f0800a08196c0006080075700579080060831d4500069c800e080f8dd000148803608ac3f100004c80e808004a3012c0c806e08014750024d0801c030108004e0802ab902583c809e080011b012d0080b8081e30500033080d202da74007e094e43300003080ec526028004608016e11e195c80560818f6d0000a0800c080325d000a48804608009f50027b4802601f130017a0842c1900007c8432067b580034031b9000ea15a95c000608001fd32ab10802408dee8f0000788068081c06d000418800a0801b731060748054080113905589c8122b75338005e08000d3080023301611d0008dbdf1c006408007ed3e1624801208076b50004808098,
  0x805dad0245f084aa05c0a400700800fd30805d4807208127df000b58807e2162f4004808008270068ac8056080243d012040806008002ef11d400806410c0380012043f2c00a8083cde500003c81040800fe90076ac80760875a33000030800ed6e07c00162664a8001e0800a630301a48024080042d431cdc802c08032630338b4807cbef194001e03ded800020608ec00282d06cc005463864c001a080010d859288803a1abb6c0218080021d16a05c809a0809b270006308212066d1c01bc100006d3843148064197c7c000c51144c00120225f0000208116a500046c809a5bfb18001817b698008a0b3de4008003f85c00b43a4a7c01560616c0002815b67000c00800083080008957be51000261a2fc002e080010f0249f0800206856c005a0802add000788810601cc7400123587b800c60801ecb0f38f48030,
  0x878fc500011880480d14c800100818055000468819e08001b118db3c8102080010708001c902d43900fcd2021000026db59c002e08002f9063e708018080035f036b40800e08fbb4000c080c9050001f4800c08004bd1540fc801626368800562a4aa4007c080030106bbec804a063b90000c0467f801ba0803ee10125dc8426c765a80006ccda1c003e0501d0004640f55400080800cf1005adc841202271000200925d0000453836800386834e80054184a50007808001190d586080165f3b74001208000a708000ef0b8ad10002044444001c0a75740018080025700ef3480060804e85005cb8805c080016f0b6620803670a99c001e153598001e01ffac0040080037323b65c801452e39400540802dd300103c815a306a08006601d7cc000208192af0018f88006a2350c000a08376d3000048806e0811501002bcc816e,
  0x4183000d6087134d000084829606a4780004080017b08001eb09f6910056268c840022086d3db000060801e080dd3900014480324b010000580800e4b0021f08056080cea7000584803c01a1d40006c44b60000a082fba9000114801a1318e80040111c18001e263c04046806df14001e080062f008df0815e081270100299c801c0801d5305ca6c80120d7cb8007a1539ac012408005db00cf0c81be0802195012dc0803c1a66180010080cc4100013880260a47ac0030a6f004017e080046921ab008020080019100efc0801c080c7fd0001f8806608c46ed000084802c0800e8f53e7bc8042080027705632080280802dc5003330801e0b18ac00440d867c003c08004c102b10c80060800b5d0e05a8868a27e28400064f538800180802c5704aff88034946050003c06c0d8001808039eb035cb880180800af30c33a88048080ca25001458801205061c0026,
  0x2ef64c0090080384105adc4802e0abb280050081449d000698807c1da360008a07713c000843387c008e0801a3f0023a080800800359016ea0803c0904a80070137568002608230cf000364800c080014bae3bd480a008002ab0199ec80140ab02c004e01d8a0005220ced401ce08019790d28a0821e08036af00734c808208001b70800409026be1011c0807aed007688802212935400560848ba1000038802a0800287195adc802a080050922b0d0802e0800977010dac80364519f8012eaf0d14018402ebb40242562a20001208edd8500001c80d80808be1008384802e08015cd0c3c308050172cd00022085a6f700018c80240800e6b008d5481206b4714019208001bb1748a0805a08000c508000e51b52ed00180808b070003248104080006512c0a4804208000b308001613a57f100487bf9e00034080636700c43880545ea8b0000e0c241c0052081367900153080f608009fd1d8ecc813a,
  0x8003d703cbb882d20379f400de02d8d8002209bdbbb00000c804808018d10daa84808c27f2a40066123490000a021fe4008a01fba8004e0fd4340014080397d0021748046080006da2b50880060804337000bc4801808036cd001584801e35f76000480801391129d50802c0800dcd149758801808092150003b880060800c61001b64804201d3f8000a0869e270000b483920801ca5195d0080582a56100008a4b640001e08000d3047cd4803a10000a329bb9080240801d87000b8880e00806c7700a2e8805a0801bd90c3f2c800abb17c0001e0802351000b94802c0c2bd97000004800a35a6a8003808063e900050880061fb284009440487400e46124d400960801aa702418084a6080178d052684803a0f50400038b4f4300018080115f0026e08054080391d000c9880e2080022d338e2c823a0884400020080028d1acc0080344cbf18005c0821d85000da08036,
  0x3b7b68002e0800665173bbc801e08003471bd230800837bca000340806fa3000708802a8ad164001e02833800667620e4000801a2f4004c03e7e4007461c3dc00944ba98c00bc6684c400d05ef49402be080090700249080840800107080022d0266b900380a46380010aa66e80018113238000e067dfc00d20800f072e7198802e08e4e0500005480900a8924005631406002ac025d1801a2052b0c00c03f57cc00f208002872950a080180800fef36d73080240802d1d012508804202a38c000c0200a4002a061ee8004621669c00a4080836900064c832e08001df477dc8806208046e500f76c801e08006df002878801802c3d8001c08001c10193e08030080045501b30080321b23e400160260d000080806ff10078a080043a6b18002c0256000010059b2001040803c5b0005088178,
  0x1cedf8001a08025310074b4801808006c504f3b48016080023b0de378801e0b1abc003e08013d9066d90803c29d2c80042190544004c26a30c00f88626fc00340800c890061148054080a2310071c480740801dd7000b0c801208016f9281a7080a0080cde50009f0833c4144980140080b9e700110882500816e07000dc880fc7666e0000e0b281c00460800b2d002fe88050051c3800160382d4006209c9c73000008805e080009d136a1c812c03c594003e080136d004b388046cbb6ec002c0459c4000608101bf003bf88028080137b001ea8800e0802d490005e480100264540086985810002a0800049080013903b705011a08023c5029f3880783bf7e8007e0231c400ca0800049110e68800813ee7800a20c169c00400802203000b1c8062083c9cb0001f0802408001bb00b5d88004107220002001e92000963755d4027c080127d0b325481da,
  0x8013272a1200804407c408006608001c108002a100ce2d00480b121400600801ce104da2c8088080fe9b003744808c0e45a40012070d9000122142c4000ad279680084087e0df00003080d20de624002601c520005208002ab08008f5006d45004408027b3012944801655e22800060808329002bec800e03d520003c063728002e1203840054151f5c00124bf3c0001408016a9001888804e1093240024080094d5d51bc805a08148df000b0080120805219002584800c080566b000394803c44296c006a0800067570cd88002080c3a700065c803005959c005a08000d308001150b6121003a082cb970002ac805c80ca64003c083e2c700017c8048bc8c4c01cc080055700582c852e40ffc80368700a08000a0802fc305904c801803123c003802b214005208000c704455080020beb34004e040070001e080206501f094802ad569a00004,
  0x237c3c00144cb2bc000cd2ca9c00cc0801279000f7480167b0480001e08000ad0184d480c23c70c0000408001a581b0b8802c080045d0294e0806c080047f23a2f8800a66f06c001208006170b3e50804203c39c00241800005386b5c8068080370700073c8030022cb4003a081b1330001e0803208123d9000eec802804905c008608440630002e0804e284a8c04c2b581000070047a60001a0806ddb007564808eb044b0015802dc20027608615c000a0800e75467be08086565cc4002e57826800420800f0b29ac0c800209ff0df0000108046080298f003024801a30fe900034085ae800320801b3101372c8028080015d01836c80ae08006b941b4e88056080017501a50480ac0800d870122f4802010a3d40076081bded000978802608024c50e19c480160800bdd1d163080380801a2301dfe0804601ee3401e608001cf008cb8859a097240300000c802a,
  0x8000a3501720802a143364004e08001d327669080260840e3500019c80464230a800240804bb3016b30807813bae0004e7979c400ba080011501719080322fc584029a0c5fc8001e02f2cc0010c022a4007208008f536fd988006080704f00102c803c0800f6700ea9c80d4524ddc0064081a2f300009c806cd9e054009e0977e9300001082520801999000eb4828c08050ed00489c806e996b1800600800e17093b988070049218000c0800443dae7a080380275b001444e4b68002208003b9ca43ac800610642800080800059051ad8802e104cdc01b20cff38000a0d02fc0012028f5000da39147400dc08a33c001e0800397672408800c0368d00044647998004c2a381000320800e8f004bec81000804c4b003174817cd3b63403c408096fb0001ec808a44b2d800140454f0002a047354001c,
  0x8005150e8ee08040081082f000ba0804e237e1c0038059d4c001008002231493348018080191b014d6c801a08079f30141d0800608008e92af01c806615bd08006a08001a500fbac819a0809c1100065080160807d8d010fa4802008210670009ac8078080145900394c8006070d0800040805747003240803cb80db80030a781b800269c5134002a080e1890005c880466c0ffc001e08024cb003480803c080006147e2a880cc0800755008d30804e080385300170480202313a4007e08057130020a881122dceac006c0851311000054803e1263e00258080363500a99084320934e7f00001c803604a5a0004808034e102f39080ba38845c003a0800a7b01edc8801408002871e350080a0080061f1529408054080044fa4b038804e73a064003c0800c1102d1a481203a803c002a0800c5f086d3080020363d4009408048b90003fc804e037698000c0577b0002a0abbb0b00000c804e,
  0x80006b0eb6e080140b6e1800287fd4d80062080124103ca84808e0cbe08002a03534c001259e8900054080095f19ab988068047f980132024014009a08002d7080036d02cf410014080232f003928800a9dc5cc000c8cde940044081cd83001034802e066678008608037610387a480644bac8c0072080359900ddd0808a03087c00080804a1d00cf4c86a60800419040ce08090080ece9000e40800602baac0002080116f00107080600800a13019250800608f525700005c804208000e303b920805801e570007808007cf004bc0808401b558002c79a120004203c53c001208027b900e8b88144080da0f000f10802e0800a9900b67c803e588298000a0806d39000a1480020800a810047c0801262410c003a3791e8007e0867f81000024810a0803c970004888046080a0570013ec80e4040cec02a807c5bc03720244f0003414b1e80044,
  0x5e84d400120804e950004988012080f1af005b2c807a0800e5d04543080b208025310103748002021e180006158c840028080026500ecdc80180362ac012e080083f0e2ac081cc082db57000378815c03597000240800335080058f007e79018808000950572d8820a08036e3001f64801c080006504c98c809606efa0009e09664a100001c802e080016137690880380802ce30006b880160785040020080398b000c2c806c0bdbe4005a3828a0009605a28c00764d0c8800660801229003a44809e0800107287800800408140dd001818809c099fc00050080150b00f32080be080094f081dbc8032080001f08000c11ee24105640800e27480058801e0806511004aec800481f12c00080ca8d65000004804608018c703e3b8803e466f0c000a031ff8001e0a51fe700000c80ba08437350000788014080015d0165d0801c080109d0b9b38809c080068501e840801a086a3a50001548108074fec00120800955007c78801c,
  0x8016690069c880540802e57004000809c0294c8003ac72da400540800b57002d9c801e26991000120800067080017b088285003005d66c001a021fb80040adb1e8026408043c7006270808436adb80012080cb7100012c80140800a1f00247c80a8080010f00f8ec8004080138b0eee9c8044087f8970001548016081c3001104f2e9000224f4e74002408002ef009d5c802c0f23bc00ba080056502d12883be083fc9700006c802aceb5d8001267b924002a041d30008c0de4d80036426484001e080229d010510805449c74800120800ddb006a048004080187d0014ac80180800f6b4b7c14805608107e70052a0819e7266dc040808001eb01f07c80280800f4306390c80300800c5f00255c800c09a77c0048080085f0043148008045484000a0830d57000168801208000e34d8be4804a0802b3103d2a0800acfeebc005603b120001608016d922dbd48054,
  0x7742f8036a080980b00117c80140803ae500048480a6109b60001a082bbe5000134802e08000e5ca44f080ae08237e50005ac80180bf2bc0042084a93f0000c080740a377800280e1bb800b408a660002611c8fc00100808119004e6c803068403c00b00816f0f000fa48172816450005c080032908004c10114b900360e6c74002408056d5008174810201fa6000fab232b401c484c934035208000bfa6a40080ea4e9b4c001a08009f50e8cd880c611a1040004036cb400200318340006080836f010c4880463a445400180800cf700114c80240800095080016f037975008408004ff010dac8020097da400d066654c015c080032b0142bc800e0801bc5000b7880ea080147501d87c8060d3c36c008208005150aee40801e375f2400c808148d300013c80cc263434003608029d7000b5080520800f0702d06c803c08028db086b74810a08000f1247840830c,
  0x803d3f0005e08016080201b001f2c800c2ae5d400a208003d70067c8c0f63ba54c003e08029650339108028551820002a02a894010408558f50000bc820808001c907572c808a08000bf1e1620800608120b300126c80fe0808e1500483880421249ac001e080229f002498808808101870015a88018080020b3aeb58802c080314b002540804e05925400224bfea0001a0800b990126ec8082080014b915618820c0800fb300151081320801db702ec8481b00800e27038cbc804208022750054c8802e0888f2100006c802c08370400400802c87031cec800808000e901363c800a08001e708002bd00bc7100800a35e430000108046080399b001224807e31a5f8004e08000f102322c8078080011bd7b3a481ca080015d00eb788048082c6fb0000e88148083a0b500007880660802c410021248044080028304084480462045b8004808001670129488026080158f0f2f6c806424956400b601dfa8006a0805945005bbc803226a680012c,
  0x384da800de0471ac0082082a1130002b8801208194990002dc801208001c107797080140800a7b0a30e8800a08000a308000c708262d004a080008b08001f7075b61001e025e8c001002b8540066b4154800128e092c002a07bb4000600801723010080806e0812f7700102480160835c090002588036080094f120f6c8042080008b143b3880e40802a8b03a2c0837408076850049d8801cb5cb600084d85178004808000b308000c55bc4e9000844ae380034082cdd100009080500845ef50003b0807808149a700010081a21cc59c00f804211c01f81f05d4001e08007cf00c5e0811401a1f8001e24da2400040802a5f000774802c0826d8f000574803c3f608c001008007c300483c801a0801607006e50801608001cf00912c802449b8f4002c3812b4001e057248001605c1b4001e080048b0091e0801a37fa3c01e0183d64028e0800a1f04cd90800a08003f107cdc4800e,
  0x80ce4d000f0c80740778340028044f64004e306fc0001a32dcd40006041600005e053e8c00900646ec00120800d1313b000802c0802ba30009e8803c697750013c080001308002b335626902161ae7f4004e581130002095a070000608001510800185066a95000c1a1e5c0042afcac800d80805ae5000dd8816601e89403b4080142100477c80684af5e4007e080319f0296f880040800bc3354c30801808128cb000720809808008050029908022080026500d28480084428ec006c4428ac005a17d590007215b3e400ae0800ffb04b8b0804840b640009404543800600801cb702002880420800cb5001be4801e08029a70056b8801808bb4bf00001880140b35c00040532ec000b06f092000ba0800b89306434873207d7b80048080016706492880041bb490001e2fda5c003608f1d17000018805c08002331ff730806c,
  0x1df278001e01d8340006085cf2300016080c40bfb3801be49bd6c00184625ec000415f9840032080002b0dfd808034582528004448e5f000040801bd10009a880260da8f4002805382c008022a87c002e080064108edd080b408052ab02bc388080080010d18beb8800c210e9000060801b9100b7d48030080e933006b9c801608005951ecaf8804e08a66330000548084b5091400440812cf1002f74858c080005308000591761e500020b67b002da361bcc000c0251dc004415ad7400464eb5b0000204783400520800df3003438806c082b4e30005d0801208042430033cc802008388690002848012081600f0006b8805408314a50009e0800608286870000dc804805c98c001275b02000960836bc500006480120811999000b5080040801d710007c880200d0418000a0802f5701b3cc8024080008908005ad042235002a5d1278001201acac0030,
  0x80259d00a29c803ec1425805aa080134500410480e00803ad5006afc80a220756000c02f8660019813001000fc080061706194880060b0e3400041166f400127e27000018080002908000df057db1004408006d9022198804808002950603588006080025f12f19c8022032da8001e14fb14001208005ad005ce8806c0811a55000690800c0800e9507b438800202bc1c003a3b7de0006008017d51ddea0800208be2190000148058080058f7158fc802a07e3d8002a40e924002408001f30127a4800c324bdc00ae080005308000b53f994901140800ffd005be082be01bbc400c6080187d003b88859402d270001808000491284c0809e70088c000c08006531a4e6c802a43f2b8006008002e3007738801c1f0f20000609949510000248024067aac0002071dc8002a08000c7349ab480100cc3e4002c080cbd100063480421ceb48001885ecf80030,
  0x806085001564801e8b8868000a080098500621c801a0ce60000100802a1301c0e080387b011000520800aed00f9cc801206cd680008080028308004d5007079001e0809247005044807e615a600058080048b02b9b080b408159c10000a8800633b604003c04722c002008004b106f874807008003b3108924803c081f97900087c800c0800d030f3b04803c05eadc003025dcc4000c08000ad08005d102b0a5002c080c5c30009dc809a16561800020800287307d14800a4bdf8000685a5110056a1a832400e410000434c1a5c82f4081449500131c80f4063a14001e08027e3008298801204052400620800623004be0806a08016150011ac80560800259019fa0803408015910c6b588014080546d02efd080123d84fc000c080139f0276bc8016406bd8001eb8d3f4001808000c108000e901c0ed00022318d8000408011d1406dd0807e151bfc00487ab98c000808048310063c48070,
  0xef13000da15f83c002e08004450788a0804a03480400be7576b0014c0801e4d00086880780800c9d00af1880ee31056c01981fe99c018ece45200048311b900004080049d003c4880140802e330007a080040800e7d17a0a88002af44d4004608003b3082fc8814a086973d0000b48324080247f0010448072130d2800020800bf52bd84c801805e46c0012080550d002b9080b4b9b588003408000d32c886082940948d8006c080035f0068a08080080807700046080480e5370003c0c0c68008496f830001c08028bb022e188008080061100dc788124083cb0b00048080020801faf017fbc80129fdc7800825ec344000c08023450062dc809e08041f9002200804808d0b0004c192a0800bc3ba02000a20800595005f3c82a60a313000280805c75000a80801472b04800340800e1700285080804225d000180810873003640801e,
  0x300ac01727049a000fe672f4c000a08000ef04995080920800d030050b48004c8153400083c9b84006a181ec000540802795004548803c0800b2d224e20806e0335bc029204f92001760804a87002bb480d604489800380811a5f0002d8801204a3d4002465018c0036647fc00016080ac610007ec80802060cc0034793c8c00504e7e8c001c0febd4002a0800f17022f808006080867d000654806213fc700078099940002408034f1001198843c066c0000060805fb30003e4800604c338002a08004b1080058f0071650006020e08008608059e90003f48034081557d00045c808a7ab500003049caa00002036c74004e2a5800006c02c5580040d03f980008100002f2151388016080015d03c174808c0803857004f3c82620800a75005f7080326a6324001c08001a50249b4800e0804d1b012c588154,
  0x8006df00414080681651100042080127d00c704821c32b13c002e0800b110088f880da0801e2b0059b482820807d39001d20802e62820c002a03b2500060080035500e2b08002080011bc99e9c8022080033d0070c880300cc4080062080015d71baec82dc89736400424277d8001e0832c630004b4802208194210000d8808a080017504ffec800c26b6bc0096035a900080080002f0ea79080040d91b8002401bc60001e03431400120800133d2d80080c00800047080038b04b78102600cff40000a0804f7b0116c4811c0b78cd9000004808a20a9e000b808003cb011130804e080077902f25c8080080157d000c44803426571c00840804a4500222c80c61bbb98014008002bd00bf3880240804d5100e59080540802b330007b8804e04feac003c08030b900788c81420800061080010d3948f10002080476f01d444800401d1240036a8868800060802f0509e5bc8018a99af401ac,
  0x280e400706f6c9c010408014e700611c805e080077900ea0083d210241400060800755003ff0803603e124002608025970007a880120801feb016f4c80ea14882001388185900018080032b116b00809c0800377012b68803a4c5ccc006e01aa38000c74c9e000121ba5a4001692d93000a88b32c0003e042c94029e18c498002c080266900d45080700800cb309105080d40800815039428801c0801247032910807808000b308003a9013b0101ec032aa80204080011b035a6081e6080c6850005348008093464000605b9a8003c080004908001af05d141000c0801b47180128802a145aec000c080050959650c801e4fd6000058080046303855080980805ad30010a080d009348001b80807f87000710801c027c1800320800617003764801626be18003e13c4bc001008004ff006414801208024dd008b088002080143b0084bc808a0802be70658308118,
  0x8052450015ac80164fa6a00020296920001608090250022bc808c080cfd10008748010080059f004614800c0822ae90008c4803e080416b0009b8801e0803c97010bec803c423ecc00b8267ffc0002c360400318b4eb10046202470400ea5ccfa80006080133731e6d4802217ddc80014084e800048080269b003a70808a080e6d5000164802808001192b5f6c803c0800e8700e7e4802a0800a7b08c640800827e9f0008208011a10eb9bc80a2081d98d000168800e080c99d00023c80100800aa900300c805aac636800961d16cc0048038dfc00d2080028700e868801208001070cf24c8030080b5990002dc80360801b05004ff8801e0805c4700c4bc800c838a9400300dc134006011db1c0038080025100613c80760894b4d0000188030100001321eb988048080033501de6880027c2b9c010c100001f2bbdd48048082efaf000264807e080048b7a4cc0808a0800c910d43048104,
  0x863fe500026481400800b9900190c80220800fa700ea18804a0b328400820800409023700809c08015833317e881760809d0100037480060b7af0001008001330212d08006081546d002ae480aa822170007611f13c00c80800347029e0c805a08003a978dfa08048080067f054d3081ea0800edb0016bc81ce08003e50262e0801a0801cf9010ae481e697f66001320800e5912b68c80ca19b3a8006c02049000207a2af00028080000b313d4080020802ddf000704801209d21e7000008806a08005b3d8cf54806e07b7e800660adcb400160996f0002008032170058d080640cccd8001e0800223123f3c8006080091d022ce0800e03c73c00e2022ec0001425cc180046100001784141c84441a4b94005c0802a4f082b64800603034000544b663801ae0800a9701578c809e01a380004c08010c920a3a88014080253d101fc080280800e3572465080ae3ccccc0164,
  0x805aa9004c548028052d640008080013d0e3f9c804808001330819348018c66d4c007e0801ad70197a8802205e884001a256b10002808343bd0007808032080af7f0013c4804016e4a4003808001f7021aac83d80428d400420808c6f001b58801c0800139080035f01fd41000c11fc88007845a5d80026081081700167c825c080066506e16c81100a71dc001e08267d10000988010240108003e099ae4002a080fde500207880180394d800160802be700128480541fcbb400381424cc00a2080b4670063d0803a05c0940044080008308005d5052f3500540896f0d000094804e08046390041f0804008004a303c030803c08054610004088182068e340016080017501ce1880380803e0f0129288004082bd1700057080120803c29032c94812c04c82401b01dc5bc01562443c80026080023302e86480c60800025088db081184d01c0000e0f9d5400420801ab1000aa08022,
  0x8010af0017c480a8080214907d31c802ab2f650002408008e900f7f8800e080089b038fd4802e08044590013b08012083ce21000264807a080048b00d318801808000bf080010f028fe90054092f317000020802213e7a400d408034d30154cc8382080240b0336908150085d6ef000090802008007f70039d080340c0b8800083666b80030080ec29001408802808004cf1e871880ce0800a7f004424846608003b901a040801208004a929d15c80380800b110045f4802e0800029080005929a8110012080766900054c800cd344240054a2192c000e5023100018080098fc23c2080160da76c00061155a8000e080d013005cb480060808cc5000640805e080082708e4dc810eba53b800ae10000291c4acc80020859f1b0000288048080006122ce58801e25a14c00120809557000988806c08431ad00004081000803a31003e408158309a10000a0b033400660800d556996f080140800c251563c8807808005e703b8a880480801b310ea1888012,
  0x8002a1143570802a08001c98795d482ec08012530062ac813e08fd4ff000048806e030094000a080208907174881e201d63c02800800e09003bc4808c080010d08004190219450070133464000802d1cc00520237d800080800095017ae880362a624401b44fc55400084a04dc0028650d54003828ff9c00940a9cf0900000c800c080049304184480080857f290002248174080891b002944812c08053ef000f0482040802027001bbc800a08069650081d8800c8b9dd00006027f0c001808008f50027fc80060800e75045cd880680808021000808801c0802b6900a500803005be6001d00860cbf00010083fc29e4c80114080017503f92080163f582c002a247da0000601f25400a208002873f2550804a08004d51d01ec803c080d17d0045ac801c08080db000594807e080014b013c50808408001256455288018bedad8001208001e704182c800604dcb8001e080cc1d000444809c,
  0xca082400800802905007db4808a038e40030c6037e801da084c8fd0001e4805a0801f4b0013c081fe15237400a2085217b000080801008060650005a0805a080024b83b65c800c08088fd0028bc80300800ae5024aa4800c0801d9f070a64809858d50c0004813aa40090082bc2100027c806c08b7c3b00003c8012080122b002f28800c08010250028508018142380005a0653ac004e08000e5080012534bdb1038602619400240800679047cfc800a0800295084918803c080002508002f91639b10044082d6b9000088802a1d068c00280f378c0018044c04010a567ca001f80821a3100013081780800cb900780080441d51d800106425e8002408001af103470805a0f44ac00140801fa50109dc800408001fd037644800608015c10a51e0805c7be0d800340800445003900802c0804c93000368802826c38800e00289a8001e0801d710669ec801cd9ffbc0012080443b0012008098,
  0x800115080016108a841001208012af14a324800e080009703fe0080c4a353a800020b6954004840792400a298f6600274080263f05a0a881a01e8a28001857cab800342f2f20003c080325d00f828800e08002cf01a4ac801808065e3000cd480120a5b68000483a210006c083c5800200c25a802a6080300d0052548136081853b0002a080a8080a427002df0800c10000c70f79388098aced4800dc080017b0b6010844c074e880010080006b08000c15d7cf90008080127900cf38801624da4c0026dc27300084081cdc300165880408e19e80018c139f8002a080031d03c5dc80140803103006c5c80160290d000125c6ebc001802cf040038046514000ab99268003ca411e00048080187d000cf0800808000df08001c10634c1000c381088006a8ba34c005c080010f081b3c801208003f108165880840801ad5005d708048080303b0033208046,
  0x1c18c002e08002230df8008050080067f020660806a0622bc0054968c94003e080edf500372880221f149c001e08bd2800360803a5b0014348098047824005e0803bd100063080ce080c55f007a4482dc33b734006a0c346800ce094ce4001808010c90115cc8028186d7400cc080dd2300438c801208915d30000f08294080008b1e8c288048080df870008b880b6080613900037c80be08000490c3cf080f8080038b19ac00801208370e50002bc8012a20c98009a0804937000a44801a081598f000970809a080017b03471c807e0801d710022e081380260700228080098500d920800808001330851b080c0078a90002409ff67300000880040d158000602250c0003804c490006a0b92bc0032116f9800ee080848b005ae4800eae3ce000580874b003aa046ef40016223cb0018e0805bf100094480780b9e881000004804608061b5012378800c,
  0x8955fd00008480020939e000be285474000c078c9c005a0800aed04c21880420a5a44002c62e4fc001ea06e4000060699040040aae62c00480802c35001c2c80bc08025970584b4815409690c000c080120d03a2e480440867a6f00007c802e08310430000d880020800469031e5c804030f7d400141f99e400540821d0f00009480be9356b801dc198280006a414a74012608161d70008a0807e28008c0156161898005a033b7c0092a7ea60017e745644003c08042d300111c8032081a0e10003988048080050b0a811881de0800c2f83df9c80080b621c00060812b2300076080424732040012053ff800100800257006fa880260801505004264801c080040703a584800e0dd2b800b471ced00288088701f000040811408004c101b848800408016a90118b0804e0213cc00b6080098919ba28804c01ffb0004a,
  0x8c92f80036886fa400300805e1b000384802a08009eb0ec80880140800685042ad0808808001cf01746080840800f5b017b3880080800fe90b2bf880906121e800b208003ad00585c803662c8380006080cff100021c801208010a305c17880a208004a903f0fc803601ed08019a08020b105f9e4806a0802d070188d080488df7e002f668944400460801c8d009a3880724bb5ec0120084ec0b0003cc84b60fa788000e310fac001689e1700008080999b00a9c08012ce1cc4003408000250de1448002085406100013080420801acf00c5e4804808c35ed00001c80340800139080038b0158ad00300804dcf00221480fc080037706ebec80500f92bc004e0801d69002560801c03c618018e08003b30056e4809a080277702317880560808da7000b448022160308000808000470800277034fa9002a0e10f40052080002b0800061183421001a0bebf402ca0a4f2ad000008833008002c5036128807c0801c130e580080ae,
  0x3ba7b0005a08006fb72dca480120804bbb00052880088433280040bbbe28009c08183070012f0803602d95400422f304000740d8d4801b408439570000f0807a0800bb90046cc80640933e4031208000b30b09108246080011502d384801201c9e0001a08282f7000074807e03bc900034080c04700a03880200edc28005e080055708005ab0046a500a20800b652d70f88008125ee8001ec9cf440046092610000c080baaf0009d88014079db0000a3e628c00020800cf1001e0880760865ec004a080295d01c1f880182c237800060807bb300c964801801bf8c003c35c48c0036082265b0008f88378081d2190001b884fe080203300225480a20802f0b00c2d8802a303254000c25e4e4005e09e8b0000e81691c001286f830007c08000d30183d8803c08004195c4c008060080037324a2c0808a2d41c4004208005cb13f5788018,
  0x2561c000603071800280652f8002608535d30000ac80c0034dbc0006082996b000410803c028bb8001e08104530023b4800c7c1f6c00120800bcb02710080305a15a000609d2aa000040800985004e18802a08005170077c480366afa8800440809ebf000470801e0804c150010c4801008001fd00ed3c805a44928000241e9d9800140be7b00030080083f157db0804c080004908000a31bd33900060800eef0144cc80bc080038b028ef4860c0801e13003b24837c73b45c0092080489b000f20804cb832780054937fe0000e4e2e0c000a08040430018f0809cb3d798001a52535c0004080fbf3000144804207e498001208071ad000354800608007b50024d88002080239502d104801e082963b0005788048086027d000098800c1794a0001c055068001408001f3008380802e08669350001ec8072080119b04c1408038d07ab0002e60fabc0012,
  0x80581500c084804e02cda800440c5f00003402c088005c4acf20000c07b208009a3cdeb40006080a039000408802408000b3191040804e0800097080046301b57d0090080bae3004284801e08103ed000138800671ccdc001a0eb3580058080052700385880b0437848000c152de0049608086410001d482f60a1668003c080b3e1002270804208015f70ad26c80700803feb002bd480620808321002ae880060b18fc001804dbb4007c0baf6c002a0802011001f208024180000569d60880180800ad900658880900807af90049f880201b98d8000408013c3002f408018125790006808017a5001240804208021b3002c5480160809a9d00f4b080082e6700001e2ccadc000a01d670001e01dcc4002c08000e5080020b01fad5003a119b08007a080232f01fe0480b20803e0f0004b080782167e002ee08058df02be6c8444100224003c0800c5f0703a480b0,
  0x80015108006ad00dc8100600666c0008c071408005a0800fe902121480f40800cbb11b3d480b0111fac00be0800b8d1ecb7080080812c53001760805e0dba2c00e40ba9b4010208006cd0b2d888254ae47b00316083db97000204801eafd628000638106c00182ade84004402c2ac003c08030010028ac80940801b9d01f0a48008080040705bebc8016080003b065838800e712ea400100801b6b001a7c802ab42958000c080b6db0005408050080025f0312208024093058002808007573b09e8804408004ebae008080340911b8002c0208c0005a089a70f0000ac80283ee47c0050080078d008ce48022080066500229880a20fcfe40008080030104840c802e0801025483918800e41425c00903d58d40336080026b00e48080ee0e7bc4001e8674080012080211301ce6c800ea2918801de0800059080027715522d00021205f8018c0807b8b0047908016,
  0x80041b45b91080d211bb2400260bd62000820375fc0014db3874000a08006f7013fe08006bce1f4003208028130cbf9080600801837094b10801e08014e301e0dc80a20803d85003a30804608003fd00377480200262e40072022180007e3ec7ec00040800455b8cc2c801e08007db0237c080b4080299b0009188018088ed800e408000a751f36081340293c80048048ff8004e08000e301022c8052151878015211050c00dc08000e567a5a4823c30dff4024c04d1dc000c08000b50800101062fd5004608001b704e31880140804b6501fa90804001b75000d8080e657000b40807208099cb001524800811cf14001e02d3d0003a08000670e5d94802a12c378002401d4000078595530003e0847f5f000104805201fa100002080013709f04480121425c8002e08028c1000f24803e0360b000526ec4fc001e414e100048,
  0x823c5f000728801254b73401c0080b0cb00189c80e00801b55199f1c805a08027af000f80802255bf9c00020802665012cc88054080290500a5d081682e1cc0002205a57c0018046a4c00385f5d8c003c08003a10e5e8c80040919bc00780a75d4005a08005cb0325088104045eb0000c0800df304f2e880f40800bcb0a1bb083cc08001858b0308818003eec8024c081e4a30001808062300afc000401f35c0078080329f0048848014080e22d000724804e0828bbf000e0080060800a9f0beabc80340aa0dc0002147e78004e0800b65038464803a08017f3003d0880560807dd50003f4800a604ba8009e0812c950001b4800a66436800122984ac00020800c11054bc08024080c383000568800c08003b94867a080c698f7ac006a0803f7d00108080180802beb01ef3081b004be1000360801181001bcc830219778002a4080050b0800641005b69023c08004c70349c08058,
  0x80ac37004fa4800208006f10020a880280800a9344b4e88008080735b011258809008001330360b8801c08000470800119ac026100260801727034294803408000590289ec800c36ca4401640806fcd006cdc8460083d00f00020480060800139077a008060080145905d840801e089d3cf00003c800e1f959800120c7dfc005a03e4500012082595b000064837e080026508003a100f1110004618948005a0807e2900152480180a1175100000c804408064f90021ac8096230f50008e080059505673c800807fa4400828c532000c03955e000f208003f10212248030544ae4007609f3300002080030508003b30211b50244082101900041480f208047cb00bf0081800800fbb018e0080340841fe7000078801406bcb000169dcc5c002408010e73ff09c805a094de8007e1f40940038080be8b00312480221d3118006208005d109f6a481c20800eb736a8708142183d7400181e197401141651bc006e,
  0x8111e5000300809608003135eba5c801850d2ac00320810a41000bc080187a56f000a8034940007029d9600098080c7bd0053508054085205100009880a2025d14002a0932ca9000010804e082860f000e24808407bbb4002a080007f030b9880cc080045d06026080963333c400a204fd3000221f84a4004257eec8000e080683b000b3c80541598ec008208016bd002d60807890999000380803145024c80836c08178c90002a8800c1404d000c008008db06523080041eea4800d408005e700a460802a09769c001c07560c0002080014b91d4b0801c080147507de38809e03e2b4001008005cb08006df0041c500120805b1902e9688050055fa8002e,
]

theorem S0 : RSFrame.seg 52065190000000 52065190997380 0x410400000110500114000114100000414410014410114514414004514104514105515511555515545515555144504544115555145545155111555501155541155550555554555554555155554515555555554555155555505545555555555515555555545155545155555155555155545554555155555554555555555555555545155155555555555555555555545555555555555555555545555555145555555545555555555155155555555555545555555155555155155555555555555555555545555155555155555555555555555555555555145555155555555155555545545555555555555555555555555545555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065189991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065190000000 52065191000000 52065190997380 0x410400000110500114000114100000414410014410114514414004514104514105515511555515545515555144504544115555145545155111555501155541155550555554555554555155554515555555554555155555505545555555555515555555545155545155555155555155545554555155555554555555555555555545155155555555555555555555545555555555555555555545555555145555555545555555555155155555555555545555555155555155155555555555555555555545555155555155555555555555555555555555145555155555555155555545545555555555555555555555555545555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065190 * 1000000 ≤ n → n < 52065191 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065190000000 52065189991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065190 <= b) (hhi : b < 52065191) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065190 52065191 RSData.cov b hb hlo hhi
