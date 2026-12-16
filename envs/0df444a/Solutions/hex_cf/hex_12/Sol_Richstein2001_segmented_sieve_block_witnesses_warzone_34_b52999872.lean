-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999872
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:38.445198+00:00
-- url     : https://prove2.me/submissions/2ac016d0-17de-4a1c-8a9a-34947cef5492

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999872. Every even n in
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
  0x80a7b100a944802a080015100d45880140802d61005aa0801c0c9708005c086e10d00005080cc08006fb006b68807c0800fad1f15208054021378001e4a8cbc006c3f195c0012080031300b280802a16e2ac004408018df08fadc807208000670be3408060780200008e080279b00ac4480c202dda0001c08059d1005598805c084c6f90000d0806a080099bddfd9c8018251094004a08000a391f08880c40800d6901c77080262e74f40076080dcdf0054d8803207e694041e48f43803620801b590a7a1c801e080009d080013302aff9008212ac1400361141c8000e3fed7c00ba7e0c88000a08148010004d4807e080118d0038b8802c080003b2a8ed0803a930084004208006c5041598803c0802e0d01b7e0800e146404001c11e464001209e567d0000188032080653f0005ec80420800a7f06d0c080900412a0000c08638ab0000c880be0819c1f00021c80327a7ad81618,
  0x80415900f8b0801c214c6800300818f37000d9880c0081173b001968806602094c002c0833f850003f4800a080004f07230080360800d0f005a24801e3787080002488434001c080098f06680480486f3264006c08001fd08c7fc8030345bac00f802d6c4023402e94c00d8105d3c027002f54c035a31fe98001c2e8780001e3e79e40024080003b080007f08f16d003608003e53f5e50801808061c9006660800c4e5e980060080085d00cbe8802c080167500f890800408001f3038238806e0801afb0d29f48006034ac00042083a5770001048004080112700494480120670b0001e080265300e34c809e0803f65007af88034278970000605564400c008148d30001a480020805399018ca0824a0814c2d001a94801a6921c8002e67a46c003219e8080046028dac0126080000d467ac0835c187b88006050a6b8003c060590003a,
  0x80bed900061c801c081f9c00664a8920018608005f3002c6481c8099e3d9000024810e0803299005268850408044230008a080440801169001568800a081f607000b7c8012dd2620001a24e11c00240804c7f00105480122f780000b408064f700cde880cc01df0000940804c2d018d0880140c1570000a0809cbf004c2c802c0864def00005c800615b1e8001652190400020e309800040800e9b002700801806b1f0006c08027530fa93880324b12ac006c080050b00d694805a6b312801b001a4c80054dc7c000076047a3c015c0642e400500803cf70042a48534080003d2913d4800601d7580040cdc518003e08009ad0019f48018d00f1c001e08fdc75000020806a08095ad00180c8024097eb400683646b4000a03e8e000080ef3b0006c0687680016bf9e1400029d97c8001c080071f01a7308020,
  0x45bc8000aadcc1c00188a18b40080080086907f8048076080d6870019c8824e0425a4001202f9f8001e0da6bc001608000a3483a5080cc6d045800720800529ba8f7c80240807bf100f75c8018080e27900149480140b0804000c177fdc001c080076d0288e48018080f9e9004284801a051ac0005e23354400120ad8e000e0a8772003240808a8500ace88336080771d00463c8028bdc1bc000202e0d8000c0800c31021100809a08038330033e480180802e0300b4cc800627333000320888a1100001c80a04ed884001a01ae58007e08008e1003aac801c08094e1004fd4803649c7b800ba080d7cb000174800c084c97900003c8002459ed800160dda0c008a4f7f58003c080338300057080480801d2103024080c6081603d0000e480504a5eec003a0800455082320801406f298001c0717c000069837b40008,
  0x12fffc00f00801ec707425c805a04f0380030129498005c075a300192080440901e0ec800c29241400063a5ae8001c081c2250007b080541a15e80024871620012608002a5016074817a08004b101b8a080120822b4d000e6480426262f80062082c06b0008b48136080015d01255880d81c21f802ca0800c31077c1c80080807b3b00094c802a08002651d59a08012050dd4001874fb340058080399b0014348026080016108001a5085d91009608372970001048030080233309532c801608000530800133040c690012044d8400060800e2f00259880440f6da0006a080018d080092300aecd0194be33dc0316d1c418000246bb0c0042080146f002990800a96f92400620a8028002e080030500b8bc8060080145904fd948008080785300d93c806a08074fb01bc4880420800469029f7c8032080260f05c17080640230280032080000b148fac80ee0801b47200a78800c080003d0800313198b110014,
  0x8006a300d578828408006851270c08016080042d0165e4801208000e905a090800c0523c8003e20d2fc004e0800199080058101e14100540800c2505a3f8802e080018d11b5848036089486500003080a801bd800032a1fe1c01482e11840026080017ba9f3408048166570004608018670fd2b4825a08005c9012d708058080215b0012c0804e08002ab0159e4800e0802141003e4880280800a93ccd54880ba080b20100b424806e07b50800280f2cb800b60bb86402881761c4000a165d68002a08433f900012c801208043ed00111080060db21c000e080038f0062188088080095500283880180801357100e4880680a42580042080010d04384c81380821c470000dc8112080015d08003d1023f4102a608053ff0183248002080792500089080120800dcd014ca4803a08024bb062d1881040800aed009f108054b2706800ea084b1370002fc820a08000f16a8ec080120415cc002408018f5178b0480103673ec003c,
  0x8014b100114c8032032360021c080733d0002d88022080766f0153fc8062470ea000d608001f30c71048072035df0001a287b54009a274b18002008020a104bcf88004080028d38c460802408001a32eb918806608007450c85d4803c0801073003a4481920caa10023401f96801e6080006d3439a4801a080017b024298803a39ddf4000e025dd800b408b5645000070800c080465d03a348803a080771b00078c8056096bc8000408453d900039080260cfb84006408128d70031ec805a08015f7001ab8806c080009d03dfb0821206e67400960806d730035608018184270002e0835f0b000054806808036bb04b03480a208000e90cb000801008000df1deb60804a0c550400063541c00072080078b00514480420337e800180573f80004071a60002a7bf87c00020d52380024412100005e4e8e5c007451b12c021c0801583006c2c802e,
  0x80986f00371c8016080010708001250de42100ae080060703723c80680801ac90067f480a808035bf00058c8112080016f014d00827c080b6630008e88026477e0c00282d750c00c809367c001e080026b046220809a1228a4009c0806fbb0020ac82d208000df08001eb01301100a8080514700b0c0803408005290e2518800808aa305000058804816eb080012c249d4002a08070c3000dc080402c8a4000141ae558002e8dad4c0018021dec003c080b6a50023c4808a080006b27300080980802807019e70805e08000532af6b4800e11135800062e5934001008008cb03c7a48122081127f0005d88378082149f0000b883b80821ed7000138801808e46c50000188006080161901bf0c80320831f2b000128809413aca0003208020c5127da4809c08011690f6704810e0800b03010378800a080184300261c800c080011902a594800c080244d00156c804e53cb68008408086c5002640804e080585500056480140800d3f0407a4801c,
  0x800d85026f1c8014d6373c006608000c5077d8080e4080016102d9f8825808009a30019d880b4080094d40816081a808803bf000150804408029750a8c28803a08106310015fc8020088de8d000064809a1fdca00042080586d0050648030082d80900026480c226c6f8003a0800b5d0223bc806e08002835c7128803659a3d400d0080082391383c809c08093550001bc80724b0c00000c082fd1700064880aa01b7f4004ed777180084978d70009a10e53400e608d070004c9fe328008a0804bcb02471481220801f9707720080ac0800053349998803838042800484b486801fc0800d87113af080c80802ba9013ba080300834dbd000440804008054410018c08134080044340d968800a08e224000806b2ac00425a6c1002b60982fe700000c800608030cb004ae8802c042b200066019e740028080ae9b0004ec8098af248400c60800c890084588082080067f00be14805c,
  0x809e8f0005b480280815af30004ec806608039af00bc408008b4d3900198127880012615166c04f808026c300256480123c9460006608257c0022338d90000c0c3bb8003220b78c007008a984005a079800002408001a306e71880780800347732798804a0800a9300dd5c80460817d73000138803c0806b87000990802a068e74003c01f53c009608000fb010398806898a8d80054bb52c0001c1489f8000c0800bc302e4708050080016169737080e808001af65a30080e608000c50125448060080044f3e955480ca298da002784c7bf002e008000e9080038f06bfd1003e024b9c0028080204d02d26480261663b8000a0493a400440833fbb00047c8028db0804005a08012df00379880328d5c8c00fa08024af0e076081823abeb400c4080277f0db90c807a080bfad001420802e080006b08000e91bcedd001e85fde800422bc1ac0108,
  0x802ddf0476ec802a08014b7000d48800a0fe0c4006c08236d50001448006080024108005930143d1003687fda4000e4769080088080d081000978802a123d74000c0807aa5001ac480261050e00082b8f0ec0054080222b120d74804e0810d350000d881dc3cb1a0001006e700001a0e9b4c009a0ae5e8001808b235b0000a88002168d34000a080a3c7002c10804803abc0034e0fdb0c038a4df31000181dca6000323d7e0c000ccf8014000c0ce16a300000480120802d4d00156880048d3ae0002c196c18001008023510e2f08808c08019930169d080d2084155d0001dc80d21d81a8012c080f8a100385080880dd22000440809043006bd8804c0800ffd14a0c0808a4aae7c008a73282800440801877017990800408005f30065288008080469d03ea0880280800269008868801808001390291188026209d1400641966ec0044,
  0xdad324003c08021130568ec802c9db8e40022080036d00ff6080565b61e401440802d6100460c83603d65640420097bd400282965d4001a053af800a00c26e800126a5bf400240800755003edc803808150fd002bcc801c081d945000d2c805008000a701b28c8088080011b050db4803e0286b8005e180c8400060b14e00036bcef5c00600809c9d003ffc80140bbd8c0046080028d00a8c080680344b0001e060cdc000a08000f16fcd208030080009523cdc0803c088d5cf0000488020080064711e0a880101bbb38001e0d24ec000e084bffd000070801c08001d31ea2d8803e08103450001e4801c1b05f4004e08009f70109c880961a4a8c00a208dfd800b4080463300153080380412c006a80802635006fb0813834b58000be08001eb15279c80260803059003d48800c021220003a2295e400320800425a7afb88006,
  0x38914003008002f901b0ec80060803d21002e30803c314c98001c08024a10ceee0802008250e70001a0805a87cf3400240802ce3005e24805408003fb00f57480060800b9902b070812c13ebd8001c7b7b6000182dafb0000c5fb3680014030d100018080001708000a70ac0c10004024648004e0800a9702100c80620801dc5000cc880042225700002069f1c0076080102502d4e080844bde180012080457d000624810208033a3018150802a080052700a044800c0800c7342ed548030080009d04971c803c02d144014c3feeb4061602ef3800244eb8200128080075502cb10804606dbe400f002ff34000808018b900176c802408030c700ed8c80280807d9f000c0c800e084d51f000220801e0801db7001abc8006080013779c9d8802803aa58003c080009d13431080c21f157c004c08002e72fa084804808085eb0002948044080499700190480060806971001790802e,
  0x4b434005a170eb8004e0805e4500107c80460804dc900b9a080a2080006508000830d002d00120801a690039a880147aedb000ac081a68002608001a39b558c801c08043eb04808480b603b6c8001612ab0c0056384d1000a008edd0002a06822c02e408381cd00006481680805afb001f7c80d629b2780014085464f0000d080041158a8009024043800024ba3e4001c01baec00480269dc000e08025f70f36a081da1e25ac008208015910c06d8800c08002ef0180908030080008b08000ef07ea5101a008002b30173f08040031ad0002a9b954401040779ec00540854a1900003480480845c4300017c80229fce8800685350a8017408003d708005d100a461032e080085f8c430c8060037b54008c080b0e900256c801632cdc000242a3918001408266f500011080842d43a800048223c000ba0816a510010a4827608003b3031ce08032,
  0x800f070052fc80965612e000d02301c0003e08009351fd0b480be08001bb010db88018080c1330079f880060800cf107914c807208094c3000288801e0809b930007ec80360800c2f176700811a0381b400140807e3500976480780800cfb00338c805a49f90000280808861001e9080aa01ce2c00a008007bb01808481d0a80bd400180b60740150083a8a3000304806041f534005a64712800a0080164f16db38802c02672000342f3988006c1833600066080020b0fb4b480260a5cd2d0000088250036768003c0726f0000c080008901af58800808041bf00246880164c22f400202af22c00b81c78ec002a08000b5073cf880140800119027fb0800c1c3d480058034b48036e92864c009a0a2a38007808e68c9000018819208001a309156c8036099c8ad0000188014391c1000220800599005bec80bc2503dc00360800d21095f7882a6,
  0x1af7f8001c0801bd702d9c0803c5124d800320803215000bbc801c0800b2300b694804e083d6510003308042080fa5b0023f480260457c00030083a28f0000a080cc05f7980010aa0c58001808b006b0000188008020c78004e2239cc004606b1c0001e08001150ca1ac8002206b00003a0802e3f06525c800808008292f5154802a080048b187f1880d626b71c00360803b23000bd0826409229801e20871af10000a4802e080d8fb00436881f41527400124080004f036588815c08125db00084080a20800cbb0114cc8008041194005e8a3e7000061efc0c00180805fd50056c48002148a500006080c7d5004dbc803609eae1d000008801c994a4000140808fb7007688812a104f6400f8080044300de7c819208059d102ec7083b8081e5950000c080e40802c6900ba188014283750004808001e70098c08064081551500055880740810673000590801e08031ff0609048024,
  0x8001330104dc8210080227f0020dc82723ebf88001c08174bb000210801208104bd0003fc800205fba800280a64e80020092aabd0000388022283e3c00320803ba706c950802a0880be500008c80e4083646700022c803413f68c008c080554f01930c808a1c68a0005a0759c4001608000f1063240808018a84002a40826ff9000a08810a059a4c026212cd2000860800ef902ad2480ee0806cfd0007988008080008b01a518806c22e050007e04303c009a0811e15000120805c080187f00cb4880220893abd0000248014080015b1d903c800a09c5b05000018802408008290072608012090c0c0042c20fe80062c0c374004608000f102e5d8801265825400022baf0000a60808509010e6c80240e4dbc00324f235800a808053b9002228808a08bb6f1000014809a090ff000c803da20070c080485500037880200db7b800d00f82f80038,
  0x80092f011090818c08a3301000068823840de38002a09ad05300000c801a0f6fe00030080052900e98080de08001f7080024b00e63d000a0804d270069f0806c05f2c8000c080e6f3006cc08002080642b00875c8106080385f000750809e0ed7f40016080013d00b71880425727cc000e058078002408002590adf2080220800c958b3734800e144d00007e1dd91c0150080e7df00010481bc0802263000874802203c5e80060089501b0001088080080a74d00242880d208020fb08e6cc83309dd9440040083aadb0001748066080025906019880ec1adc400048080010d080022d00ebd1004203aa9c0004080008908000f1056cf500b408004fd00a41c801e0e9a00006605a50400a85f1b4c006c08008e1036a74803006fccc007e032310000e1da0dc015415267c00a470670c015a06c0f0007408017b30f617880780803577021f2880a82a1928008a080035b5120fc8064,
  0x8017b303e634800801f78c00460f7de80006a9dc94003208081b30017a8806a0800295124e54800c7ba70400560800f17001b50806673210c00360803299004408803c080006b08198080be08044230003cc808008029e9001f9c800a0a02f001040800bc300140881660c993c00660809575009b70803203166c00066a1660007008001b7267f0080a40f84c800760801c8b05090480380b8923d000004801608017e1002fd0802008022030024d081066b28cc048256dca000100800355206040805a5a4e6c001a0c5f08001608013870b6ff4801e08045c70399308024021ac8003e84484c004008be85b000054800e0800da317005080480800f9500668080120800223009e14803408058df002a6c807233b13001b204c58c032e08006bb08006d90041d1001204239c000ed89e3000180805c51003fa0800c08155930004d880280805d5b000438801808029c3000a98802c,
  0x8000fb479ba8801c080142f037aa0806e24809c00a238944000480800c611a587080822865fc00180ac142d00000c80b40803eb900075c8014080a29b00c284804802f15c004808150f70001dc80c4080474b0019ec80ae08017ff004e78800c03bfd00050082577d0000708036080a699000f4480541e1564014802a3b4070a3e53d8000a0800f5b01301480065a1488002c081381f000400801c0800287d996f88018c4e0a80074257510001608049450005c4803808009e300fd548048080050301eeec805e082bbd900022880062643b4000811007400460800e210083a08050080035b026c80803c091868006423a0c00006080144d009e648054082c92100011480840818d9d0006cc80860e87780130240b8800fe57769c000a2a6678000203a89400fa08000b3014a9080fe08005930040dc84de080005311ed2880300801499024078800604adb4000c,
  0xb4c120000c08015d703e3e8801e080245f0016748024bc26ec0074080189b0844fc80065e0b50000a08006cd3710f4800803b7bc014a0800b15125a888010b8084800080804a390194188078a236c801c208043f1000584847208142810002d0836e08001a30094b4801625f3c8002a13f494000c8c180400320c2618000408004196e10308018080015d0495008014080da0f0020d88016141e4c001a08079670002a8801808033a300ba288004208d4000ea0800ceb016fd4800c0800043080008b06bfc500140626840024080c2cf0030348030094410d00002c800a081b22d000930801e081b4f70007d4804814c97c001e08008db188c888012843d14001e547b7800740816987000520801e08000ad179a2c80720807aa500040086f603a4e400d608029650005e8803c080068590e13080081000a000ac0800a6103c1f8800817ac880034081bef300189080120802b3f00054c80aa,
  0x801855001de8800608220850000e4801a02ee08008a09a29cf00001c80760ca1e8005c0a09000046022ecc01fe02485800c8080fb2d0000e8805a84823400160800eef00ebf885b82297e800b62ef2d4003603f2c0007e10354c00364f50280030020998002a08657590000448018032d4c0036080406d000f88801c0802923000690800c08003fb0800653005bf9000c4c93e0000e03526c003403d46400180253bc003808014e301e67c8016094f500074075518003c0419f000de080156704126c80de080052f05f0f880d2341ccc03f408008bf003e7c8114759e64002c080228505ceac804004179c000e0478d0049c1da9780012080118d001fa48032080a0f300659080360804d9b003c2c801e0800fb50164d880103a82e8001e1075d40018080364f0011c4800e02b040003c987fe80034,
  0x2ee680012080044300391c80404899cc0032080074501fed0804c147a0800bc6f2900005401eef800127b0e6c005808121b7001b0c8084080184d00d944808a0f4d2803b008cd60700006880960800dfd0e1d04800a091638003c080de590051308024020e08000602fd0c003c0800a81998f9480d8080032b07209c802a08001a334d580803c08014bd001d5880420801afb00276c80483a3fa40002084dfc30000d080ac0803aa9000ee8801408001af01df3080c6137d5c0048080654b001a1480721906300010066cf001e648de24000e08004c100f358801e17080c0064080cce9001a34811c080110b001bc4822c635514019e7dbb1800de02f4cc018e0800655c460c0800608025f700b09c800408003b31726ec800e38acd00034080625f0089b880560804789023924802808000f1080010d02207500a40669c4001827bc2c0018080016708005e701765d0046,
  0x8006852d52308064080024b5638f8805a0801517029964804e0c9588000c0bc52000300800427d95600800205ea9c000c084d351000404803a1a22f001c40334a8048008005810193288072032f8400c00d2794010e080d6a50004d8806c08005170861d08004080079d006f78803c080041b02835080240804cfd002bf8806608082d50007448036084758700033080080800067061d8080c608011c30044d48112080065b002d90803608d1d1f00006c8078143ff4001a02ce400018080c8b7001070802e08001cd011b148026165478001c080006508003e5036c91005a080477103b4fc8014080045d0081c4805408079730020cc803a0c04c8003c0801d7100144080bc214aa80274055ce000ea04d49c005a263b9801a00800d3d0775b88414127970000a081e99b000f5480123a9b4800080801f970f1ad880040913e00042080065309ef4c80140800bcb001fb4801603b4480098,
  0x10111c036c3063640090080565d012ae4803a080040f0039a88030080009d01e5e8803e0801a1100760c803a236148000c0800a618710e0803202416c001c33f18c007a08006fd057170800404bfa800080802a89008968802408076850184d080d80800827011000809008049e70005e0801e08534430000ac806a04c230001e08001e704c794810e0878b870000488024080033d080044300f4b100f008004eb03def0800e08029a10058b4807e08009d900e03880c685ab5401306411cc01d6257aa0005208001910098f4805453ec2c01f4080263b0a816c812608007e1072e6080d80818659002590800a355374000c2000007bac2dc805008005935e29dc80121000011256b8080ba0801a2f08c7d48102256f78006c5489900076035e5c000c3d746c00300800a7f00f15c802a072588003c080094f87f00080180818325002790803c08005ab00a638805408009ad026df08038025ac000d8,
  0x272b0002e0818df7000e1c808403c3fc0030080319f00e964818c0408fc01b608000470e962881740800029080006136b701005a0811abf0009cc800e080d199000110807e08004fd00b07480120cec500012038054004608013070041a0806c08001fd02fb68808c08b4f0022609618c025a080041903a1b08004080a321001de88026081dc350000c4803c0bb0cc002805a69c0026476a58003c0212f0000a080013d1c389c804e0802345001b6081e20801e7101b8b481a22086380126080153d00162c8048039b1c0102d26948001402d530004850d64000240800949aef7b8803002f6a8002e5be48c0060ac59540026142f7000640800b990436c880240bfee0015c08001e701843881b808045a3012d888006080015b033ab480241ab52c001e4b375800100801021047fb8802c08023e3009190802e080e29d0014648078080004708253c8098,
  0x43f2802d40804289007860802408048e500256880180e89f8002a09669c0012080015d011cd080140800d1f127fd8801608000c52da38c801476545400303c9ab4003096c6ac00640800a3113770c804e02db10001808019b50220208024020f28005008006cd107be884aa0a11f4004244c420002878afb0000c0800107013c688062080562f002144800a080037115bd60800c043b48008a0800d0f006a14800e26b328039a080074f00a50c80ce080002b0800167d7255900b20800883028d64800c080413b0005648008081c9af0001e4808408001990eba14800a08000530619e0806c027468002c06d390001c08003b90267788002082308100032c80c40800167080031300c145000c03d89c0012051150002008007cfa2d55080d6080250701a5bc82723e9860008a61dca400282a6ec4000c0df3a4003e469f5800120a0a13d000014802202c7c00008,
  0x23cf4004808008cb2c9964809c080050b015a2c80141327fc00040481ec002c080bafd00b27c80220802a0101b63080920802c39099044802a6437c8003a080059300753c803c08033d30811ec800cd6b5dc003e0800ae500dfd8802e0800bdd14958c805409249c0066080003d0a7b68801a080992900067c80300bb6b1f000004800a1f3680002a0800e874e09e4806608002870feee0804207e63c003808016a901a9cc807e078730023e02210400c80800c950119bc80ee0f763803e0080015b0800463016ec902d408031f7000a20800c0800581021408800e081be4001208279d70006588006080271900287c804c08001af08004090129fd001208000f177ac00803c0800b6f0dd9588026049534002801ea8c000c0804337001d9480303be7dc000c03abfc0008438a3c000a080307902c4488008080051b00bbe8805e0ec1cc00260800c9d04c5e080a00800be100186082c00aade000cc,
  0x812dcf000e748034083326f0000fc8012035ca0001808003355b26f08026085605d00028c810208000593727608450080101f470300802e2a849c00263f486800700800167026c2880ae12dc7400123ef56800660818697001ddc801e0800f59064ef0801808010c9012cc0805c08004eb6a01a8800a08009f5071afc802a083a27f000060801e080041b012144801e0b1d98000c088b4e90000308036024564002a0819bb50004b0813e0bde4c00380801549002a7c806476407c009e1598e000a2080094d0c81448036080131900fdf08072282e8c00c608024050060408046080028747ecbc803006644400a26306f000c8080b46500b180801c16eaf807022a18840006080052f0068b8800c08278b90005a0801208178910002f4802c0800bcf02428c802e0f2ce80038081aef300012880300800137011228804e0800d4f632c0c805e0837de90000608018080032b02aab08014080004f02e9588022,
  0x8021a10d19c482900803d910003f4829e036f1802d20c0ae4005208000e908001e70105f1006214c3b40048b83a0c003a0800d0f00a1b8803e08002651cfdfc80460a10a0003cd8d668002402b4a0008453b308003c081eba70001e0803c9ec11800020800b1b0018bc801208001190b090080340801db3003e88809e080febd0002e48036bac6d0000658b40c002a4861d000a807544000120802c2f0105d4808808027ef01b534804e172350009808015c51a894082e008000490ab18080a203a38c04b6080102b0fd0b080d4080976f0003988052080fb9300014480084af984001c01a01c0048019f8c002006433c000c08019330e20b480042db124000e08005ad13879080240803c65000b38804603d86c00369344d00020422b9000540805d050053c8811401dc60010e1409cc012c0800251014dbc80120800e87557e88804e,
  0xa22240690273cc4000a7d7af800b6080219701a90c80960825f81000260800a080017b15a164803c6d841400080887a97000064803424e0f40024859584005a03b82000683b8cd0004812ec00001c0da29800424f3f740018061a7c0030080147104f1dc80aa080017b028be080221786d40042114e28002c40ec40013e9c7a440084080db310002a4871a080377f004e58804c28ee10001808025270a6bc080baa51b840006052140000e35a2e4002a08027c10ac5d0801c1c9038000c02418000140807c37000b18804008490ab0000a88072511fd400480801e1316a184805c01b164004e0e83f00076080bb6d00015c8068080fb7d000dc4801e45371800420ba064000a092e80000c08004098e6ea88008510e1800cc5e50400064450828000608161fb00023480cc,
  0x38d8c4002408003fb1b31d4801e08d8acf000018806608262c004a08008591110288100080380b02d5288030080614b00ed1880060800b5100410480720800c2f06c52880060490bc001208067c100112880061a291400484b0ec400501dee44001e080238f016fd080a802c3c0003408008a500f25880e41d7e1001260800a3106e9dc803208001190dd1e08016164f940056080010d01f38880cc0800871012050801c080074b16255880140de77000240844c4500026880b40800c61013ee08196a85394040e0879d1d0000a88122087caf300002c801c0809a61000f3c80080800f0d00398c806008003fb2b1b9480960802c9300e320804c039288004402e70000160805afd00047480324d585000a208027e3021b84804828ccfc001002baac006608af0b5000090807804b240000c0860b800860807d09000c4c802e0800595055bc0800e080022d890494804c08001b10ca4dc80b0,
  0x80a97f0025d8802808000ef233a78805c40aa800036c43b34000a08008db02f40080020831cc90001548018081fcd5000c34801e64cc3000f008003cb0d8f70802e32616c00964e17b800f8020e58024008008e908924882041afef002a002153000a20805f57000e448012080343701fda8804c0800713068f70800c64dc28000e0801e4d0009f4803c01db4c0022081a8000ba0807b370009848026083fc00010080092f0332a08048080560b0096f0802a03798c004239dab8001e0800115c84a8c803e238e80007c08034910141d8802401a7c0005a1f76c4000207bfb8004c120c90009c08006494191a880720e9514003e4264b8001c084de0008608144850002148066080197900170880f61b621402160817cf3000cb0801c080addb000f188048190b4802240496a0017a05099c01563cb480000a,
  0x86346700010c82a40e24640012452ee0002a0800a3d016ddc805408001c912ffcc800e0dbaa8002a080018d312eb4801c080015d0667a4804208207410002b8800e085019d0001fc804608001c100b01080a20800f0700f99c802c01d414009a0516c00174080065329d2b8806e090205f00001480120802ce1000598800a08355370004bc802c080021d0964648034080089b29730c80720803145003ba0802408a15f70000d8806c080004319a10082ae05a9d40010080312d002dfc802625a888002e080975100390c80b00806ebd000b9c80300844bdb000044803a08000b348ac38804408025cf035f60800a19c6ec0618086e12b00009c800c8cc3dc005c08035bf0005e4801c08265f900012c801401b184001e045d30001208015d7000e2c80240803f91008dac80280800c770018b480080aa05c00240b7ba4001008001bb404f64800e080035580ffe0800432761800a885f54800140806401002120800c,
  0x802f0900a7d08248080002f080009d11aa01015408002774d2758800608003f11109f480aa692af800aebc773400060804ccd000d70806c0801df90011d880820815eb7002304803209edf5d00001080dc08001df080021d023ce9000c08092bf008e80805c043b6800a0080393d01d9b8803e4898fc00367ef760002e083019100027c80c80201dc005e1d9538003e08033a100e11480400815f91000a44809201a608009005dbc8008a0800a1330358c84480542ac00060800abd02a8e880ba032f64007221a710001208023c5026ea48132081c4800b40bb14000020800049336b0c8054985984001e7500b800545b02b0003608673d30000948006111bc8005e080038b00f3e480120889c8002c080044371fa8080360801837000b3c802a080084108624081020203d402860805e2d010710820608091bb00057480fc07a12c00420f55780028390be80086,
  0x3165c004408014591b8794800a080008b2f5878803c080015d6d68c08068080032b27d51080ae081325b003cbc843c0828de100060c805632e7b00024080f2bd0036e8804608b4f4000608021fb02355080360822a870001448026b004f8008a0800b3fb6766480228e3200001e14307c00140801d9f001954801c2bd0ac00240804b6d02ebfc8074080510700a19c801c080a0b70028a4802449b21c000e081da17000248802a0807b350069ac80a007881c00c604048802cc0802f05020de08028268e300240317af0026c4fe3e800b801f788000e554d040012457ce8001e11cd4400040801dd7005a0c8024080b72900765c805a31c9c8001e5d3cfc004409377fb000034800c0800035080032b0b8bdd005a2d5348005808058bd000b58802c0800e570492d0801e08007bb228104808272dc5000143d8b38000a080eacb0042fc8066080074f003768836c,
  0x289ac02b20d49780052080089f2e647c802021cde40052080091da378b080422d61bc000c01dba4005a114a20004808053f50009f080141d5168022c0801433066990800c08033a3017a788026082577100008c800408055ed000edc802608000bf0d8008804c08019b117fc40800e08011c50013ac812a08002659e6790822a08dbadf000074802808082070032f480aa09a1080036072d7c00040807d77000c848024081f7b70000fc807e08000292d012080123739740008d15e34003008a27b7000034807c0830e4100018c80240472a402760f13e00270080050900fa8080bc0800ac1001978805a0807e9d0098bc803c080179f00097480302da364000608000c106ac3080ea0807beb0006748042080002f08000b32729d9024c087e05300008080580801d7b00555080840801d1b013fc8806c0800d2d4d5ad0800c0800eef062b988012080d96f0003fc80680c411400120800a9f04b94080760800035d2bb4480c0,
  0x80105103075c813e080cd81002d0080269cce9c011e0800805186018859619043c01a808053810013448002080a4c5004f88800a0800529004524800208003a1006a60803005398000220920ac0024080103d00387c804a0838c7700062080425e7c840018080020b89011480221f79b8000c39f990009e0802a6b0105148028081485d000414801a251f5000ea080a7c9004d0c800a079848003c0c9030003208001510345ec8064080059909998480c80f1e4400702e7dcc003e082c5130000b880ee4e4a1c02060801669003650808205846400e008087b300a454840e2758d000f41a5f38003206143c001c0a4334006c7fbe94002a08011a71ce2a08050026000002a4f98940088080022301584c804a0813c7b00293880041776000020767140008e0803a5b0007d480120e718000023494cc004c0816d350006248104,
  0x1dc1c0002571e8000365f6e1c00b80804d050247748018080041902cdb4801a0800cb50013c0803c2e2ad8001e080676f00101c804001c164001e0920100128080008908002810cba81000a08004270421a4802a742db800260803b23002c2c801804a3cc0028080018500bc04801a042fe8002a0800251010cfc80a2080392f000680802408d848009608007610082548022080010124fd68819a4f727c01b6080b141000b68823a0800a211b29fc8424082d8b7000294802a06e838003c08001150172e0800c08008cb098088805408071f501c1a0802408008710160c8807208029a700303c804a03212000100800059080008b73ce010060080503500d440801a0806ca9015be4800c0503bc001e080135d001f88801c01e780002c0826533000128801808018c70081b8800a0804223033c2480061316e80074681230008208003470044348026106ea00016080245f0694ec801808004a30035c480e4,
  0x8005cb022644806005d0240038080642101adec804e096680006a0809d610009848026080526d017260803a08000b508000f105a655006e08459b900037080ca0805d19012ef48096390c9000080800259012ac080be08005090be9ec801895d984000808020690282c482f40801ee308190481b0a180c402a008005c917f4ac80ac029844007807f2b4004a0826dd700026080102601000042074bbc007a0801e07019cb880b40800191034a6080f606076c00100c8394000608000650800209029569000cdcc1d000a20550d40006080c59f0001e08032595fc4000a160f08000c08093f7001f50800808008210e1a00805a080326b01322c80280800af10795548054065afc001e8c080800440801ac900251080129adc9c00706b34b4001208027770019c880c076abc8001e50bdac011608008ad00578081ce0805c2f000754821a081937b0004b0825801c200013e,
  0x80003d08eca4801808003730800593006cb5006608001331591e0800868cbf000220595bc0024080006508005d505088d0236080064703bba8824402de70003808000a702f9e0801c080499701bf48802009222cd000028801c7c4fd0000e080d655002a5c802a0800dcd0e12008072469c1c007008002a100d1c480081112cc00060802089006e60802808018a7025e30810e0805585000aec836e080492b0029a8801c0800257018ba0800802a3b000040800f4f002fe880380fe728000608367e70003c4805e07a97000ba084574900015c8012063648005a0d602c0042080010f2a4f8080900728a00098258710004c08009558729b880449eb730000c96c508004805e198004c01f35001f40d7e1800de080077301f1bc807875cca4001e080043f00f500806402ec98002c0806d5d00346080d0a29e400146641d8c009a135a8002960327ac0004,
  0x80019138ca90801a020cfc0022080011b3e3568804407481000de0805a2f02073480100764340072034110003208817010000d48030080042d014884803408006a30ad1b48150085df490000fc821638de88003201ebfc00245babb400109f219c00420e9b380050032488000c081827b002050801c082c5fd00007880e40830be9000150807a0800f470034e48460080219700279c804e0c966000480800d1f056e50807805e560002c8cb508001808001f301379880248f9770006a08438f10004ec8014ab3e5c002a01a6c000060803e77052f6480041ebeec0096080108500d6808020041540007e15aa2c03220816c63000300801a7d919400640800727005ff4805408000df02ab1c8032023ff8001e6966dc00240800cf11cd08c804201dcf000820871b3900009c8078205fec004e0800e1d001aa080240802923000d68807e,
  0x31104005a08012730017b8803c0cc0300132080fd0d000a8c817c08317fb00008c80c005fecc01ce08009490088e8840202b4e40082080038f04a790809628d1240014080063d006eb48018087f56d00002c800a25930800300884e80006cb5b3c005a08052ff000948803c66cc60001a0807603000b24805408035a10029d4806408000f11288d4802a080bafd000258806615159c0002080011b080015d1b9da9028695de0400960801b4709eca0802608094e7004564804c9906cc004408002090118348076080001f08003df18a30900260800af301ef7480221d35980032084586f000074831c3b8e24003e08006f714b5e080700800d551dab40803c024e58002a8a8e5c004a0f4a200160053520018008013670132608056035f5c000c0800419003cd4800a2dc2b8001408000f1080010d01436100660829acd0001b480240801093068bdc840008002ab1798d480380800c0b02191c8016,
  0x8000470d565c817a080026b0da420821a081a4b30000b481c418cc1401ea08000b5080011902b29100241a707800560886e870000ac804008006650025148002080a11b0004d880122b2cc400be08000f1019cc8800e0804e8b007fdc8010081f5e900018c80605c4b4c00ce08001cf0800397011da1000a4a4e1c001208279f1000d68802c35afd000240d1228001608001e708007bb00c9cd005013b49c0046080010704eb1080960bee24000eafaeb8001c02f5b0005cb4990800100800d0135bd58804e32e224001e08000179dc800800208002bd04b0648048080015d080018510cdbd02a00812407000be480042a4fd402580824acf0001448032080a759001690816c215058027e0ff58c001608030d104b390804408000ad020ff880280801349001158801208001a508002ab0175bd001a080069d007ba080240800fb30011a880160fbdb400500cff74001e08e59d5000010806402c6b800566eb30c0010,
  0x2e25c00a0080c3d1002ae481a6080166f00161882100c0ff801bc0802a8900911082384e3a200062080343703163c80220248e80018069678001e0a6f9a100000c805a391a58000208055510007e480520800955029f10807408000a704730880a6080017500fe3480aa033d48000a080dbcb0022d4802c026594006a08008bd00283880e60e1d9c01da0800eb11fc4c88306080d15d000a9c801c080010d080019118f2f50014048ecc003c08000c70d7a14803a080134f009390800c0802a5f08dc48802a08007b5001f8c80da06bad0002208004cf00426c802ca7e90c01da0850e9f00008080c40c6c18002c08008517480a0801608002ef1c72a48102024990004803e820003c08004070147d88038020468001c0222c0000c0ac4b80032050924001c70b0cc01560800e7105dde0806e080045d08006a1003a85000405583c000e08a0c15000020801808000ad29ae3081ce,
  0x8011a50075dc838e080080f7775d08008080049d00a78080120800be900219480900831cb10000a480160801835000ab080540802419035c8880240800f530b87a0806c0807beb00820881c472dfc0001c08002410fe868804203513c001808009a3213c24803808069f70156f4806029f4a400ba08006410edc1080360801c1300d1bc805a8baad0004c025d28000808937670000b8802803e5980140459f88000408002650b2350804808003b9006c0080900801ad50058e08146042d9401a808123dd00035481a4080772d00126c810808020ff0016d480de12e730000e02ec3c000c0800d790369d480580807e05000504800257546800840800b9915340080340801d87000c4881be029e64000c08002810856cc800a1507500008080017fc191208082374484005408001d30329dc802c3979cc006046ab6c000608006ad0205d0802a0844d470002ec80520800b51002d48802c08052190165408066,
  0xef84002e00801e2f0b430080125dfc6c00500c2b3bf000004805a080743f009c98808214fde4000801ce1c03ac08065a500bd2481400be12c000a080a8d70007f8806cc75ed0000608000c50dca7c80140801f9900245c801c08001bb02f5ec80241869540098149894006c1634b4002e7948f8000e113cfc002204b918003c02f04000e603f80c00060817eaf0001d8800a0803e2305b7c4800e4f3268033608001fd37791483fa080116901ad7880500cfde80100082f04b0003788014080187100d5508004080891b00f4f88032087ff75000094805adad5b00058075e4000a20801bd1003774800c067d6400245dab9c0044398914002411655400040328a4006008000b30283748054025824006808000e501a2b4800c080023901013c8046147228008c08209290008b082080800b290066c08182082a1450002bc8048,
  0x3595b4017a080094d002878824c08000e308002bd014201002e08008ad05d9848006d6b9d80018781bd80024028320000c02af480048080006b05d798806008021e9097068803c080467f000b40805c68a4180048080943f000b48807c081771100090080180800dc90060f0802061e050006c266e280066099004009a6ed0a8005003714800b408042890032b081ae08042b5000984811aac5c6000a817a7b000de08002390104dc802a08020270024c0801e081dd3d00057c80b01aed1400424761a0001c0803029032c88802a080009d08000c7023ea5004a04a78003ca0802eb108ac6c801a0bc5a8001208011f5005554807808002f50062bc8066052d6800100cece8007808000fb153948809e0801a3f00ca3c80043ebb0c006c080a20700954c801406638c00785dc1cc003002c01400281ad0cc003811414c0060081782500080c817a,
  0x80076d1153d4815c03c654000203f1400034080f6ad001818801411fc90001808357cb000380800a0802d710a4cc480c8173e5401560e1eb001f60771fc0114987d5c000608002e354c510803008a450000208011d7002204804c0802b13011364800c091a0a7000024803e12aa8000826e9a3c003c08000e30917348036080163d001e18807a0909999000014807808043cf02f92c807008005db00db6c802408247a900039c80065cd48000381e8a7002340675580064080011b01e2a0800608013933659348026492308001805097800344e8d90004e08d714009209427b7000010800a08000b51ad4ec803c0800d8b00219c80e63ed8a800405a9fa8062c153a0000161406dc000e01dea80028080197914f358802008ecd800282d4998000c1824c00026088e7390000dc800a0385e0004a49897c0120,
  0x8008a52439248014080e2c100504480060800d8d0025c080580803079032070802a0208a4007808007c9005874808663ab40000a080c45700732c8050080d5970001fc807202cc0800100800527006318802c08015c500a2708058080042d2d4380803202b3cc003a0804109006348807a08047bf01d02480640802ae3001be48044080243d01c5f480485739740102081943b0001d082b804e9e0021c027778001c080011b08003ad01d311009c0802cb70053288006386244001808000d304203c807e087d8000bc091838028c08001150124b080120a36abf00000c802418b39400c208016bd018a008006069a040028080016709435c800e104df8000c0918e2f0000108046b30fdc00569d36b80034080230900987080200804b65000310801e09d4bc0036877ef8002802eed8008c058b8000a0081e2050000c080fe10b50c003408036d10014c4811c1f280c02d4,
  0x820e1b000140800c09240800a2040594003002bedc006a080013304701080380833bdd00044080a80b1790008a080253100a604801c01bcfc002003028c000a080157d001590801408ddc4100002880727e90ac006008002a1014c6c80900af034000a05abd0003c620808023a0800e173e571c85f005dde40030b2d7ec002807fd34005a0c3060003008000c1080010d0d23c100080800955011890807c0309780038027dd8005408016f70014e0806415cd08003e083463d000044801023f8d4007a838ce8000608001670ab85c80240800b2907d0ec800a07aca00008a76d70001053f49000fc0563880050028528000408014d500f1b0804edd7d44006208d03d9000050864c08055fd006738828a0805da30155b48010080564b00bae4802032ad0c00160801a6b1f22e880260801565048d64800408064f90059348018,
  0x2a618024e080346d008914804808000e502948c807808229a30003d480760273c001a0043e80006a080003508001070ae81d000e72fa7000940800503018a98804208041e700e6ac800e0800ad90075e8802a0800161923be480122d3170001c0802f6f050e3881bc08000e37d6a60806e080da3f007114829208001c106b46080080800449003c50804e0810f0300013480484b8a34011a08021f500097080d80806e15000680805e829284003c0a7f64900000c807458774c024a0800f310065708024080004f080005327a6c9001208000d30800161058b3d00c85d5bdc00de08000d302f4b8800c08000b50667008046069dbc00020809f4300061080d0080022d00c2708006080127d00438c803c08008dd0bfd6c803213bf880054045040003a0464c4022e080019910d25082ca03f1a4002a08002a12acd68800e86097400064efce000220800cf104e30c803689a87000081299e000308e45c000c0,
  0x80092b152a30807201ed8c00ec08012cd024ac48190096211f000024809cd0fe6c0134082c2df00016c800a081a50f0001808024189fd800182b6458002c1b5dd0001001af70001e40146c0020082de530002e4801208004cf054d90803408026ef01a388803c080af33000690801262916c003e06b5d000a808045bb002660812c01adc8006602b3f400fc080d5f5007c6480ee08000610a0668818824158801b60ff85c037c0801181000f84803ebe3918001c0800035080003d07fe01001a082913d000d4c806a0801f7b002838802608ae5a700001c80101000095b5ae2c800e8f99f0001008002ab18edf0800608029e300366c8006085d8a70000788012081c97500042c80960800119080017f08cb390002080254f02015c804008033c102ea1c809270274002200808af500030081e6b76984004808070cf000594805006a1fc004e0867c43000028802808002951731a88026a177240082,
  0x914a7500001480a21322e0000a4b56dc006e0bf2f0003a080789500434480186d7e2c00080800b23001ce4801c158de4021ead6f0800dc080177b0038d080f6080074f1d1594811080933c003408246bf00008480600804f91026e8c8006080028701dbb0800808266f90002c08048041cf0004c122a7800620b08cc025c08009ad00342c8222022008001e12072c002c1e3184002a08008e901c7b080720800125082784800402019c0080080ae6100088480a007b0fc003e080023b05b3e8801e085c743000044803a01d5380084080010d282570802a030c8400420414d8004408013872a17308142024324020c086126100013c804608019a901ad4880380905d8000a1c2b7c008a0802b97017df0800c08015c503e5f8800e1916140006080008b0dcc3080341ee3280030080028d19bb5881d6425dc4000a080028104a9e880cc,
  0x341ca00008080064d00b390800c0310880004040950000e080046300bcbc814e0806c9100eb3884d60514b40040080047f0424a48006d1c04000080f0710000c080044f00dd1880280800a67d509a8801e0365c4008c12d23400fa516a80004a3c60ac00be80c130001e20e74c024008000a709b6f48032080107b4cc7f080545148680030042b7800120292840004080064d0051848014080bd1d004294800402daa400508d6d24002408004cd0032bc80f60bb508001c03ca2000a2027bdc01160805a17002db081c808006d90059e082f20800d69025e3c8048af9fec001408005ad2eb4f480340800883004af4803c0813c5d000bdc800806a8c400482f32dc00160f47e80074080d259000550804e08009230cf2a48054a907d400a66500a002f00800c9508534080d008002332ac360800610aba40038,
  0x1d2ff4014208000a77470d880501d2238003a08003fd08008ad004075000206ba700070081723d0003f080ae080094d010e54808634e938005a8030b4005808076b7000384802a045750005c0803841001af8803a080052f11391c804208006a10d3aa080240802ba90311b881b208027af005bdc8304052b0c004e084a58b00021080420800443a6d19c805608026690051e0801604cd64005c030bb4007608005819ccc90801e08023b1002afc800226ed3000041fa718002408001612e638080a8080095f0fc15080aa0800065024934824c0917325000014801c08002a500776482d208008e100f2a8803c038770008e0802fa5009474801a08001fd6750a08004727c3800305cb188004e080008b08001250622a5005a0a16280002c78ecc0022081947d00012080080800c07007db0800c0800397005d8880640809af3006e1080600805d3d0002d0813e09e233300000c810408025ab0bbc3480d81a0744002e,
  0x809aeb0020448004081e0cb00032480260800dd3003ec8809608009f7001cdc825e0808fe100038080700800925bcd36080b608c70d500001c8006a77418005e1ce80401f43181b4023804d27401402e1fe400701198bc002a01e4e0008c029528004008000f10cdcc880601623480038080092f002ff8801808001013320f880462eddb4003608008e146abb08024da323802760969d27000024800808153af00073c800a080991f001c68809ed35d9c0012182cd8001e09cc64000408002a10086648044080064d002b348054057e3c0006080098f3d353882e6049b0c01dc02fdc40036a8d348010c07f170004e080013d015e1c801a038da00004080b14d0042a8818206fe8400100d2c6c000e080582b002618805a24ace4001c6eb1640030100002b3cff3c80e42e4ae4015e162f680066116e940168,
  0x806727003a1483620800ae7a7a2a88010080016f03e628801a08004a900d64c80540801c2b045634804e0308000042367e44001006461400361d9df0007801aa0000ba0ea774010a080083f02ed38812416da9002780800fb50016c0800635a82c00160b80980020080074f202208802825aa78000808005ab00f9b88034080142f11a600801801b690004208f1609000024801a19d228002ad7aa94004801b074002208079cf019e30802a080135d00146480300d070400381529cc01265a868002ca0826dbf00092c8094051f540062754d0000a0080357b0087c0812c0800e2f039a3880480801d53000f7880da081d5670002a480a202c1a0014e0810f6900087c800e0276580186144bd4001608002bd4ad03080180800ef942ccc0804408007cd003a188070098ba2b00001880300800ec31ed698803001ed98004e08002810800397007f5d0020,
  0x801f38001603432c009c080125f00c21c807e101b08003c05c010007e36207c00c80800edb0088f48030087095700011c80b80804c8d0008dc8588019e3c012e701408004e0361ac000c211fc400181d2a14003a08013eb000bd0803008027af005af080300800419003bd0801a07292c001cc8688c003203c740000c563d2800827ec03c010e08027730527e8808c08050fb01d450805808000711ec84080bc2d7508000a08001d3080026b00d8cd00b4666e1c013a08070ed00053881e6033acc01a208003050262f8807a08129d3000154807004e894023678bdf800600800c2f582d78800608003ad006464800c08072fd00880c8016276c48004e0800b3f02cf6480503f2fe4001008020890011dc800e0801c45003d00803a08026c901b4a4809608030010808e080980801a7d001d50804817e960001c0d0158008a0800527048e7c80fc,
  0x42711800300800959006928800a0818af90006548068080831b013da48012080e6ad005fb0802e01f974007eb774280060d2e9e8004e082a2270002ac803c0830c3b00087c816a0800fa7018bf08048080170900a8a08052080c1330006e480420800cbb0aec18801408003714cf450800a080830b00236480ae0803707000ea080240800dd5099b88800e0bb7767000004800408046a9000da4803608002d7030d98801408064150012e0800a0800e35017604807e19bcf003360806f7d001284838c080060700b7648072051598002e0801327005b1480420d4298000e9807a40022080d6030004c88014080006b9fe90080480800259010f708004057ca8000c08002e30089d080ae7fab2c00bc0aa2dc00ba349da80010038e980014088b75f000040808806f9f0000e049f64004e362e48004608016f71f323c807e082ad0000215061c001e08014b7000eb080640800bf500ee988050,
  0x80fb2d00015080b60827d7f00008c800c0803e1d001064801c080949f000384803c65dc54000e01fc000114038e28001e08003590800989004e35000a0802861000d98803e0801d3500239c80420800abd0035088064080040f13b540802a0802f05006dec80ae1c79d00018080b0e1000f60805c0800d8702f378842408042dd02efe082ac11335801da0801655000f9c8002b51ad0001808020c51404e0801008109d5000780801e36980400da266c30003c0805c2f02c408801e68983c00340800fd10cfa44801e274cc800ea234b340062a6c120000609854c000651e5180058080c81d0004988006080625302502c800c850854002c9d4dbc0078199384002e0800dab06fbd08008315d00000618a78c001c601a4c00c667a070004408052eb00bd288042080228704e43c807e0866faf000118802a08001a323f90c818c2c078c026473553c03ae,
  0x10ad1c0048080b573001cfc801c0800a570271bc806008051f7017e14802c08030a3003af480107e513c002c0240ac004c080766f002154805408011ef003e6481a4049fa401d00831cc10000d482d6063d900118ae0120003208003c70800623004fdd001624da100078083ea1d0001e0808c080025f9b37c8800a229f5c0078083bbd300003c805410707c0086080009d036e5080540534980064080010701fce08096081c9010011048026088841d0000c8804608000bf08006df029b4500ae141b40000808004272384b0800c1256a8005a07c03c006004381400d2080b5af007a80803c08000b308000b50ba7e900d29710bc00360803871004ec8802808002e75b56d8803c0802581001ad08026080351d0821148552074bc0001c029e6800d808029e901da4880420283bc000608007553070c880b419a820006c4601e800d80c7d2800da080018508003f101a9e500580804f250012848012,
  0x4a2a3400d413fa6c002808001f723c9dc80422cf6a0000c01eee8008a0327e4010e08000437fb31880200835a1f000088805a04498c009c082f5d3000184804808007e107d564807c041b14015e080d4890001a880ba0800841005bcc80dc08000b532efec826004fda400ea08015b50642c880c0273518000415df2000f01239c000540800025080013927439900120800047041b2c8032081aec1000af080300808c0b0006d0800a02963400c808b5ac000a08025cf01b2b8801e0507cc0060080013d11ab948012387e880008040538006c261a9000040839e800267ec494040e0cac000090087405d000020802e09db46300000c800608034d3029538827e92f5c4008208075a10017b8803c08001b102f400802a80fa3c0006099de000780802d890020d080201493b000dc080065b43f488816a21a474003001b2b40024,
  0x81245b003fcc8068080a42300817c800a08001510800409021979009c031aa000381b9050001008004bd007710800808001334d9740802a2a3244005808005ad00291c803c08225b90001bc800c01e99c002a081309900097880060800265009fe4803c08001b709d074802a080000b08001fd16f801401e08003a90d0d7c8080db055400480f5dd4030055d8b4003408000711c3e3c800201fbc8000a0803d4300086480e408004ff0056048078080065b02b1c4806608000e90ada9081381e2c40001808021e9000e70811c0800e6b05d268831608003fb291c84807a9c89c800220800cb513f32c8048080035f072f24800c09344a100000c802a69c2580008084d7530000588012022eac007608994cf00001880024a16f4000c08108230004dc805807ca4c01100813ed30015dc82a6080031d04006080520800be102e6d480625b3df8001c08009ef18b400800c080043f1036c88026612f640004058d1c003c,
  0x807d750003f0806008025270256508068080024100e440819208019b501f6248004081a771000e04802408002e703558c80060803701000b40802a0806bbf003bac805a529368000803f598001c417e1000180b76c000440800301ba25e8820abbb88c0196080d957001fc8833e080c9d90005a4802e07c9e0003c08175e5000dc880f805b318000a080006b03c1d4804e080026535833880120823df5000ffc80603dc95c004e08051d300046880120800665051b94802c0800683549d0c803a0280f80032080b26d0010c481c2268af000460805f7b00680480120807f39002580801408511a90001b8801608004c102fa9c800808ad8ff0000648036a6445000d80803517001400804e080b6a50002fc801802b84c00300808e5100079480400955440042065130005037af50007c0807a9f000d0881fa080de4100049c82e803ac4c002208001c90391b08018080010f034e00803c2040780006,
  0x8003f12facfc801a14c1700076217554010a0920500060084229b000050801608035d500150c80240800b93b7dbb4804a02e0e80088089d5a700004881be2f99ec0072a602c8002a08016e50176ec808a08005d500877080340800e5d0f304882beb4c7d4014c16cb4c00e408022a3001024808208007614798f880626a859c00160802f4100391880125acc9c0014083b8c70000648046163c8000120929c4000c080041911d4748020822d5400a807d384000408007e100cb7c8030221c340014ba53bc00fa080357d0165f0809e080341900085c8084080103d0022b4807608016cf0a9b0080543d5b8801d638702c01d403ec8c0312037760003408008ef025698805406df50001a17983c00d6080ab4d000b70807808005bf04b900800803a270001c080010701f42880c208000bf080017f325d6d006c08013ff00bd1c801c08003d1d32264802a,
  0x8018c7001e74802a08fc7c7000028809a06ad1c012604f428013a181c540124953a2400560800b99001ae08064080079f0028c880780800199013e4881ec020cd001f20819db900099c80080802b3100d27c80100803eff00c4748032080aa83002f7880460858f7b000054801a0e3788001e08000a301db3c803408011690b70b48020080067f0700c4808a158320004808321a7000070801008002519c5e508080080cdfd006070804808005179736a0800a080044f005154808a08004c70133c880e60802fdb000bbc841e1272f00014080401b0298b8801208000e900fd84800a080352d000c30802c2daf48001e0378f4002e191d6000080800b9b39f8908036097f34001008012970084cc803e080220300cd288018b1c688006a03bfc40050080050300616c8004081009700039c82220630d800140800059080022d307af1004e080032b00a93481f0080610f00126c810a026f2000400801ee302c760801e,
  0x80005308002f902eab9021e2aea3400603e6c0c001055efe400860801979066e50804208001af00ed2c8004b0ef5c001a089950001008031670013b080181425c0002c080b91b00182880fa4c8f8401dc0bb798b00000480f60832e91000050829e08002b30100a48044b7508c00184b0e2c0010080001f080008913dfad003c0c76d4004208023351233c080060806415000294806e080157d005e888048201518003a14bf2c00360772f800440801d5d00ce608012080083f86ade481e00800191082eec812a080016f052f9880c008020ed148ae880140800239080034702468100527f9c74003004dae400445bab54019e044d980174094cd000e4a6b538001c08000df01fef0800e0800bcb30646480ba08006d900dac080700ad6a0003008002a500a500805a0800c3100d8cc8068ddb34c00300858e6100002c81180800f1700885c80661e6c60003c7cb6d80086,
  0x80c69700056881ea75bf940042082068f00036080260824481000994800c0ba94c0004080033701f8fc803608003f10212b8800c08000bf0140d08038080024b01144080400800f470036c0801e08084250004a4802408004cd453bac8036082689100009080300802f75002af0814c0805aa10008f88448080006b0d19e881e8021ed80016187464006c0968f4002008006ad00251c8004080013d080026500b76d001404bb14000646223800160fd77c00267a9e0000580803bd10093f08032341b7c000408809090000248038080fc59000634800c08003b900c47c80580803a15001efc821e08001756c1b5080160802c230275948048083d5d300006c805a0800097020a00802c0820555000088802a023dd4000415b9dc00426ac9f800680322880024345c10008401deb8001e03331c002a1d2da800f40805fa1000450800e08013ed02c8ac808202f790001e080150b028554822e,
  0x80006526efc8800e08012fd31d1748042c1c328002e08012b50580a4809c045c5400ea0801e6d00c510815c0800c5f003e2880c002b7b8000e080034708004cf00764d004c088049100011480360903081000018800e3269540048081a9950000948006a34bc00018297d3000360800eef00154c83120800bfb5c810080d608072b3006114807e080032908004d5008dd90024080243d0e907080140c2858000a080055701f4648062080028d00c1d080c008001f32fb1b080b201a55c0032080091d0a3f78801008037a301618880440e3fe0006c08e1daf0000288034080051513926080e4080033500511880e6021a84004e0833715000170819e0d8b9c021a024540003c080050b1164a8800c02d210002a0812e0500036c8060030bc4000e492980004e08045bb01073c807008192130002c48050c2fc3c004c08079a300378c80d2072d08008608003a181434c8132959c78008a08011470288148096,
  0xd8f964040e08036cd00446080c40803dab00ca6880360802bf908a36c801a08016af009e0880125b73e40028081aa8f00018c80440a0c6c000c48eaec002808123e9000954801e27061800200801e0b004dc8805a080065b00845c809408016070031bc802a080296f013458808a08004d50c1524801a061d6000100800f1703420080180d6b30005a40d4b4003208148310000e8811e5dad1c01c808002570800713007c7501e00d659c024e5388b000283e97c0004a4bf454000a056ef800320d372c00300808eaf0060d4802e08005fb007f9882a0aa8818000e080dff10001648022263a48002c0801ca315ea80803c0802acd014e18801c040bf0000c0815119000858801a48a214000608019930094a8800419a6d0012208001b10127f4806008ac27100004c8036066e000024080474d003928801e08096fb0003bc809abf51b8040a15d01c002e,
  0xbe499800781800007c7deb88058024af8000e278b1c00100802501017844800c080002f08000e33945cd00020800dfd02d4c080a208001cf158944800acbc56800260807f3d0003bc803408019ed00239480800800c4104b7fc801c0c678c01b00803dcf0025ec80740800dd50aafbc820227927000aa0818da50003ec836601ad70000608003f5003de48048080463300f0148046080098f2fb188801470e0400016080098913157480308f352c004e08002950248b880020800cb500ae4c8012080049304d450820e080037701bf3c8116036e08006a251db4000c08003a100b5a480080e47e40016080006104bf00805a0e0f4c000e3abdf0004c0225d8002c0e564000180802113000dd0800a03c2f40020184b74001266b5580066080052f006a0480ac0800dff1cf7f483aa02a620004608001392aba0c807a0800bb7144ee080165a2d0c0006080958f0045d881d6,
  0x80065b04f4dc803608000c10ee60880120e78c4002a0882577000030801e4f8234000c0243fc000808001f300dec4803a083b5d9000078800c48f9c000240800305070ba8801808a63990000a8807e2017ec002c3825ec000a080074f002160808c26dea8006aa8cc84002402967c005628000028aca00c004080810d008478801406b93000100800089080023318fe710030080193119ce30803c0801af300e0288042b4c6540006080002b08000ad0c820900080831657000098806a0806f2f0029ac801218b7c000c008008bf54b7c0805008008cb00fee0805a08005953d346c80d0d79cdc00aa080060d37f478801606d74c0012105cd8007408ab95900004080a0080002f23f700805a05ad14002c2b7dc4017208014b706a7d083bc080187d002b88826862161800380801f7b0088b88064080066501b3f081c40800ab571f038802e0aad6c00020800eb1015a188036d1c3540042,
  0x3919ac00a20f22600082307b54006c09e845500000c80249e32ec00a802874c00320552c80078032e78003c01bca002dc0802a1d01e80883e4513560003622ac8c00ae52ce58000a080076d01152c800c08041b7047e14802c080eab90001fc8040080018d0800407009f3d0018081b6d1000264800c5aff240024080010f026bec80300800419018a44801e023628003c389e50008c083d19b00009880340bf1300084111a08000c0800fbb035c108024037a2800184e3588005a080541900789c805002bdec01860801a510030c88036475b5c003ca5efa4025e08072d9000f58800a0e5d34003c06030c003c08005156bed7c803808001d30800649007a4500162c78b8001e0800d3f002334804e1800007ce2020806c08000fb080023b0294a9030208012b50ec65c8276059d98002e08014a100c48c801e10e90000180813d1d000b70801e,
  0x800ed50014ec804008000ef02eb248048081e83f0000b4800c08012b30bba04808c080039700bb24802806ca2c001208045bb0087f081520c33cdb00000481e40800445a5d77c818e0804dc9000758801608068ff004b0c804e0800a810016808018082a13f000270809c080006508001990bc869002c39eec0004081c0c00020080b7cb000a0080180800185019130801c080040f2210e8800208067270003148028142524003004af3400421571a00074cda458004008006a30136688050cc22d80280080021d012d08809801ae78000c080b501005b10801001c41000b402e5d8001808e90800020fae2c004c01cb24010e07026001b6119cc401b872bc7400cc08000f10236e48010080071f004674802c0807a9f000eb4806c6c488c00a8080092b02ffec80480924a0f000014801625d5b0001ed82bd400120800e1701d79080900fd7d000604977300116,
  0xc7fea800120803ae500099c80840820ec003c1ca49c007a082142d000080801208015c500262c801c2a858c003c08093c7000744802a03d1e8002a0815dbd0006b480060803c97022218801e085730b00003c8032d3ad88001c2c3160000c02839800a40800a39096d4080220800265027da480c802dc4c001e176f90016008000d313191080020800071021efc800a080063d0059588002026d94007608065ff00b8c880060801a210011f480060801b7f0aa1308026080048117642c800c0804603000f4c801c0e3664018c0821f3b000144816e08019b50224408006100001d0c3a8c803c08000290a17fc800c0604ec00aa08b2181000070810208004fd5e7194819e0391f00102080646700725c809604a02000460800373ca6cbc80a208015830285308006080018d027eac80020800b8d06f500801601dea4000e05823801248b06500014060248014e08085eb003f548014,
  0x8002dd52bd60800a08001eb01209c800c0803b53016ddc802a0801ff3011e2080500800fef0f30408058080011b139c5080804e04f00070080201d000c30803626da740044274bf4004608001a300a71080d803d98000a40806f4d0085a882b80807ebb00171880f6030e9c03dc0800ce50304ec8002082f2730000e08046091d4c0050895f7c000408001751e753c801408039cd001d0c80240bd16c003a212da80038cc7bb80016023c1c00865fe9a0002870cb90007205259c003e08d62110000508046036f9c0020080d93300016c80ac0800a8b7b47f4800e08114a70001308006080681701894c80723951800016080246b01485c800c0d4de4004e08012c11cb7e0806e0803f650162c4804001ba1400d2ab3d200042d3a8ec0014381cec00cc080004708002b328c04d01e688d83003ae080eabb0018d4817a083cc0021002c2600004,
  0x2c784003c89ee24003c63e484001a08012b5001f0081143feff8001804a738000608003130c7dbc80280b949c00125297280054080060d032b8080a847c430018e025eac020a080075708008f900230100040990d803da3e9644009a32ecb0003c083a3190000a880600dd658000e0805a95012a9c80128e6538002a0f0944002e08000c704c248800c927a5000025569ac004604b9c0006e080895700040480220fa920007808217c1000090800c4f3b48000c08004cd514b0080024f51ac00460802ff90073b0804e08002dd032934802a08003d103fd80801e046a4c00060809d6100acf8800e081429f0024c48010384564000e0800aed00af6080421bf65c003608004a93efdd08042019fdc0142080085108a85881ec080341b009e1080e609f7fc0010bd009c004a0800f59005db0800408002f912ae188014,
  0x80032b2b1100803008002090452a0800c0804a7d00d638804808009c7005c28804e080263f00b964809e080016700d3608042080154900541c808208014cb00a42880ea08043a9018a1481f40330ac00160800595004a10814a08007cf2eb95480120825a800d2211d6400183b9eec00c60803c29017958810e080221b0189fc83a2080f961000bb88020080042d0385e8803c0800a97005a808028159090000c14cec80014d37b70008236e664009e0802fdb0012d0800a65e464003808039950211f480240534c4001808050fb000f34814408009d9012a4c803c0803ec3000b24801608000650800191127ae900360800fa10eee9c801a08001cd0d6388802412cfa0010206ccc40010083f9230001bc80060800af100ab90801e083c8e100003c80e609eea800ac375f90055a3d0e740118080006b043e6c810a08010bb0229a8805417a5b00006055cf400040800e8f001cec804e080006dac0bc0804e,
  0x807dbd006b6c80482144b400c00872f6100002c804218326000be080496d01b60c8356080ac57003ec8850a261a0c002808005d5006c9c80120817b5d0005d0801e1b5b44004408d9a2300001480220c42a800745d3e0000a00800af3788ac080124aa834000603a830004a9bf0d4004608000a3042750805a081f0b500008480063296100018370080003602175c00140804b0702cb548016080052f6e88c08008030910003008008a500a55080b4299488009608001c1a00604809008006df01a5fc805e1a5f2000067f617c016e08001cf00fca8801203d77c000e3d65e8004e080392f0421e48052318c4800b6150854000408018df001164833808b1fc036c4fd294018cae992c0006080526d001478800435cd3000680800df3032440802418ef680024080b587000230802808000f116aee0800e0256dc00e2,
  0x2b253c0018080356f00685480060800139080017f018831002a6536cc006cd12c0c0030617d6400421944e00004033d08002a0d43dc00180802cad016d3480380805461000604805807f53c01763530f8001e080af570006d4800a080dbeb008088803e48863c007205a0b80024055d5000280800ce322d040803808005570311f0805808017b300b2e0800c08001011722a880f2080013d054c34865e080103f055d28801208004e105ea4c802adb3930007a08035770326b4802e08033b90041a0809e5b80ac001604f998002c0358a0000408003cb08004bd0076690014722fb000903b8690002808010873c66c0800608051df01580480020805c7d000410808a10d5ac002a041d9800280832bfd0001688012080013d0fd7c4800608001bb009d988054085b9810001208038080f91d0006b0802408591010000288028027b28000c90f780001a08062ff00040c800c,
  0x8281570000c48046080014b08001f70b55f100fc080a04f0011b880260cae9510000048042080083f01166880060807d530008ec801e080114702b5e0800608001370d816c807614cef80068142f2801cc0800e7d002ac08132042ffc00fc0815b330004ec801e069168002008074b7007858807603d0a4004a0806f3d000aa880b408001bb073b80816c080229f0c0e58800c080002b827670800e100005942b56480600a1593300001480700db99c00f8080775d0175ac81ba080028d0faef0810208000610f461480320a9bc8006c44b39000480800d0f04fe208072222d0400220804603000c18800c0802197004560802c08009710074488040039df8002c095270008829baa000140801021002c08804829394800947b99c0011a07c8e4033608053db000720824c080006d08001150ac5a900149ba0a0003008b01b900008081369853bc006e0802ecd005c6880400801e7103553880020de1640024,
  0x458d1c02e6080024b019f08800611da14005008001e700ad0c801676032000b414ba28003817c0180016080040908005570058d50036093b89900003080682f636000540903e80034080838f000750808a08072d900348c80023b24a8002208079930003b480f2039a3002ca02c144018676a65001fe0801dd70018bc802e0800e6b002c888030a831680024080013901b7508006696c8400080800b6f140e9480ca081410d00384080800800a8b017cc08298835890004225a85c0014080296901694c8016080046901c908802a0800a9f155bd4801242b1c0001208016cf1f0254802a0800c310b6508802c184f30002e080c6a1007044803e4eaa08001608302ad00071481820867d5d00011880b4021200017e37cfec003c0e2b540042318798003c0802063048a50814a1fa5bc007208002c50ac128802a081e1af0001ec801e080358d002c288026,
  0x678c4000a08013d52da95080740fa408008e9f6b04038608ba8003aec56ddc00366293f800060811d350029ec8024224b24001c036e4c00a20803a6d004e48809e0519ec003c08016d301815481a40a59d4005e080074b0b0fd08008b1ac6000280800be102a5d0804410c798002a0802a1305440c800a080031d02076080180803d9702f3708006081268f00029480120a5d8000b408000172b9f68802c0945400106055d0401b80804e91001d14806001a39c004009083400300806a07001c1480740805e8b000aac8016080310300fff08050081c391001e50807028b39001e224993400d208ffd8014e0800251c5345481ee096585300001080a00250500038453280002a0801fe1001a2c800a080016f08004eb009c19003608006a10024b4802408003cb10935c80a208000950faf20802a11e86c0018cd343400020810a4b0020f8802a,
  0x80006127ffc0807e0801813020c1c800c0887ac008a07540801080857bfb000288805601d3a4007053ab4c004e08007d30220e0800e0846ea700003480e8080040900b814801e0dac58000eaa80dc000a081ae270003a880060891c910000e480060fe9700008093078300002080100a7c400024080143317e0f8806e2cc75c0108168d4c00d20930c80136080064901f6d48054080c371000234800e080010d056f48803a89ce5c003c78c6fc0044c010e400700805beb01df4c816a08032c902c990822e034814009025a0ec002e21e7d800140804919042770824c27cae80054080178d0135d08028165c00002a118eb400ea77665800382ac818006a03080400ae08002590800287007309003c100d4000720862b310001bc8032080051708df98802208007bb057654809e212b18000a1ac5d400120b4840000e,
  0x892b7500004880020801247003a84803444e23c000255e1b800240803aeb023aa0800a0bee9c003c080af4f000bf48014ab511c005a08050710011f8800c07736000dc0805b2b01ca2880080ccf8800580815151000648802c080a4690056f08046080819b00023480443bbf6400e408020b900d52c802a759860000a08498790000b480182e752c005a080472f007a28802c067630001e02c35c00040815f970003e4805a091a8800140801b370139f0818414368801f4080025102738084ae5d94d40006086d9ab00004880780803e0f022d8880240800065080028705b861000e080ba5500020c80460800abd00a068802401ee1000681ce7a00090180001f278b00800a17d3fc0006435d20005420d588007a080018d00ab2c801c08013c30441b48098080420701741c808a43e39800ea08003a1221bfc8222339e3001b02c9e3002760938b40052,
  0x80007108000b32dee0900c20861a6b00002c81443a14c4000a0bb9980048023dd800900618480104095fe0022c17e338004e19926c000c0800df309d9d4809209ac900034080175d003528802001c5f8001008001af0381a8803208000df118c94803a77e53000180800599024a20805a6f003c0032398c480138081ad110019e882102216a8001608342890002048008088085d00001c80820800907c5a6a880440801675001bd08052080cb9f00039c809e08000ad0203f0811a31cc7c015a0801cf90ac72881140801741119100801e080044355bd44805408002f500e94c804a0f8c0800dc080160f0018f08110080061f004390804c08399250000788062ac612c00280802f29003684801e1de24800d86db0d800ec6bd140000c0800c25007658808208000d33cb9ac80080800059080018518f16500480800da3318ebc819c08000e908005bf0202bd001808184450028d4830208155d70003588280,
  0x898600048080074b0032508028080002508003b90efc4100aa0b8cf4000c4a0ce40094594c3c03563f73000378080016101055080d0080010103ac5080180805da90057c08044080115943356880be080082907f374803c3acfec00380805d790149e480c40805eaf0013bc804e08002870800373020611006608000a308000ef18860500300dc13400080826a1300071c801e080f2ff0034588034a66ef0000806fa400022701f4c0074934bbc009408266d1000084801408381470000a48082080165500aec080420b3634000e09012df00002080fc0815c8b0002a8813087f8580090080373f054b588090080028d00f738803208f393d00001c813808272c500007482e835531c00ae08a67f900005881c80ce258000ab60afc002a08000650f6090800c08024cb01351880b61a83b4005a0cff28002e0874a1900012c80180806719001854801a792098000a08005b3003ffc80c608011fb1dfd488060,
  0xa7b84000c0800dfd0311748016080cd97002160800608ac7b100003c804e080c64f0002888090087830b000048808408048790017d082c0080285d00f770800a08002390494ac800e06bfe0020e080241900ce94816e0801a1103c378801e28c35c003025653c0008080007108002cf02d8fd002808001af08c49c800c06dc8c0002b2ed7000400376b0001403fa1800540800f4701d200817201a604021e080008908000f109052100360800f290713b4801ec736b8004c05fb20004e0395c4030e0a7518001008001f701fc98801408214750000a0803c0800d21001dd88054080179b00da8080881225500018080f1750020408072082773f00006c800203b12800160cf99c00560807e7900e7808034080004f08000c104dc89000c059a0000e6080088306c17c80600a699401c60800fe9001ea88024303420000c13ea98005412cc60004a898fe400340800d870e6a3c8062,
  0x1910b4002a0889cf300011880520959b5d00000c8024084c0c002a9f4cc8003e090dfd700004c80120987d95000028803a028b0c000208000df080015d027fb1001c1211b8003cc6e9a0002064ea60001c08000ad8ec8788002080092f050ce48004d35ef400120adcb800b6080020902e87c80401008cc01aa0c63480072cb529c0036d14858000611e6d4003c08124070004bc803e081581d000cf880661a843c00ee0800b4700474080de0208bc057008013f3051c248018082277b0001ec800c378e94007a080b40b000448804e097d2400180801231002204801e080cf070004a0800a8fd5ac000e427a300024082e7a10001788018093e08002a7bb8e40058080356f00cad4808608014b7001a7882100800469003548801e7b82840054694924008a08060530102d080240800c1130d4988028080156532bb788018080011b00cb288152,
  0x1ec3c800ae32d4c400900803f0d03ef7480640807b3700a434800c08004c706776480721212a80008080006d041fa8801e0826825000aac801e0802263000770801c080031d057fa8804408005159596508010080d7ad00015082180c332005f208156f10002f480f80c171400120800a31017f7880220873961000084801a08001250174b080060805c47000cf4804c836184000208021730077f8807009f738002c04aed0005a080d74d005624806408001192b4b14801408037c9010cb48016080007f065b80800e081e1510004b4800a11a4b0003c2c9cb8008c08001f3139240801c0362e8000c080468d000ab080300802467003a50808c040978000a04eb04008a5f7210002a1220c4001e08000251173c08084080b7130003a880860e740c0132b12ca80702080201100406c80340fc33c00aa08da72b000028800408010f1150300801202060400a80800d0105bb6c8008,
  0x243f0004a2e687c0006a55d1001300316b00048080035f2880c0823a080025100bd248062039e380016032fdc00a20805449003a08800205e15400120e0450000602ef1c0118096032700000c83ea08385490001e0812e16298c004c03423c005608000a701e040801801cab0000a033d8c001a081089d0005a88054080095900eae0802408008330031e88006082bcb5000adc816292b178001808003730044a88006080116300f304801c08001c100f414801e2e04b800a20804f6d01a91c801a0816933000aa080581eb49000e6cb945c006a080351d029970806008000a702da50824608001c9080059300afbd03f8080017f06d814800414813400e670ca00001e08055ed00a724801214582000040800ffb005808800808001610de9088066037cac01480ee6140006892b600020aeef200016847764002a0806bbf0037208074,
  0x80139134aae0803c080a5df0004b88006081a2eb00113c800408017b901992c8056121288005e093ebad00000c809808276530009ec819c08011c5003ce480a20800d55053d00800e0802add01b824801047d6e40032083fb870003a0803008003470b140080300801fe701202080180800ed500707080d808015f7001cc0800409ec52700001880860e611401080483a402b2080f4a3001ef880ee080e94b00021c80a80d413c017608030230099a0801008014e3179700805a08003ad0ed1ec8066037c80002a02205c000c25224c014a05bf80018c953328005a97962c000c0800871008a24806608016b50068d0802454f2b800443800002c264b6c0240a11099000008805a050194001802333c002a0801345211880803008000bf018860801602ddd4006e0800fd1005398804608010850033cc81ca09415a100003882521b33a400e8080023902a44480445558bc00100258cc0006,
  0x67e0c0008a46c9c000658f0400016080187d0038f4805401c35c007e080061f4b0ff080080204a00072044c5401ea073cc8004408033a302d820800cabb948009c094a10d0000108088230c4001263da7cc02e8080013910fd6480560802069001e38805a05552c00a032873400d4075a1c00ae083326f000800800a08005d50a9cec802608010852c52a0806a081babd00048c80540800259013284810208bce0003c1cb0d8001403ef80001208007e122b04c80524f74780002080148d0f7064802409ca3400343c657c0026080127100839880901558b8003c0800869003320800a44ba7c01b61a63a0042cc607f8004809d008002601b8cc004801fd24001e0800d8504f7e080940800b2d90b2c880fc124f8000142bf048003a64a8ec005608877800360f91e40096,
  0x8179590007c480288dcc84002408020c504f254804a08005b301ee50804c08001af00bce8802a0826f4b00027c801eaa4258004e038694000208867cd000038801e09274c3000034801e111cd0001611241c0024063d44000c10f7c4003e0ed2680006080149f0333748054083f1d900007c802e08000df0220388012677c34000e080043f004ce8808e08009350506c4800e034840004c08273730002e880383c3f9800340800dfd010290803808119e100196080068ed5e4003c0be922b000004803c080094d1069dc80d208005cb113840802e0800b03303a2c80500800101065af4801e063ad802d40813aed0004208126100006db7396c81f8c8b9d40198080002908003fd0ce005013808004d515458480060803f590004c8802c08000c10800119037f6100242ded6800ac092400001408002092a62c880a80409d8000c0815787003250800c08424bd00021880d2192d0400a208eff0000a,
  0x5e01c0000a080006702427c80060808d790067e0806c0804043001f988032080606501fc04801c03aee40008066cdc00be080258d0071a0800c052ff8004a08004c1542f5c8072049f30004608002c5005dcc802a08001cd01b030805408008270027a881980378d802b8081f7bf0000a883a82807b8004a0800503004d2c801602eba8002c0800d1f017600807608004450708848008080136901192c803a080064d059fd08050080387d0163708040bc715000b633a714002203894000c098cc40002a080023b04ded4800808013570306ec802a08011ef02d9f8800c01b4f0002811106000080801a4d0030b08024080227304a878804c0801a3f01ad90801a08006fb16c9ac80a807a95c05b03c849c00260803661003d0081fc1d2ab8006cc12390002a08544370000b4802a0829acd00010880e6072224004208570b5000038801e082de6b0006c48028080062b004a7c8038,
  0x800469acc02081a408006b9004ab8822e6f0a4403860a691002e008172f10000f080a208014bd026cc4801aa504480022021bdc002612d478001e08ce75500008c8018080100f4046e4803002a22c002a080081515c4d8807c080d0990003f0805a96831c000e080092f01d3c080240841501000038800ac8628c002008001e70800295026855000a0801f1b16fad0804e11d75c0086077758002e2412fc0054080155f001aac8012080030102bd408384191fb80012080003b080016708850d001a08008e903e7e08012044aa4000c07ff9c006c88238c0096080c07d0011e080a80800f7f09ff1080b49ceed802fa02c06c001014ce14000e2f2bf8004c01d160005c080137b000ed880042eb7e0001a08004ff00e1dc8004080243d000bdc8036080016108001a5017a19001e01b98400c2c2f728001e080b31d00034480102b8d4400600862b6300006c800e,
  0xa3d90500000c80a208684e50000a8808a080031d0274bc8048080055d00cdbc801208002a147d300800c08000ad31f2a8800873212800061f21ac0018083fd030001248064450f0c0012080d5230077108036051354001e0800b23002dd880264822c4001e08013d903418080240800e212572d880543f7fd000160805b25001cbc807208005d10031808032080642700bb2482680ce2a400360800b5d0bd360806e0800de502e55c80180ec90c0046081aeab000108800808008bd005cf8806408000c108002870130b1008a08190fd0010bc828409a25bf00001c83524b021000240cc198001408018c7053a408048036bf0005a16c6dc001eb101c0005808001990369f0800e04034c002a4943e0001e88b22c002e080634301ace8801e229e6c00aa08010fd00d3b8803017cbd8005208002a1018114801877bbb4002446ae74003c080033747a50480500823b1b000a648022,
  0x73fc400465f79600038ca9150002208009f700ce348042080032b0358088086080188f020e1c80ca1a7b88006c080247f030330800e088bcb500004c804c2aa7f4005c0802d490005b4809a08000c702b290800e080276d00443c806a0d5060004a68f19403d802e8f400de402b20027608001b7080069d00eecd00043761dc0066080008303fde080142941180076bf77440060080425504217480181d9c4c002a0800ce500cbe8803e080035b06376c80060800aed002540801608016d300c42c80180718d40012080015d1b48c0806c08002d728bf18802a08006df0593ac801e071b08009e0815d3700080c80d69398d00012080005308001f30c23ad00060deb4000ae02a8c400060812ed7000138807e1b4bfc004e08034c901ac408152080102500d5d48102371c18004621a164005a0805197023d1881e21a291c0294348334005816bce40018,
  0x9359800160800b99019104800e02afb0000a08c5ca7000054800e080026501c1c0804c080062f2c449880125da17c002a080001d083df0802c30b6380010080033b701fb8800eb50dbc00667cf8d0011a96c17c00a2083cf801c2080202900612482e0aa33040032080006b12ba10807c08001e74ec828802c0d50a00046080217d020de48068022d2c006c080103902329481a408c53c0030024efc002208000e59dbcc0801e0802135016a7c802008019310169848022181b00009c7df8f80030192b8800247c8ea000727c170c00060800a8b06c0308078081a26f0006c0801a79fc24051c1a699c008809d380900000c80420800869002340800e0819ce50003ec80100816f51000dec8006312f180018080329902f268802408001af024180801239053401dc12850c0088776d0c005005d0d400220d1c7000c2,
  0x7741001ec0801f4b001ca881800802be70027e8801608003470101948018081ac0b001adc80720801a6b001d58800608016ed01425c801a08004c71c7a2880340801c090015f08024080076d257c8880060daab4001a081ed210000c880b805b3f8000608014590fb34c8048023cac0008080022d01f8c480040b4f9c001e08d6a0f0000188012080421f0049bc8002135020003a05202c0026080041b0c2920811208efa4007e65bf800054081ea6f0000d880da080062300a784803c18df3400160801cf90d4880802416906803020ff67c003027dd5c002218b310001e262584005c0804b1f0004fc85224f80280034031dd0000c019e78004442dab00070225690002ac8c19c000e0800089020000805208024fb04bfb48068080015b0654bc804c08000e5012534804a0800a7f06fa6080240800a4976e32880b2661164010e080013333b1a88230,
  0x119148001e2c8104006c0930541000024806e081d0bd000278802a14364400940228b4000c0c414c001e080b735000288800869beb8000c02dbc000100801c7300492080660801a030015b480420802d61000b108048080480701be40808008001e70dd5c0802e0ce4e4086a084ca8d000030807209066e5000024802038a5e4009c0f035c001c08c7f49000024803e080017b4e86808028080015b0d2e1080081161e00018080016100f3d08012034d8c001208045550024f880523d692c000808002dd00653c8006081e265000908802407d1e0001808000b3080013d05d49100041ac6280006048324004a080c659002218800c08043af000af0800c0813d51001e38801c08007570169e08084020d18001a0cb32dd0000048042080d597001d208024135e9800124c8b0c000408001fd050fc4803e0546100090c5d0b0007e28c7a4019e080084100b8588414,
  0x804a5d001248803616980c03f208ab680006082407f0000dc80280800cb30038048020724b0400120e481800dc5714d000120801b0500123c807a14273801ae080047f81bdfc81ce080041902142081dc1b1e98005eba4e5400080800c9d01ce1c8036080074b61061080100eb05000120b15ac0060079a4c00443c4cdc000c69441400040817a1300014480365f89c800440bb2100084080008308001250241290060041f3801c2029d5c00c40807d030060848024080000d47868c80204a048c009696588802fa0800bb91dbb8c8132072bf0002a01e91c002e08000d38bc080804208001d30096848038080254300b05480661b6bc0003c0803ba7016e288058081f979000348803e2979c4002a08000c70fe5e8800a0800a8b0039b4801808008270028a48048080080f042c0c8072080739301c9b0806021cff000128a99b40042,
  0x8005d500b010803208398990004b4807c082df65000354802a0625e0010e080cd9f0005c4806e088ae9300003880121a69fc007008000972598fc806e080151f001058804008016b5024828808608007eb003dc480d2080062b023b58813204adac021c4592cc01680f845c00be08000c7080031301887100501c3570000408587750000a880600801aab0165d88002080152b00dc64801e08009fd01088880340803b11002460801e4090a4017008001a3041e2480400815c950003cc809c0804fd902745c8156080094d06e2208006190434000c01ca34003c0805273003624807208000c50671a080240f322800180730680006081d34b001b6c8030a8cf24008679f930003a080049d00a5b4801e0800241047b80805c0801f5100177880be08045ef00bcf4806c29b044003c026b740026080113900379080180802089001a808046d39644007ea7a2b8004212f3b40068d480fc0016,
  0x80042d009e9080223ac7ac000808041f900058c800a0800af1007968803c0800119080023b012b11003e0805e85000ac480a24081d0005e0809e3b000e1c80c203be10004c092d861000018805c080f56300172080640d57c8007201a5140320080009d24c044806a03a7a000080848b53000130800c94e5f8003a080006b03b16c80680801ad702cdac84c60800b2d08a348804e0ac77c0014080008308005d5034475008a081849f0002308048080050301f8808010067aa000980864849000050803a08e2b40054280000370a32c800c080194900a56c802401e654004a12eea0000414b668000e1ff06400c6083067300005082ee5295a4003c08000d30a328c801c35538c0078080044552f6748090084573d0001d482108f80a400120800de74788f080240800ae7a248a8800608021d700128480200370540028075d2c00de081070b0001b0805002fc90002ec3ed6c0012,
  0x8011452829e8802e08025e105f7e4800c0811bc70001bc800c08002ab007c5c806801e28401ba0dad1800205627480664022f50001a0800125015bb48060047aa4004808009f71c510c80065573c000220829cf5000c9c800c080037302094c8032080f9a3000200802808018c70bab7080380d4e4000120747f40052566aa800025861bc002408091510007fc80540802ea3006b84800c080363700193480220801a7d03f168801a08011a50211e4801c0315e4001e080035f019680800208ac05b000034803008024670c82c480a608026830007b0800e0801ca3024eec804671f20800a208007db015bdc806e0b333e500000880e20808f8d000384825222f7a0002605f8c400600e0cd4008408001c108002b300a94d002a0804be9000ef8800a836e8c003c0a30bc05240801ea1036f948082080074b00cf6080360803ffd038844800208041770017308012aec2bc000c08002097faaa48072,
  0x7f88c0028081d389000654801401b4540028080336b02817c801e08002ef00fbb8806c021270005610b1640028084e86f00014481fa0807b2b0008c0800408031b100e32880321d1f04001e080ae130022588004080121d02dab081040802923000f9881e408002093750c080ec0804ac500072881923597740226080fc61001f6880bc01da8000343c63d8004e0804553000ccc801408002b300741480420538f0002e0804e9b0008ac8012080010f00f99080c0116f70001408004bd011ff88094166380004208010c1049d1c8074080047f4f7a2c800a0b6d00007a080522700124c803a08006d949b678807a0800dc7080294801c01dfc40072994038025210044c03f80800b112825848082a5831000561d653c00782fc074003a0804c7f0046e080847d11080032024f2c001e0803d370049e88004080022d08002f5012e11006230a31c0012188a580090,
  0x8005b30b50e0803c0801d3f010338808a112cec034e040ea80026252ecc001c08007e1029f04804402d72400cc0822f4002ad594c0002e080247f097f2c803c080156b01188c800e08028f70005b08022034e9c000c090841f00003c808008012d1002fec802a08038e30024e0806c080092b00365880f00385a802f4080e25b00290080243e9b5800280800dc9157f9880780817e43000168807a080017b08004bd00a935004608019a3020ef8800208000c101574c806c080055d00745c806a0800bb70017288066080008935e4f4805c081227500374c800c080109d0033ec80b49e6dac0022080035515c300810a03f064008a08004070c0ef8807033361800a8028cc8003008003e50a75f8801208007371fb57c802caa758400780b759c001208014d5000e388058024b28009c080006d2696d082720804a23000cbc81a8030204029c080ca730017cc802a15ded0001008496250002d08032,
  0x1536f800220663fc000e0800dd52bf558806c036a100084080bcab00023880de080089b007da4815489489400600838f7100030c813e080188f149a4880421d30dc00240873bb500012c8044186c4c00f008bf52d000034823e08017bf0460f8810a0800265c7a1f4805a9aeb5000460800f6b0f95dc804a08125db000310802e0910f3b00002480980807907003764810608005950469c880e6766b3400e851492c00060bdab00008427e20000c59bf28007006fdc80096080207d09042c803808019b101e3a4802a0c384800ae16f06401de08020110012608012063dbc004ebe8ba000480803055019050808008002f90235708130ad7cf001fe7e9774011a54c840004440d938003008002a501ca98801c747f60005c080bac1000668805a08002efbb3ab4803c0800a3100f244806608133cd002b10804c08000490800053429eb900742486b00088,
  0x84bd7300031c807e33a048002808000bf01d298808c0800869002680805e0802f11000e7c83f034be1c028e0c781800080802c0f000968800c102fe000040800301026478803cd736a0004a08006cd4369cc806c0819a3f0010cc814e08019310277088126088b8d3000024803e595510003c080132d183418801808045ad004f48801001a478005a08011a11ba38c802c049414002208001f7080024b00ea79004a03bec40048841fdc0006d6017800124ef9a4004c080046316463480380802f8300760c80660816c490000d08016080359900177c80e61b7118033a0d30a4004a25ced0001c0829bdb0000a8807e08000c50800119012ce5001a0803029003e48807e0801f1b00085c8022080963b000378802c08120b30003b08042080325d0039ac801215702801061ab58401b60804a89020b50809e080aa950098e480640810e1d001734801e389370003e085b805000044800c08006fb0164ec805a,
  0x8024af000a4c823208001eb02a5d08078075a80000e0e9d3400a008fae4000e08003cb0061b8805a08951df00002c80a20800b15002b7080700800923ced9f0823608174eb002d1c805e54e118016a06cd4c002809b69d700000c803808004a302704c803012999400ea08d4e8d0000408060080857b00908080a208009eb001c8480482889c400700aaea400060800935006540802c147f9801a216a5740020d562b40010a4865c0072085661b00006080420adebc00900800e9b0042e4802405d9e4002a15e9a0022e082e967000564809e080f0a3000418803c02761000461c5a8c0086064a380138084504f00014881089c20c80016033414003208d788700002880162708c400d208002f5005d18800c0800a6719a70080063a17cc007a08008ef0044008084080766f000458804c0802b8d020ee08002080e3110003ec802812cb940014,
  0x94a0ad0000108024073e8800160800dfd000ffc80622822380004080c029005df0803c0803ea1005b388012ae2e44000c0f78fc007232c6280014080ac09004190802a0801ebb00503c80cc0801e49008d74806a0aa550006e0a21fc00040516fc008008003b3005c74800c29852c000a08514670000c08072080c8030086948006080d6c70006f0800e080adf3009f14806a0800b47051c608068080013908001510d4c91004c08004eb011b38808c2f38a00172080274d008cac83960804115011130801e08000b337af4c804e08033f1006018802605665c001e08001f3080024b07ae110024ce6398009008602ad000058801008016bd001a28801408092b9002fc0804e080004703e8f4823a0800517299bd08244080c9bf004878801208035a1000fb4801e0800265010158804441f74000480804fb70011308004103278001a07993c00ee0800107015dc88066080085dd241dc805a01f6f80032080023b008df48030,
  0x148acc000a0800ae505b9e081080800fd9068130803e081b6c700013c80900809635000e8c801806277400309aa3e40028080058105463c80449c2c54000409ef9400f2080260f00e02080040803eff01f7b880cc70860001e24a9d4c0312658bc80076080276b009c9c8032744d78043e070f3c001c0455f4000c02568c004e080002f63f660c04801ccb0001a0d127c005808082fd000aa4800c7c1ab4000e075dd800120299ec006c080393d002d64801e068380001c08002e7008628800c366c300012279b94002401a03400068b6c08001808034e1020b08800649311c000c080122909a56c805a08007bb02667080303912f00422080048b0059e4827a08009550201d880500801aab001348801208008ad00a384801208000e3080010700fbf1002a080096b0232e4802a1efd18004c125af00078411c000038,
  0x1caa28000a08228e300006c800c02844c00360804fcf000e40801209da6bf00000c8008081706500094c80a80800fa3007b7c80420806809002228808204fa1c00ce0803235001dd8801210d85400480d3c34016c080074f0146648158080210d000a0483f4080097702b944803c0ec2d4005008018a70dd734807008006fb004b24805a0804be5012d98809683df8400420800049048408802a0544d4000208003a900d3c0803a0806c9b0012fc802c080059526396c801e080650b003a18803c0803b81000ec0817a0fef1400ca05c5980012036edc006008003010217a480500802beb017434808404a4ac027008b9b4900001c828625e54002f00800ce507f1e08012081aa53001e8c800ca172bc000a032310004208003714a8f74801a08005c9002c48803a0800ceb7c7b8c800c37443c013e0808e91001b90800c08003df1c96c8805a046c8c003040f20c001208001bb8205008026,
  0x801d6300612c801408065390059bc802a04f58800460805e070003fc800808009f7189a4c8036080033b0105d080d8c9e900002808003b30671d0805410efd80066074d6c01a4080164501545c80da080281b00a840853a079ff4006c0800095080035906f2bd00040805afb003c6c802686a1a00040057d20002408006f77a4e2880621fd66c000a01b90000ec0a3c69b000008802e08041110007448078080024b01c1c48048083d2af0001bc80020801a1700afa88054291d60005408005cb03b1388076080018501d2a480fc8f4edc01ac020fbc0004219d74000e855da8004c080025f01c50080d236771c031208222a300007881e8080010d08006fb00e31900248d9d60001808016c31dc93080960a89040042080bcb9002d4080ea35189c001e0e8750001608024cb001a0480020803ca7000700804602e53c002a080061701bba080260807bb30010e4805829c3f40026,
  0x259fc009601f3b8000c0800517079b80801c354ee8002c0984c15000010802808006d9a9e360801a08526810000448132080110b001a0880600814a470000c8821c02747000a0080b6ed003390823c08418cd000058801e064ad4002e63e64000ba75cedc00c80802fe70060c4828e0800115080018d0b4e21017e728c4c002c2118c4000608004c1011e40800a123edc0002071a8800a28ec364000a084bb5f00003080140800511020cf8801008014212c97788012080854b004b54800e0800fef00254880be08039950395048006080074f5331c0807810ca100144a38d6800146e38a0002e12909c00740800e8f23755c8300973d2403ca10000fb0669d8817003c66800040800043080079f03a621000620f184001808008ef11409c802c1d3144004808002ef128a7c800c28b32c002a0b8450001096fe1000e0080683b000a9080040858a8005a,
  0x80023b013b2480300800871007ecc801e0810e070000f0800e080179b02041c800a93f9c000b408012df2b2948801a08134b70024048012a77800000402fb68002a7fee34001a08001a30401508076081a273000c9c801e06d668006655d9940032c2e2280040022f0800624a0fe400b2080014b06a3b082845a8c48003a08057010108e4832a996de000140808f8d00c47880306698d80004027390001207d8a40044123d9c007601a088005c08030c7001f40817208001e7080020b03c03d0102081424b000678813808007b525ec48804acea53c005e94ec7800200801517129f58803c420d6000120803565016f0c807e08001e727f8c08006080010f02146c8094080063d2d321c808c32138c00c4194a8400f0a02264036c2b5ad4002c0800af1005e04801208043eb0011788024080141b07a95080643ca15800180938e8001a,
  0x10c7500004080006b080017b023b99006005d9a8000814699801860802c870014ec80342e3d1c0098130c34008a080c0b300712080f008000c7018b0080a2026bdc019208008e900e078801008000fb039738804e366b4c0066580c50000c081ccdb000498806e4b43cc00ee3690c000720800ec3005b8c8006159e10005ca227f800340800e3b062a3083921f450c009a081bacf000b2880b472615000200800e1d053770802808001a504122080560800ed101f43c80780951ead000014800a01e2d00054080094f2376a8809e08037070005e480240312440010080020b184d1c8038080037307d6a48084080083300325c80280e28b400060808c6f0041d08074140318019e1a03bc06c6080d459000160803008000652cce00801816dd50009c4df968003408028ed002790800602d05400369994f8004e0805147011e2c803c01f7ac000c,
  0xd1ba1c000e080138700122880820d521c0222083a5ef000180803871725000060800bfb0090c48022080001f98d9c0803208006a301e704807602ca9000240b1018002c08559630001f080781287e00082081adc100023480920803577000e788040080134300226880b0080205f09e03881ce0806ff500152c83400801c4b002cdc80621d0ee800480802cef00b8b8801e12e554006608001070386e0801006c840000c237618000808009d9003278801e119f2c001808023b1000b3c80880c6ffc00121809d8005c08000895be640802a08032e905db84804c08001d3009da4805008071d10007648138138724008e7e22f800488a23580006068fc400180581ac043813a54402900807e29004204810c08035d501484480ea05fa600042080793f0005ac80726c1e7800141824b0000604f874000604ec6800180800eed014788800c,
  0x80cce900021c822499b65404b0080049d014bdc802e0cfd680008023b28002e0800e8f002d0c80362804a0001e0801391001f8c8026080085336d64880640807133009ab0808c63c1a8001808018d7000958801e314c740076080855d0076e0804460fdd8000a080024b79458c8018080008970428c806c080b345000d14807811b5b4007a0e7d280006080073701250c807201d2e800940817995000600803c16d3580012080101f13ba1480083aa71c000a08006a10405c0807e29961c00d80800c95003f84807a0229a000643c21a8007a13daac034c12bc34016408276fb000a7c811884453c00060800377088f68804808008f511ea888134082fc0f00023080180296e0003c08882d3000038801808002330108c8809a080044931be04811a0205b0000ec94454000c08000890350d480120800ffd03bb4880a008004454ad31881260306e40024,
  0x915333000028800a080017f00d32c802023f11c00660805c6f004c7880180a709dd000008804201de24001201c4900012080038b0062d4806c90c214000c0826a350003d4808e16de20001208019cf0029f48020080732b012fdc801008005930053f480380bd25270000048076080006708000d30e5201006c0800e270016f8800e0d275400e20812ce5000708804408018370016c0807eb8081402ca08069c1000850858808083690030e0817a2a2b9c000a0fcac8000c08006fd053a0080061bba84002c09e89c000608074e1000370802a083a03f000314801c080074b004c2c801432bcfc0046976e900072074c4c003608115b10003008020080077313574080282baf700036a93f5c0008080df5b0002ec800a0800fad000f60803c0804ccd00079880125ef524003c8ed424002c0aa2b4010011259c00a80bc4cc0054080031d08007510081cd0038080033b0cab6480e8,
  0x80c81100218080181b1cd000480c80c0000675533c00040803b1b03fdbc80c608016bd09dc208030080020900bf40801e2b8b94001484e234000408000b508000c70169d5000e08231250013a8802e2f6844003c901c5c002645f418005808052ff005988804809a8d800b60227e4031e080e48f000130828808091270037a080cc0224f801c206245c0046080b06900355880b0080390100e5d8803408000f108001b702649100480801183423660806208008e18c0c3c804c080914500105c8018080052900a77c80980823f9300014c8042198ca0000a0f300c002605e580000a0748a4002a08012c100c288803c0804e670032a08012080399100177c8096c4c530006008003d754b250817a0800971002f4c8308b96d1c02440800da30255cc82d20801d75008de080040800301052f98803610e5f4001a08502bb000068800a5ba814002408000dfb5f2fc800208012d1008e7880a8,
  0x80040945df30808a2606840066085c153000050803a080683b00450c803e08419b90000a08016082f3390005048014b22de40016038e2000a84b94b00024ba4188005444dba0003c0800ce501bd0880740803215000940802e0800ab50253a4809c3443c4027e087c70006008f32ab000010804632b6d400260800b93212128808e0fe0dc0060080010139f7748014132fa400a233df7001d2080904f004d34831240411800a80801a17002c28805c08002871148008010081f5850005a0802c0f6b38000a08c364007408c929f000014800a086bc800803e6f08006603c7e4001608010af001f8080480800cf100d650801e0a58b3900000c80a43b098c01620de36800d09be998007a242644002a1717c0006a13f2cc00f20800d010011c881142b1ea0013c08001df080026b0098e90074081a85d0002808244040f3800bc,
  0x3e748009c08005abceec80800e08019492136ec800603d56800360d89bc0036080137b1a1c80800c3922b8000a01ba44000208024f7005e308030081a4f100041080ca08002a54a3c34801208058df0009d880300800139080018d04f759008cd084c001420b2aac02ba080055d2c8f4880de080023901852480ac080089b01812c819a08008515a8f8082b0081e8350005a0802a080045501806c8014080b9990053ec801c08032ad07b444803e69ad3000162b7cac001e0800de700a9c880ba08000a74a228480260801d230f7df8803c02131000066a3a5c00240818d750000dc801e080b8bd000140804008002590216c08062ab63ec0030080c4b700510480761000067752f7080fc08072cd000bb880500800af30107988096080040700f2bc80041057ec001208002e3289bc0804408003050c97e881da08166690000c4829208002235ac72081be07296400480802e2500e1dc806c080202d00160c802e08004eb0745208038,
  0x58288002a08139eb0001e4808808014b10b4a8c802a0284d0002a086485900008480141368dc002808004cf00347480063ed2580044082d14b00007080460800d792586848054d71264001218904800960df05c002a0884b800120a11e40026029318000408a6465000060800c75b388003208151550022f48046080018501174880260850b9300010c806c31c96400cc01d8dc01182a7c140012080c9890005e880201094180010049cc8003616ca7c0026692c30007e081277900182c800608d3b80042080156b01708480401a1b64002c6ef9a4034c09b84e500000c805c39b95c00060800295376310802a0802b1300688c808a081395d00057880de2ed56402c20a117800b4083bfb3000060802a02754c0032080296f0099e8801e09b62c00280d104c000208c2497000068803c09b6600034,
  0x805cdd00098880ee1f350c009808014a10085348018080135d003d9483ee08008db01eff080120964e3d00000c807208ba64f000048800c627270000e080143b013e7c801e483f38000c4cdba00058080011b080016100d951002a06804c023c08001e7080023b03574500300805bd5001fcc80120807dfb008420809a083861b0006e4805008006df2a9d94811e02c7300066080052f4649ac80d202a120008c081405d0001b8802a03946c00289d81d400260d1ee800300af328004c08020a10030608014080141b02f7588112a49814018808b15c500006480762278f80006080051100f09c80866afb40007c08000e3152c5880a208068ff005d5480080800dd50011cc80fa080159b2f73008060080004f0599408060080006d08000ad427081001408017e9004d48802808705b900013880b0091e3800040697e00014236378004c18042000201a16a0026a08000a3080039706782d0064711c5405de,
  0x8c55c002003aad4009a02044801c8037668004ec185c4006008001a307d784800801da04001608013df00201080060806e03001c5c80020f4ac000482f4dd0002408000e936d198800a0800bb70119f480f208000c508006d90124f1002a08078fb00163c805e0802e2d000ea083e0552ee000167b0654009208f5f0005288ba44009803f3d4000a797fb800380800b1514792880d608443870000fc809208003addd95e8800c0844807000050802a080052f39980c801e080055d025480806c0989680012080070904d1f4812408000bf08002b30438b5004403c4540046026da8007a080074fb5f4b48004037944000e080374900c230800c08001df0bc54880480ffbc8001208013c300682480c008001b702f21c801008397c0006542f58005a08021a103c32480ba0d7cd0031808017b30135c0801e080017b03789c800208003d100440080288554500074,
  0x5b3a40008065414000c080492b0004dc80483ce0fc00220801d21006258805c183ee0000c080244107e1e880de080427302441c800a08003fb003dc88008b05fd8005a08064c7000ee4814a3476e00174080009708000a7034ec9009a08002b300a11c818608001a501324880cc3017a000440805035002a58803a0b3784001411237c006a0800107019728800601cd7c024e08009c700c94082140800d81078768800208067310043548010081c5df00092480b40801c8b00459c80180815263000bc480560800617007850801208030230122cc8006080026505a800800647be2c004e0a8f5850000088022080074b0024fc8074080855100050c8556080010d03fa80800e09e0a4007e08067df01be7880040800b8d02862080188a93900062080159b0224848084082711f00011c80421abba0002a01c62400120804937007fd8800a101004000208041cb012f70804643d7e4000e08007db08a2a8805e,
  0x2afdc00421368e0000676aa7c0004080157f00348c8074080556f007ab4801808040b700046c803408004a30031ec802a0800e9500af98801a01db04000608071c3000b488042339514001c0801ba70008648108080246b0088d483c80800eed009c2c8264080610f0028ac80c6082dff100011880520809a4b00750c8062100002b4584e080280800f670035708152623f740024081d58100028c80220808b090055e0800208001e700c2248004188afc0038080149900169480180829a89000214802e962aa8002aa6d8a40014080d0cd0002cc800a0803455005d18802a08005990800853003205006c0817b390007ec80b028ecbc0004080349d003f5481521047d001a8084dd61000180800608000252b0d7c87080c9edc000c08015290016748056080588d0002e0802408009a3002a38800a06546c0006080038b00ab18804408786df000070801e7173ec0004080076121b8d4802008004e101649c80822f45e8008a,
  0x84d89900041880421c17a405820800463013c90824c037738001008011a7001db8806e080763d009e5480360802ba300da5080ac08001330a9d58801808000e50d2f18805020cdb80022080351d005484806008002cf17b944804408004816b1794802a085999f0000e8809c0800373014a50802a080096b289c6c800a3c45a800840cf2a0001208001fd0097d480780807b9b00266480126568c800680803143006a4880dc08000b50cd620809008002d700d8008270080055101242081fe8dcf9c01d4080098f16a97c80780802ba90014dc8014656774003c36327400b2080365902f568818c1236900038080001754010080360800de7004fdc803683b9a800180801e4f0682288048b1d138006c01f730005a2d33dc0028080071f1af4248026080065301c8408022085c83d00009c80320a149ab000008800aa8b88c008608084f1000d5880d808011f503ee2881540b20e000420806cf50057e4805c,
  0x8070a5000308800c16a080003a025c8c002a082a3fd000078802a080392500e694815c080074500a26c81525344d801f60806b0f013ca480c04ba584015e080ffc7000220805a0801ddb0d3bdc8096080047f005600819808034a5000f5080a808007553a5680800c0800e1737f9888064080002b171f6080185494b0001e083b4b900009c80120803095009810800c215a78001408046c7000ad0803c080045d6f1a788046083c4210000e480621aa368001c2607f000aa028eec00121d628800100804729001a88800604d094004e083c10029a08103c300050484820801051001e08816c9c0d80001a0805cbf00088c800408150910011ac804e0801d69002aa880180800b9324d0f88038382e58006608000bf1319d4801c0806ebf016404801897fd3400263767780024109ac00070024ea00018080d34300057080504946f00022080a3db0072fc800601adc00014,
  0x80002f080006b1a40a9001a22e5fc002a089cf0009c087a82b0000388004080299b00201080560cd9fc002801b6e4004804caf4005a0800047095970800c044e680014080d6e1001990801c080203309d7888020022fe8002e08010a5006894802008099e5001acc81d408000f1080015b023a5d000ad8828000187f38f00006080040700e6f480a40800b6f001c1c801cbdd83c005a4da7b001f4080013303e288845408bf800054021b580008080043f0800709004bc90012084357300020c80168a44b8000e049d4400121dcdc8000c080125f010b20802e080067f002814802a7c0590003c0801fe10022f880120817d2b00012c825a0805f09001ee081989b5cd000d2080a07900026c801c26d60c000e3e35e80010080024b0a07e8801e08266170001bc806608473f90002d080ae3ecb7400c608020e3000f18806e0800ce315d5f4809c08451c700040c80044b435c001a,
  0x4383c00080680e40022080016101039880b60802e3f00a1e480120800d2b004468807608423a900003c80480800083039da480b610b5000022028e8400c2081c05d000808803002a698007601d16c0018094cec00120a5d9800cc080003d23100080240807f4b000618805a14e434014c080742d008efc80e80cfedc00bc0800443019afc81866cf41802102958380108080009508001f3019d7901260ac87c003c126544007c0859591000054804823e11c001808005d1014c34803208003a901e248806617ee040076080013708002770cd171001808006b900cde0800c084cf850003d88018080055d00b44880365feaf400029a353800760800bb70063e4805c0866103000044802208003d75e5480806008001cf8b8fc0804a06320c0130104454008c080020b1fb12480e8217c2c006c2b1694036808001e70136e4831e2bd200000a08000975e5f84802a,
  0x1be84c0058080116f001494800e415880003444be78002608069e50179cc806603f100006005c440001c080003b080036d14da69000c080006b0800185023731001e0402cc00260d31480072b4cfa400fa080010d08001cf033991015c1b3258003e080b3c50001fc80d008005575b8eac803608004b1051750818e0801f850080e4824c08192130000dc82e6080069d10e99080b6024e0c00040c480c000e33d1c0004e12e7c4000a88d010008a0800d87001764801a5130b800b222a7e4003208002f90210808048080374f003d70800a0800a4900dcbc805408053e900b3dc800e08d02800580804511002f588194080ab9d00b0c080426e35ac0084080085d002504803a080010f01a7c08084082d3590002e8803e0e42bc01ae080ea7100036080122b6734002a22a20803621dcd74022e0a752800d60800b99097b3c80120844fc300007880140800d13002d508082,
  0x8010c906320080fc08001e728a3488076063ffc00780bc2a400060803ebf024ba0801808943000b415d458002c16bd1000880806b590094e08048053610002a08008ad01d73c804e08000c70800329012661025a0ae1340024146d5c008208004556d8d2080380804bb500a750801204a7dc000a0de7f8003c1da78000c0080115900390080aa10b84403840464cc008a080029300cef080760804ad50006cc80448609140034080011915efdc804408014330011a4800c12198400160306a80048b109a80092080b4c70002e4805208154510005708074ad3d28002e1c09d400d26f8e6800cc02079000842540b8006208aff0d000094807208000e301f12080b40816a230001e881902bfba8047008007cf0228c8802203c59400921ea1f00010080c4c9000930801402d098003c07e430003c030cb80006,
  0x427ecc003803f524001e080039711c110807c59c7d800ce86b8f40040af9af4007a08007271c6c48842408006cd00978083a2080adcb0060e4802c78fcdc0018080150b009d9c803a095c4000324c7174001c12ffb4000e068a080048080160900d2f8800615b24c00346b205c0020a801f4008a0806751002f50801c0242e80020499ac8001201ba9400042eff5c00620807fcd000428801c817b30006e08002093276ac804e3c224800041036b000782009a0005a7d9064000209d30d700000880220801d99008a6c806008000f17ac46c83c0506d3c002c0800d7900e8f4800408042910042848002080594d00698080180801511064450800408032d1013d2880025f22440042553fc0003c12a138005a0800233825dac805454733400a80ba56c00605fca2c002a02aa5802c4,
  0x80538101474880420809f8f00081c807409654c3000014806c080159b000b848004082e28b00072c806c083eef700021c803c0800b1b005424802a081a1970004f880e60831ac500004c859805c73c008c0805921002be48024080005908000892e5d9d023a080011902ca888084085422d0000d080121b595400b802fd6c00260804e5f02c5308006086b9030001c4801608007eb009a38800e080267b0098cc801008036230017ac808a0ae9a8001808a394f00001880060800a57004854803c08001eb13bdec800c08015f722b5dc802c6bd844011e114108021208298ff00015482280876fdb00003483b82e1064006c08000c7035454806e054590002e0805471000594802a080038b129c60802054ee6000f076f9c000160812f49001164800e080049d0230a8803408009e3128e50801219911c00ae08001c9096630803e080696b0005e4805a080010108002e301592100240802a8b0052588004157d7000501fd81000220491f40018,
  0x803103057de8801e0948c2b000034806a04dc88001408000b5080050b02f301005e0e6acc008002cc1400120b68a0006c08c90b900003880600a2c98005a3fa5a40006289f8800700800ed5024858800863fb78000c052f40000c080327b0125c880040800883a68ae080320a32940066081066d000370800408000430572b8801a0800139080024b08645d0048142c1c0060080933b0001e4801808b97af00001c802a0801c7306bae08010080715d0003c081680800a39121bf080e00820659000110807633dc14001a088186300017080a6080028101d78480c80800347a7adcc859a021f800064654198007223484c005a2f5aa000080801d230029908048440180008208416e3000084802420396400020803d2d008ed0803a52e8040002080103f1b91588022080006b022c5c800808009350088dc80963bfe7800103ce4a8005603fc4c00960339400004,
  0x80035f03163c800408002a501716c802cd683bc004208f0949000020803c0ab379f000008806a080031345b514808c080075720bbc4803a08000a301b258807808092cb00406881220801e8f03187480040942e400621ad218008408004250b78c0862a08006df0077ec8126ba4ea000940876d8005a08017cb072c3c800c5801ac000802887400520800c0b11d858804e174f540014ad8e44006c080337f0006f4803a08e4880014080038b06634080161def5c003c0814b8700012c803208144670000c8802808215230000788026084d03900014c803c01a74c00b808004cf01ddfc800808001af00e07480e808047e1002124800608008db005e088014639460007011cc4000bc067178000a0800a49a71024801417326c00340800b9301e30c801e484c9802100812d2d00256882340359a00300205da000020828d3500052c8124080128f04e60c800e44f1f80060,
  0x9b418000c08064850004808006080142f02ef2c80440480ec0010080006109021c8090080082301bb648024094554031a09eece10000108160196d1001e8026ba0002a080bcb7004eac8076359fa000240568c80062083f16300007c8070095c57100000c808673fef800b40803d1f0407008004035ce80012941ed4000e341008002e080035550f94c804a0801529007438804c0804bbf0004b0817c077a88002208871c00541f4214002c070c54002eabcaf8001e0805ed901b14480600587c4005008089f50040b4802201d38800022fbf34003a0802a25004a4080565835d4004008002ef1958f4801e09aea80096311964000208096ef00197883f618fee400ea0802af10084c8809c3c15b00004085ac430002e880660804e350052bc80ae13d880013e99012c003c08096fd000264802a080259d098b68801a,
  0x3ab144000232e17800461df5ec01d0b261cc009a08012410012d8815e0811173001c048106080008b6ead208014080150b00ee48800c09721d5000020800a0b04540056080280300c32080042538d8005665ed2c0004080009d18e8bc8084cb31cc000808002390603a480100800b8db365bc806048b76c00120880a530000a880d808011c30a0ab88014080007f080052901fab1005a0800f951e66ec80ae049a600570080042d0a8140819e0808b07002a4c80482087bc009431b77400420374e8002602c57c004657f87000140392c8003008111d3001478802a08001070ddd648012081b407000af080280800557168960805a17c60400480800083c744548008033b6c00ee0392d0003602429400129e6a6000360800c912b86cc8030cecbd4003c083620b00011480080850abb00024480ea088e580004134370008418fee80048,
  0x8125150000f4806c3f52cc01360800053036300804880af30000608048b90321cc8062080f7b10009e08088055a70005a9f8bec002c1d70ec0084080249b02074c807601e330010eddcc04030e0974780280100003d080007f0e5219000e089c7c30000ac800a01ec4800500a90ab5000008808a087e98500013480c620c8a8000a0805bc90047048020081dbfd00011c800a062580008023c080000a080004310f5cc800807858400840817b4f0000dc802a0802a650256008058080049d0cd7d080266c8aac002e04180800060800665005514808c02114c002a27953000160309fc002608009c703b518804808001b701e26880a615faa4000808009a900caf48078080f40300220c8016080014b00f4b080306b8e300024165678008abe4f940050080bbf700277c810689086804c40801da5026e408010295fe0007a120eec0010,
  0x4c4f8032e080052f582354802401ca6400060817e8b0001c8801a0269bc00341ca88c0056032a8000180546b0003a8ad19401262ddef000120373ec0212048998027605410c004e081ba7f000140803c0800805089be8800404f2c00092080599f00484480340800b57185f1c801a080009702578080425511c4001008001198cbe3c80b44345a400300809d27007bcc80840800829003e94830208032b30013d8800c63a4f0004204c124003405c544005416b894001e08001bb0475208024080f445000ac8819a0907af1000014810e33e52801a25fd0b40018ab8f34000c0bd0cc00687e3944000cc9a61c00160805c47004f98800605deac000c0800a6702f10c804a080fd2b000130800a080002b13cfd480d20801741092f588050080a757000f68804e0800e0910aa7480520816f13000a98801eb0505c008c,
  0x80a76f0009f4803c18e62c00782781140006080092302e58880460800c89001d7c805aa230d8001408015830035b080b2080cc2b00015c801408076f1000b3c804c161f0401220802b4b005c7880be599454056614dac000120803cc7002a8c800408001a51f998c80804fb6f4000408eaf40012080189d006d98801e08000e902f43c801a080201d0cced880220f00fc006c0802b3f049944801e04f5600002080103d000fbc8046412ef002720808fc900025480529b6928000eccecbc000608000430fd160802a056abc004608010730036008140365c800048051cd0004208010c100c27480360800883020600805ea974cc02ae080654b0011d88252097c1c000a084f519000030802a41eac4000208006f100b2b8803c081a11f000160800a03d0d4007e080074500849080060803dbb00548480322da220006408005030ae3d880186e143801b8,
  0x2361c0024080042d003f8480120216c0006e084e823000214802208d636f000060801a58c934007e0397f000060a6f0400780812a5100035c80280c204c001e0800db7349518800c0800449006990804208089b30001d480020800503dd2138801e09c00b500001480580334740054080f137000234800cb4014400561371d000a00800551035610801e080004312ae6c801e080f8d7000438802a080030100cb0480023ad8a00006080175d00850c804608000536d6a2880b6080012503df2480ac0b973c00180800445003414821608350770001c885a808047e100237880520810dcb0001bc800c0808d3700db84801e521e20001808085ff014b5080c8028ea00042080011b069be48022094b1e30000188036292a1c001a08006b901485880220989e5100002480120e9430000808419b100004080220800e716c0cfc8056080a805000ef0800cd4dfc800be08474d900003c809808084af007f848060,
  0x1cd7c0096083505100034880140aa5000016082c7730000fc816e8cd97801880800fef0069c882ee2f7b3c0180889d5400d0080028d03b154801208039bf00052880780839ffb00007880cc08002e33092408024080078d05d4f88012080c8cf000e948018080011531c0d480300800607374a24802a0300f0002a022464000e119800000a08004eb00309c80023ed6b80022080556301e95480260802c2f0006f88016ac4ae400601581b400121871e800f608026d500bb74804a08016190e95d880360818ead0001ac80060f5c90000a01d58c005a0310f800661f280400660800bcf00bbb08012080560f01f02c80d20800d3d0017e8802a027d1400780810f070001d480140849ec016e3efb600024080079f09b99887b60816f61000364802208222a7000678802408089d10007e0800ca7bcc8002a732a74000808006f105b9dc800c0803db5003a048070,
  0x82cec7000474805aa9830000aa21064c00720c6b18000a0801633008e5c804208039dd0417308078349a4000e008003df01f480800436d99800180802bfd0483a8811a08001150142d4801a3ed6e00022c6c2c40012080281b007938807407ca90003c08004a90344088096080021d2a1ef4800a08bb957000018803e080075506ded4800463ce340018080402105d09c802a081bf1300087080540800af1001a88807e320c1c0078251b7400020829233000058801e021a04002808125470036548560024ae4025808001d308001f301b2550138688594002208011e71d8f6880240800ab52a42c0801809ee50003c0800823023868800e0809ff50017a4807208002a1012ab880240801b7f09fa90801e08297c00340800f250059c4801208008c3005ce8803c080159b0010508020130f10001e08ded09000014807c01de2c00140814c2300012480040819009000aa480060206a00006,
  0x12bf240028080003b1bbebc8002080157f00a160802808638e700027080c60c5274003c306f9c003c0813cbb001a7c803208179000647847b8006e1d74dc002a080268f001bc880580800e711d2428804e08016f700da04812e0818e9b0009b08028080014b0ee200800266a4d400240f67f400ac0800aab479f648246080094d6ad370860619e7bc006c080078b00db3c80321201e800421a57bc000a0808ab50001b0801409ef1b700000880600805c75000ea880060935011000014801ca7a5dc000e087cc19000088800c080050305a5308022020ba400f616cc200008080006d080007108d5310010080007f08004c70529b1000c2eb7380014049ed000780800065070d00803003d0600034292188006234d614007c029c1c00ba637ea8004a0805ba300781c8426080260b0098c8821608002c513cf2480ca080074f001e78801e080008301dd6c8002054c98003a,
  0x9523a003520986c403c00808ba3004dc480140e25640024119b3c00b402f93c00122f1dc000160805441022f1480326a8890001008008bfb824508090c3b1f000b008097d3000190801850536000060812e6b00067c8040118fa4000e08004fd007268800a0805c4b012ef4804a0800d55002d10801e0800f251149748016080eaf5001218801e0800bf530501c800e7ce730009002ef70002a17b1ec00360800ef9002450802ec4173c00bc12caf4003a0800c252fef68800e085e4bd000224802e080033d371a90800c025338000208169fd00136c80420800b65467b70801c1005d80056215bac003608659f900004080b4080075500218882f409c9d005a6080ba2b001acc807208466b1000040807c11aa38000c08000e9c1b150802a080009503854480020849d5d00018880280f5ad80030080055d003378802a08010854532dc80500229c40060,
  0xa790e4004c080177b018e34800817020400240b2dfc0018585f64000a03a698002a08001c921663c8014080161b00f5b48036080011500d990805e0804d330013148074222ee4007c080394d0672cc816808001bb08005bf00a02d0464080059300951481960800a5716bf90801a08037ab0333ac8036080a2430016f08022024834001a2cb228002a0801ca50148ac80660803df30019b8800a7216bc000208286970006a0809408001c911d558805c02230000300530e000ac028f9800301fa988005003f2f8002802c958007a024b9c004e0817c65000a588048a20b08002830d1b801b27f9c7c000605b28800100f8fe800300800851003e88808c0242800010080c22100042080a801de500032080005302c2ac801e080260f0065b0806003d8d0000604111c006c775bd4001608001a5073ce08024080042700fe8880bc,
  0x80a958000401b18000080c42d000100824e75000ab08038044ae000760800c4100a32c801208089f5003ed082dc09267c100001880bc075760024c238cb800480800b2d2fe1a8802a080277307739c80580818efb0008ac8096180001d1f6a58800e081d3b90000c4809a02a888000205e3940034099a140048da94240006080a397001d10803c23d4f8002008041350018b8800a0411fc013e080d8cd0004388068058b9800e40800fa702e8d08024184c880024080b599001480807608001370e8a7c802a0800745a2f84080ba0800a3965780481bc08402a300015c80500209bc00240805efd004f4c8046080277f0a33e0805406265800680274d80070080080f0134e885fc0b12500052081e257001074800809566c0034080eec00120804e37001fb0800208043af000a5480ba055988009a0342b4003c01bd44008c06b19400b4,
  0x8019a902776880081829d8004208053950108f4803c0800061080015d0466fd00040878f590000cc802a08008cb39f120804a080c4550002848102080068501a54882140284a0004a1f1624000408013c308d5c48096080577d0085c88002080832100285480820802b8d02adb0801e8aa4dc006e0811e990031e8801e10ced400a810b30400a006ec6400120801073001068801408002c500b4a080be082ae6f0001a48110080afcf001b648166080403100dbd88356081315d00047c800408026830175a48018080159b00824480060802755000a3880600807ba9000798804e038f4c0038027a94000c03f5d40106080245f0749e880e6d3f8f4008208008411392d8800813a038005408076b5000b5080be0995b7500000c800809f70c0012035b6001269616840010232fbc001e080035901f6f8800c08000434ff02080140801b37002b78802e080113900b814806e584200011e08004b1031044839e,
  0x127564003a18e94000140a16de7000008800a15357c003e0231b8009008002870082b880e20808365000294803008005b32116d48002021ac00034411078004422c090001870dea0003008000b3a9d84081ce0823add00023c80580802e2500d1dc80da080074f079f4080f4082235b0003188096368a24002c0801229021cc4804608004c105ce088060080022d06ba18815c25227000f8080812f000e6080dc08008296e674881740802333112a4080f2080b6a5000374804c43e2ac005c11995c004c085ed0b000144802008001d33f57648070080fdb7000ad4801a03d12000642a3e5800c00801f390ae3a8800808020e30dec28806008057b501424881b4027f600068090c559000010801e024614002205b170000609e25c00140801d3f0060d480a808008dbbb9b2c821c9e352400c40800c111e755480b6084c81d0000a0803a02ec4402300815c1f002aec8142,
  0x2eb6e400660800c2f9aefc0800c0a210801980800b9b598e18804a082ed270000d480220316e0012c1e82f8000c08009eb03d1d080440247a80010a479a8002c08070910008908060080006708003370806f10012081ce01000434805a0813483001358801208002d7088004807c0800a9718e0f480c8a085e4014408177890000a483100ad2d4030e3264b8001808001cf5f933880d810c8f8001008003df074fb8801208361ed00006c80561990b80060080220f001c48801208bdb1b00001c80220800fb5005850802a080010708006b901ffed00965dae9000c8029e60004c0360d800e40618c0002a08000adc4c5fc8008115144001006b8ec0056080207700181080460800ae702c9ac8014025cc4012a04b8b802a20800409006044811e03cb28039808002411cc2e88010080136901c5a8801a0800b5d35f9e480120800dfd003920804cbe7bc8005a02c79c00b0,
  0xb8092c004a6d9c8802080800515007ed8820008975df000038812a080edf5000264800208b750005808010f101df40806c0802135138738802008002f901284880c608000e50800251011fbd013822ad8c01b4326f4c00d408142430035d48030c3040c001030e6f4000608003c7080044f00e971000c061de800422b41e4006e316df801540805f47000270821e9321dc000c0c19741000004800a02aee800a2256d94001808867b900006c80181186bc009266514000a608550e500035480804a0ec4000c09af0c001c14e14c0038080042705eaa4800a08009f500216080660661d4003c09ea0c002a0802f4b0101e880d808000a3080014b0326e900c80802d6501118882320d16dc002c090b5c009c03398c001808003fd006f8c804c0854ca300021c828a08016b50012e88066080149f00d09480460800c25002ca08138125850015247675c0100,
  0xc5a26403d4080aa71000554801e08059f5000830805208011d10012848048380f4c000c0800773159d748044b46124001ed744000034081bc910001988030080066511bd58801a0809e47001594801616dd48007a0ac36c000c2481ec000a36e1a800a40811dad000ad0802a08082250134848058,
]

theorem S0 : RSFrame.seg 52999872000000 52999872999166 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010414104010505505001154551145014455544110555515155554555545110554554155554115545555555555555555154145555515555155555555555555554555555555554555555555555555545515555555555555555555555555555555555555555545555555545555555555555555555555555555555555555555555555555555555555545555555555555555545555555555555555555555555555555555555555515555555555555515545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999871991808 0x0 D0 7613 = true := by decide +kernel

theorem F : RSFrame.finOK 52999872000000 52999873000000 52999872999166 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010414104010505505001154551145014455544110555515155554555545110554554155554115545555555555555555154145555515555155555555555555554555555555554555555555555555545515555555555555555555555555555555555555555545555555545555555555555555555555555555555555555555555555555555555555545555555555555555545555555555555555555555555555555555555555515555555555555515545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999872 * 1000000 ≤ n → n < 52999873 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999872000000 52999871991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999872 <= b) (hhi : b < 52999873) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999872 52999873 RSData.cov b hb hlo hhi
