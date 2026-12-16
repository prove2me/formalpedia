-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999846
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:15.874291+00:00
-- url     : https://prove2.me/submissions/675551cf-6e95-432d-978f-3f9550dc1d0c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999846. Every even n in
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
  0x800737b1603c8090080e01d007cbc802c093e5c00420800107121408802a029be4005801ca1c00061efb58005a08008dd03992480140804c550004fc8024932d1c00b2080079f001e308014084795d0001e8800c4c35b000a80a9ca00124030c7803ba0e172c038c08009711cea548046080bd350001808074c46b880018080d4f9002f68800c08009591f1770804c0802011124698801227714c00180813199002ab48042080032b004da0807a764cec001c08000b5080038b03dd7d006e08013d502e628800408010bb05bf5080385f9720007eabd45400040801ddb00311480b6080026508003b9006ef1005aa8fdcc002a081251d000518801c0818b650002d0802c01f858002e0800c251b81cc802c04cf9c001e080bf6b000718800a08005d553508c804405cc540066080009d01e1008018080151f002c30800408000ad030f788030080017508001fd08fef9006608034e10010bc80260800a854c9910962c,
  0x80101f3222d4800a08013f300121880500513b8002aa6d254000c4136cc00460904e0007a044224008808005f3ab516c80323a3978003408002597f4970806c11f14801a6082d19100029c831c0801e011689cc851e65283800160802ba905d804800808015c50023cc800c5021fc001e15ca480016040ddc001e0800b5704d1008012080481900102c800808842c002e185fd000080816bcd002f20803008002a541c800802a0800b23004ba480646a2954002618ee58001e08003011eab2c8040081395d0016d48032080cb3b001028802ec2a11400c80800df30327bc814803a1f4002abc4378003e0801a1716245480247143ac0322082f7df0001e0808c0800e171439a88154080273700276080661dd54c006c0802c3900c33c80c208008efd901d88198080d62d0016888052080103d00243c802c167044007008253c002c0800af30217c48028,
  0x8ad2510000b480300801e2f004be4811c080629b00028480604bddbc00049c88140146080241703ef18802a02aecc000a528d2000264aebf400400801b05006ec481b878d2bc000c63d25c0012080080500c9e880f00811bdf00068882bc08003b9019470817408e8e3d0000188240280000580b7e8c06804a228001e086a5bf00002c800a0800443012bb880320800cb9442fac807e080134901d03880302ed31800160804273000b0480b608028f70011b08034084950d0002e880140cc020001c080040904144880080800ffb0186c880be080243d027aec80e603c41000d2ba4ec4009a74fb38006247ca940138084617b0001848148080a0f300018c80ba08002a1016e0080cc080310900463880146b9440006008008a524e380800a08e46b30000548050080259300151480a008000bf05ddbc80500800a7b45e0ec802a0806efb006518801608012b90f24e4804e080018d0096f080360800949004134802c,
  0x3393800280919f4d00001880560807f79016dbc802210108800a20800295018f2482e40800641072c04805a080032bc3e3f8803408000b501c4a0801e080009704ecfc800209a7b27000020803a9aff5c0024081673500017480a2b93160003e0c12c630000048046bb7148003208cdaa7000034802e0801a8906316880f002344800a208022910de60c81340800577523ef480880801af300543c810818687c002a169248011c0800595d385e080dc08000b5048798800e8ff86c005e0800a9f1edd708048080863f002880815e01daa4017a08003fd00b3308048048f40003a080026bc96a74800218078800101001580018080ff490003a8801208002f9027bc4800808299e900071c80c608215cb0007d881c80b1148b00000881c8080040f019898813608044d7000a1480de0802f8300a2f0814c02fba8006c180001735ab0080102336a0001e08001b141a6e4806602c5380036093f62100000c809c,
  0x80083f01d2b880480803fcd00cad880b4081e000030080038b1bd5a080040816d8d00037880083991d8006c08013ed0081b0800408050ef002958801208c8125000024805a0e859000e608064c10002cc831c08001190106d480060c7a40004217e044004a1deca8004008010850713e880a408cc60000a08017f3027bac80849ad6940012055860029c02cc18001c09ed30000608005f3016ac4802c28322c009016be8c00640801da501119c8078a7cf940020710cfc01aa4bb4a0023e08000bf02ed04803c0340ec001436fa1c004e24cc38014ac61d840034659fac001808003a9401ebc8078080581500063c80de9d2330002003b750001c080991f0005288020082028100045880282f4228001408069e5005fe08048037ab000a008030ef00837082841f5cf800880b52a8026c080013300e72080cc,
  0x8003f10239b480ca1bece80152080e6b7000134809a029820001e081949f0001ec808c1ae2d401b608198bf000820828e2cbdcc0010ae7284008008013af000e2c802a08006cd007490804e08007792edd7480ae080d1d50007b881184fb5580098022d7800880800e9b2b83d88018080074b0bdb888006022164003c0816d53000744805a08015d7003c00802a19be1c00240809b1d0009fc800c080045d01926c805a05f3e801700801c99003c9880280800a13791868800207e7fc0054cac96c00a60384f0006e080218500823c80040850d17000054800608001372d9d80806e1dc89c000a115ad003ba080063d00d4ac80180805f5d003b34806e11b810004202b96401120820e970001f8828e080018d00b60481fa080f04300102880240800fad0f13f080423da4dc001e233890003470f848000c0800ffd02673080320803df3002e6c80b40801b310009dc8006,
  0x142a000520080012506dec0808008039dd00824080040800fbb002d188014249950002a147fc40030041b1c003a0800eed000f78803e0892695000044800c05733400e40818b2900032c8034095784005608008bf030728803c080756b002f8080700801a690083a0801208063c1016a1c800c03e8a40048792a2c0030040e2400081011d4007c1c61340030041cc40024080061100312c8054b17c140014080276b04819c80482e7efc00220245a0001e01ed44005a9e0fd000060800f430bb7f4812204c2e0017a08049ab0173fc825608038cf0012c082349e6b9800440801a510008f081d2080134f00672c8182080125f000ef880060803cc7007ae480040dfc5c0030080062f016f74801e08bd280002080022d08004eb00f7fd005e0878083000048800c033ea00050080110500988080300a2860009a099955300000c809808004fd03a6948018,
  0x81e67f000ee880123ca0140002080ff8b0008b08328080004f4b5dc081220800bc30ab98c805e612b40004a18674c0048080040f179f6c80a0080014b0d8e64820c0802ea507ff54805408022850007f4801008000614a5c44803c0801b5500090c808a040b9000c00800e8709fcf0801e182ab400560300e8008e3c1a3400f872ea34008a0e3518001e6c062c0052080139d063d08800208006d9978784802a0813c91000130803608325010002cc800608005a701b3988072080071f069094815a0809a4b0007e0845683bc140032c14f90009c08004bd5713b8800a0800b2d0198fc803e579a48001c08016090098d08002080131932453c802a07aa2800065066e4001e84e270001c0801b47002bc880aa0801c4f001d6c80540800119013c348096027eb0003c080051b00c358802a0802831002824804c080074500fc6c802a080051103e9588030048dc80062088bc67000034805a,
  0x802683000a0880d808003e50535088038080010f02bb888040b35b4800cc76daf0014a0876a9900014480a42214a400a604f3380020b3d00801fe7a2d44010c74a56400061313880060083053b0004388020080051705ad8880580640c80030171918000c080067f10c3e0801e08010a3001eb480320800c89037f00806c0e4128007e0984ec009a1b589800e0080040903f05880ee1666740068081328300014c81f00bf1e4005a08083ff00d1888054082f28b00081081b2080045d0082cc81e4dcdde40134093ddc004820f0d4006a08002c500e5088006082b0bd000144803c08001f3ba66cc8080080010d00dcf4805a080064198a160806c08135cd00011880b230aa0400205a213400720802d43000ec080b40808e7f00209880040800ed505db708024080411101057880120808ad1004854803208000c70b818080100801b6b002820803c08021af05ce388018,
  0x80a2b30001f88216080862f0018cc816e01b870002405f898006812d4a8004e080474d001094800c10cf040042ad26400022080b07b005bbc800e080652f01ff60802808000c7043110800e08004810a45fc8012080006b0d2af080840800209080029502bf89000c082fa83000650808808001510a6860800e080042d92b5f4841a08ad300006080092f0067fc8094080018d33b43c801853f60401880809ea1001fe4800a0803d3f012a68802403b10000d40e64c8004e095e6230000148058080033d2fb91480c8080003d10000970432bd001623019002ba0801727009aac8088081bbb700017480063618c00014038798001c080008b0626a0802a031e0c0050080281300f58c80720801f39001bb8803a1092cc01221c79300192019e1c002202cb98001e08680f900006c8014362b0c0006540e08005808011f5108228803c11f130000611802c00020801edd01f540801c,
  0x801567351f8080a83b303000b208b4e890000848066080026b01d100800c0806e77010668802408089b90015608006227484002c0d0ab4000c08035b700571c801c0add24001e5aec10037e08016bd001674804814a78c03d2086cd330001808038a551b0000c0801c4b00caa8802a0ea6bc00ac08009f70024e4804a1248e80024375650001008000970973b08086c4d644001e0661b8000a0800dd560b64c800801e034000c238b9400400a884c0060622b8400240803bad017f34802c08006fd00578c80542af7ac007803babc000c04accc002a65df58003c39f4d0001c08005e70d7b68800808000e3115d08801608000c53c3174803e0801ab91fe08080c608076690042a480400208d4003225ead0002e0800e5d049d7c800e12d948001808000e908001fd010aa900903c6938001e080059900679c8076043da00144,
  0x80007f346908804817a67800265e5844004e035cb00004080e0b9002478808409b1c000ce01e154019e082fc9900006880180c3838001608071d1001194802608010f1002b40802a05e09c002208023530016688074080010d04b1408064841cc8000c080792b000360800208029bf0005e4802408a18af0000dc80a20648d000ac75cd3800060803b53004e0c802a3c8d7800f808018370046288046080075100ecf48008082edd10002fc80460800a63002280800e4e8a7401fe087f1c9000128802857670801040800aabcb08708070745bf000780800b3f1db2c08158080413f009d70831c7697b801b81cb148000608026050215fc8016568b90000608012310640d48002bff360007808003770dcff080d04eed90001832c160005c3574580088080045d0341e8800e356924004c08005d1009e34800e081eb7d00053880820801b59000e7c8062,
  0x4ed500042080635f01b4448038026a440004080074f02172c8020c29354001e0800581607d1880ca08027c1007adc8062080505303ca00824c0804219054098821c3a05d0007008267790000f0804a0366ac01d2080a7bf004b78802c7604c000540847a8000421c1b00006080026909318c802a048d5000660801d950265a48032080098900278080640803f910013c88008080005908001370c311900222ee354003c0800abd0ca8cc81a4022df40032080040700df40801c08039ef0284e8803849ca38001e080232702c1ac81560804f870064f080e87ee160001a081a7f10006348048080074b012b9c80161b83d0007805a900000c084782d0004688054080035504ddc0811008001e70ec4a0803a03345c02c60abb200264596fc8008a0800377101d44802208001af00ae00801208009e3582e4c804e20cac0004a080539f02a43c804e080db91007c1080580800cb3009960800c,
  0x80170f1a1024806e0257000298080258d03b0d080aa048154018608022e100ae70800425b9780024080136d26c520803c02dee8008408080db0001e0806c0803611011958801401b52000365a6904003403e55c002408000df16c1dc808c08001fd3d313c80229da688000847b0780034087308b000030801410fa9800120c2084006c0269e400b82f331c0224ce69b400460800c11004338836e0800b6f006a04805810000c530a17c83720800be1006798800802c8e8004608003350ed8ac80660800d8b00159080261883d4000c080201100cbd4801e02c6f0002a080207d0018d4803a080161b058ea880021ea9cc0016080548f000558802c081ae03000380800c083b1a30004d880a8080eb090010e8802e080a4ad00462c807e08000e901b6c0808a080026501491c813a06159800580804ded0004388080080023300e36880d808002cf04aed8816c080205f004e008018,
  0x8000d303442c800a0800bb70ee2f081027055c4039e08022bd046fd080241e23c8001e02722c00820800f67004128824e069f8c001608003e51413c0803e094ba400601159cc005e04f72800300801e2501a1d88102022ca4000209bea0001c080018508002b301ef790018080038b009d9880300cf58800c6080002908000a7096a8d00b636a3a000240818b930007488060080b0cb004fe8803c2ea8a0004204b5b4010ecf440002500800683434a6083260800ae58e2cbc8060b997440078081fd770000bc80420e93e00076d0641c00cc0800551017904809c1c109400aa080024b0114d0805a7e992c004208016e52233588006080033536ec8c801c07dfc40024d98ccc001473413400220800eed036ae08048080156502b89080868a85e400109ce334002a092779300003080a20802b3f019b3c803802a8140334080015d7c815c80cc,
  0x1c69a8008a042b5c001624bdd80050080138b002ba8801c08004cd005bb080440800529003368803c0bdf10002208000a724957c80860bd3e000520800059080032914418d004a0811f6f0000f8805a037a0c007e66e1080078951a78001213c03c00160809275001518806e080a41d0015a480ee08000890252c08024080893900022882100a996803260ecf0c00420800c4198dc28800608145bd00152c80521bd4e8003e18a2d400360800bf504b790800a080089f111b7c807a04341800045374e0003c08032ad008e388030080051b08005db0088f9003802363800d80800c9d001f2884560ce84a9000004801c48803400267a54180004094964500003080360846c4f0001bc8006aaba880008100001ddd56e88046082808d00042c801e02142000b45a7c0800a8034e18003008002090800241039d090002cab3040022080041b04f080808c0894bd90000588042,
  0x800db7726578800a18845400127f53600036c16fa4000c4addbc003c1646f400ce0804e3d005b18801e097cac0022c122280026523234002e05616000421d45c4028408003a12b5c3480520800427062d9082421cf15c002808063770036e4814cad01ec019c080110b002e8c800c69153c00265db0480012bd6c9400900969140012089095f000080800648e03c004235e1b0015c17f3a800e20810cd300015c803602da08002608000e3a4aa4c811201b318026c08003a946d440804c08002c5023b68800e2c7ba4002491102c00340801f750567b4801e08016f9038be0801a0dcbd4000a068028001401ff10001072f9f003d208044a1020c9480740801a3f00505c82503fa67400a8126cb400a20800595007350801eadb614003c068fc4000210fc580048,
  0x80043f23f53880380800727001fb880222eb6240018080179b003a7480902dc7bc0074080512501186c802e089a60001803da10002a3664ec0084025b3c005c34730c00ba0800e2f12b1288030112118025e282f0400be080002f1a427081fa080022d080038b00af6501d408fdd402281b14e400360832580058081a64d000fa880060802881000fe480020c140800b84d6838001228434c003c0fe8d4004207efa8000c514f50006c0801ab10011b8800c02bb600044080fdc9000688801008002e30204d880320803c29000c34808232e05000ce080305b03f4e481200483c4023402e54c01ba0807b4f002da8801e0802333010584801a0dc118003a10000c104db44800c3457ec0054d50594014a08179bf000de080321fc45c005e0800dab0a27808122080357d022b7c80be080139d197dc080c201afbc0012,
  0x70060c00283df1940050093e2c000c5cfbb402bc080138100eab4800604e438000e083aa4500023c801018c8940060081845100093c804a033fe8000466b5e0006001e2a0002008797ab0000a0808208004b10099fc802a0809f7d0004f8802474370000f60800119614bec85360806b41000958807e080496900329c80040802bf9006d1480380800f2900a4cc801208386810000b0802a6ba934005e370e00005464d538001a0801271042ac4807c0bcacc016a08009c70524a88114020990002204f08c003c4474bc001851038400aa0800aed01f610806a0801b2f1191b4802c0842ef30000c4816c0807a690002f480c0086870d000084804208156a70019c8802a5a2a84008a08045e301c980802a0200f403a402ca44001c08038c5020c1c806e02a6b00048624d40027c080202900bab880280800445012c7880e05e19f80028,
  0x80006703708c8036039000002403d8d800aa0807a9300071c803a0800f4d0e6a90800c0802dc5011058802a7edb84000235288000100801b3100492080b6084dfc900003480dc042d5c03c2881998031202ef7c00528e6b90001e06c2040048080008b03b49c80420807f130023a0800236f124002a0e28f800a857554800060806e1500d8d4805401ae24001c100000db34d2c808642f100003a0800c890079bc80a8d5986400260f26b000b8080169f00558080440801e2f000a28801ebebd24005208015250dd538807e0fa644001808011c5003324802408107db000e1c80f008009490030548002dda2c000460800de7004fec80260800515556148864e06d51c006008023d500ce3c8004048f0c00b40800b3f0d5054803e08001b70809e080761c809c001a02a38000700b54a0001e080085d095394801e06b5080032,
  0x873ad40020080ea190002548010062b8c00f238fae0008e09b214003206eae00046080151103f5f480300800305005c1c800e1fd6f80006089a1c0018080044319c1e48046355dd00044633068008488d900004c080045500ebc8809e143f2c0010a0eaa4004a05ac9800cc10b0a000100276c000c07f6d40000e03b3740078040ff4004e080083f00ef1880300800083080042d03419900acc3d620010a783bd4061808e7140054c25c2400160800e5d1357c880300801d5d000eb880660da0c4000e080006d034d80800401d83800667543d40006080f5030005a0808a0809fa3000864800e08072250006508010080587b000450804208000c104f56c8062b70f680070080080f003198804e9ff15c001408029110b2ef48028080033d080085300621d001a0db460002408068110221188006bf561c0190,
  0x8028bb001edc804884cfac001e08028ed014008801208c69f700001480160c80b8001a7bf36400840207ec000a9b2ff8032a5c9f7c031a01f1f0002473d908000437fbc000260801615000b0c800646847800540800805003f40804208000610286c4801e080d42f000d008054194008007e0e0c9c01680800ab504c9c4801e08043bd03f410808823ae40003608008ad08a51c800e088c0ef000128806a4203cc00360801aad007e788012080202d00cbac804a0800115080013d02d041000a21b6940006088860001e0802543000ec4802a08009f538da508020083ac01000290805e01d2ec002a08020ab0120c080f803de70002e0801607272dcc80560802e190005c880721596bc000a5fbc500072080010d06d02c8240080102b002ed48666082f1df00012080260801aab000c94803c0800883003e44800c16949c006004e164005a080101f24f8308016,
  0xfce88002408009a902bc20801808004cf0281d08014374548000a3f0234000c0804c15001be4803c08000c508001df015fcd0030065f4c01260801ee300f408801e02c81400240816e070001ec80ba25be4000ae1fffbc002c2fbb1c007605802000f8080e545000130834e081201d000c64809c0800cf1834604803c68bfdc000a080078d01df1080200834c370001f0806c0800d690042b8805809b1847000018800606fbac00560801c730014508046086a2b300003c800c41cfdc01c2080023308002650684a9001408007f7af9d00807838d4900292145bcc014008064ab0077248022229c38005408237e5001380800c8798580080142ef800280802d7100d938811c0e492001b4080601101dfe8822208001cf0127748012080006d08af9080080801b41000a00809426aac8003611622c0066080002f08008bf04d9a1001a0c673c005a080035575d7088040047208001a,
  0x80206902ceb080120f405c003c317e74003003762c003e08078250007e88060577b6804f00800f312255b8833208042c5001aa4809608000e308005a7016b99002203480c002c05effc008e331170001e2f56d4000c0801bc500663c804408014e3001784805401d12c007e081216d003f70803a080044300c264801a08096d30002d8801c0830acd00015080200808a2300caf0801c080277f00079880440800239007df0800a05cea4004a08038330014088010080179b078e88800c1107f000240805873000948809c8511300014080708d000ec885106431d8048008003b900e00880c006d348001c08734ed0000908044051e78003408214d30000c0801a08b2440018c234bc002e0800cbb2d1b00802a080384b002184801ede0b7000120801aff00bfac802a08001cd13e4f8800e08061b500100c80100800e9b01ece4806208007d34cadb88010360528000608034690731048012,
  0xa7d1405c81bb55c0032093b480048252f2800104d10d80048080014b0c226880200f1028000a18f4a4004826deac003801b044001c0de99c00422306580018080f521003888804a04c9540010033e1c003645505800380779680046080016f09b394800c175b9c003c16b624005c0cb8495000004803408018710009b480147a70dc009031c26400820cca20008c05db08002a04e76400040800bdd00999c803810f6e4012a081b4f10000a8840a08004c1045854835889b61400205d11140048169e4c0042041c9000040800d010094c88044080015b0b09008022033d5c0032c7d708006a08002b301278c801e023118005408007619230a08056080f3fb003ebc800a0800c77001c208032080156b092f2c80220811261000228802c0801f39022d60803c082cd3b0009f8804c,
  0x80770500038c816c0800d81007df48272072878000c0801997003b608028028f50002008007cf004750800a0807b1d001494801e0800043080035f0811810024080177b02ba58802a05ee84003e9b80d8002a0bcac400100807b77008ebc800c3f665400a246b828000608196ab00021c8002064418004c08021b502b9b0806861532000528f30c400ce08001b708001f305aaa10172d4457c008cc69ae4015608000fb01977881920395fc006008009c7004bdc801242d070015408004c7080055100a09901400bc01801080dc0d8008808004e1145c688074080033b00a400801c01f578004e080263b013c2c800e0809167011810802e130a4c002a0cf360004801e7b000500874f0007e0805e21003fd480400800a6f0018e480547bd5fc000c0805f63004074802608006fd00ba9880106b5998001e474a74000608003f13d4640813a08ea9c0330,
  0x800be1013ca4800e08001a50192b8800a0808df500299482360800869008bd8823845e6b800540ff420001e70b42c004e301e48000e0803e65017eac8022080004f0846a8803602b884001e080135d28590080200f4cc0005e0e4054001a08005ad0186d080580804eaf0046e080981a93f0001e080026900d484807208019ed005350801e0800a7b37f8148016317b08015e02597c01560801183020f008106080035f0840cc823a9325800120080575f0006c0801e203ebc000c2b022400181eb58c00fe08884001840801549019578812608002d7ce04cc80c68a0c6000200806079007ba080060800223013f4c8018a8656c002208002592d19e0800208032b70010f48012d34fa800062dc80c000406cabc001e080e537001d58802a01c3a4000ed04a9802400304580102027a940228080062b007b5c809a080003b239eb080fe,
  0x8000c5080025702f4b90004080031d542d00803008001f3016fe0803cce9358000c0800e35746310803613e66c0002180000b626ba08096080098900184c802a0ace2001363fb34c0032217fd000300804025003e30831608004bd06093c80b693485800460801945090324801a34b14800becbfc940024075cfc0050080187f000914801e7b43b800043c99f000c220b8dc001009ff93100000c82c008007131d461480e461e25c005e08045310003788072080051100503480369138d8007a0735d401bc73af6c035e080052f7ba110802a0934d4002601e5500012081f3630000ac800408000c504353c801e0800bdd0533588044080037706f0408004d1be78005011ee08000605afdc008208039a700304880c6080aceb000edc800208001198ee8d8823a08382310001f480d608005291776a88194080074f05ca50800406b5c8003c08019ab001a70804e,
  0x14bc2c00180815f3d0000cc801408010033050b4805496794c04bc2fd1e403420839a870001a0800c022948003a319d9400a20805cbd002df080c0019e3000480857af10000c080380cd19000360800fd302c374805802b6a40012020a300014096c5800d60800265599d84800e065020000416a86800020800409061924802e080d94f0017e8801e080010fcdaf6480309b8bfc0042080576100a368803007f4e80012080075154eb74804a080007f080008307f88100dc08001b700fa98806845ae5800049810f0000c0d2d6800ea080052f00a3bc808c08023090015c481320800c111df318833c080ecf50004d081e608003130c0f5c80f4080013922debc80c80811d6500106c805207897800260803263000b0c80580800d87002094806e01d0b00040080009d04e21080420800c9d2dcc9c8050aa0cbc00166f588000241db968000c437e20008c,
  0x2c9acc00386bc3ec00240801723002bac801639d998003808000d318ce188060080221b0019a8803a0800e9b08384480022771c0007c0802db3000b288060081acb70005b8805a08030cb01b444806c087c23d00005480027b9cc8002e1144140036080098500729080fe0bb21450000048138080024b03cc4480160906ccd000048800c08000897d3b8080329f457c002e08003ad02274080180804aed001bf08042079284002a0800139080079d00d0c9000c080a247000360804e0803f3700081c80480e33f400c8082416300031c81da0451d001a41fd888013011a76800020822f9d00021480540800bf512877c814e0801aff00b94080320837a6b0000ac80340c5214007e6ffd38003c08003e5111c00803208004550d064c81843864e40002080064d3504d0801c0800f670023e8803612b0ac00627d9d08003c08000250800805083631000a044fac0030080023308003f5006bc501380801ce10008ac8018,
  0xb12ec002226b9380024080119b006ae0800e080078b6e9adc807c0800a570016748078040d0400b013d64400424193f8014e248d84006805a184000654bcc0000a0801145000e7c801808001191d3d6c800cade65c0036080319900a638801208004a90181bc806008000df03a6d48036080102103af68801a01c7e4009a08005570483c0800206c634007e03cdc0000408037df00f0a885580806e7b000cd88332d4e4b4005e33b298006e086d5c700004c8022080e74900013880320800f0700361c8066080090702fd28801608000e90a257c802408003a91583dc800e081087d0038088076080066517e65c800208044bd0117b88010080067fa987c88002118ab400120f6350007008070330004b0800e01cfb4000472e1b4001402ff3c00100bd2c4007208002ab00e2208090080173305d180819a08021c104b6bc8454080040966c984804a01d4b00022,
  0x37da24028a0801c55074c80800408393670000d8801a0b9624000c323fd40028080bdd10062ac80120fb4d80018080034708003d7007fc900480801c4f0022f8808c0871cfb00002080b48ac27800820800167a4a0b482420802653000b5082c40800751006bf880400800265b58e28803c08221590001b0802c855bc8004c0800f07058f80801801bcf0003e4a6bf40018695fcc041e049ba8003c0800f0b002f70801e0801d2101065c80660dd65800268a97b4003c08033f10006d48066151eb8002808007f71d9598802a0800f0d24d8848038030c94007e52d91800461627bc001808002c5009e7c80c808153d10007dc801008003350a2924809008cbd4005c08011a7038af4806c54556c002a0800f7f03ed28800a0802e01061f4481044b1c8401fe268f4000b20545f4001adb80380010238638000e088dbc002802703c0038,
  0x800f25181fe0801a1074ac0024144934001e0800dd3032848802201a19c001205d9c000240c6fa8000c083f7cf0001e0802a08022e10842ac800c08005f30058448012542c10003009beb00050084b37d00037081a80337800014080252701e3c88024074db0030408082f10036488488080d825003508800a065f64001a03c9d0002243947c005a1af6e8002a08008bf013c5c801a0259900066080317f002714800c08006850dc28c800411d0cc0014040cdc0040080675b004c8c80060801867000db080785eafa000320801871005224801008003c706816c82f608006230045d0814a080f6c0010080179f0810e4800c0802b5506561c800e35e2c8004c0806139000e108030022b900090185e5000200801c1300215081660a4785f00000c803012ddc40050077efc00a808027950025848010080394d0042b4801e8515980072,
  0x8006a10801ec80540af9e400f408ca2d7000024811c080be40012080010d00db38800a169c5c002a0800a8100b9d0803205b634002e6119700020677f500034180000b621228803c0805e39005bb08050080008b01fa3082f8080112d280a4080f8080025706e0f0805208001af08001c1010d95006e046ed000940864a710000788008084db8b000058806a0803a15001674800e080187f001198804c4ab0b0007402a148003a36786c0006080008908000bf138ac900740802a1d00a640800a08055b70021fc83320830527000058807c0807d3b00f030801e01eb640048080042702abc480140800b3f1bc92c800635e2100048080e4eb001940806408004b1080074b005f8900206eaff8004c0819e91000960809e0803e2300137c805a33f7300064080055700979882fa081610b00047481700806ac10005d4807ea31f08000608005930210ac80520801cf90a0698806e1c742c01fe59483002fa02f474005e,
  0x81c58b000090804e083c5b700005480020827bbf0008f080be0800773a61394801e0813bdf000108810208013eb1309ec801a1c4140008e08003f540626c802611a028005208235c00140800b51002e04840808003c72551cc820a080232900e31880f408000b508001a5273c01002c0550b800100800e6b0059e880060b8914009e03f9400084b4fd18005808001073b8a2880260801c8b136b2c8036297a90005e16f05c002c9019cc009408001af33ffcc801419913c0030296054005e5936d0002a08009a990ec1c80d208033a30022c8810203a98c048027618c021001a46c005c080c5db0009f480040808fe100b67c8002037cd0004613ec3c00140800529005b0480a2081a2eb001ad88006702c44001608111350030c080140808563000488801c080031d0127e08068ac4230000c080179f058418801e451e14004e0806d27000d60800c107b280042,
  0x8021e9000980807808002a10448d0802e08000ef4e5a8480360800f7f0c2fb8801a084e55300008c80d20803ea102c290804608020c3000834819a06469000700800cf100ca50866e06929c001e0411e8000413419000147274680016080169f015c9c800604b4b0004a0805189007ec4809ca73ec400be181a2800f0080022336ac68800c08000c5080048b01bb11009e080018505ec7c8012080780701ab90800a2339dc001808004cfa4037c801284361800306b257800325e060c001e080010133cb98800408009c7004d40800808005fb006b30800a1e6fcc002646a030009a94d9ac00b442207c00082aaea40064080012508001c917bb3d0134092e2fd00001c80b4080e3e100095c8610080044f03ab9c803c3b289c001895efec00120801bef164820803808ecc3f000070800601a63c004208004073a5020801c8c9c58001eac391400fe3201d00070,
  0x8185530001bc808c080860f0066ac80c60808b570023008274080004f08001018d7ff9014603b144033a080003dd4230880321d55c402140802d3b00e1cc80123cd188006e08010030a2364800c0800ab5007564803cd0f45c001033393c000c4986e4001208024190024608024080094300292880748e03f0000c0800cf7011678801e23bdd400600800b2900919480fc68653c00520804b0d034740804e0a01f40020080036d2f3b6c811a0800e952760d0808a08017e10013348082a61088002608c9115000064803008006b901867c806609182002ee080035b0341fc859a082918b0000b08006080079f0900ec802a0921661000010807e08456d100004480223fd6500048080011b060420801808023c500ec108042031824000e080d32b000130800408020b900082880481178b800301f8648003c65ca60003e020984002e080026509ac68802a081e9c7000a5c80660800bf5346cf88014,
  0x8002334b222080b6090550500002c803a080076105a30080383bdeb0005a080a1fb002084801e2c3b6001a40806ebf0003b8814e200604000608004811d4c308068020320006a087887d0000248086354100001601d64c001808009ef3ca644801a08003ad037cf080f408011ab0318488014083316900022080d60b33c40012080046300a5f080680800d3d00824080108404e0002c080aa8300119880280802285006af880680b4218003408002d7007bc080fc0812efb002448802408010730f4f808306033dd4028a080534502b8a0800c08458110000f8806c085d7310000708034d4d4f8008010d728024c0bbc1000463981cc002008009ad005eac801e08007553f4ce8800a098994006208000e901dab0801c0800fad3567a8801e08003f103b82c80900d683c00620800e21014ac8800c01f460001008001af0129008006da4984005a08000e30800151227dc100320803f7d000a6c801c,
  0x490f80056075974004c9ab0cc027e08007cd013838802a080e3c50026e480243bbb040028521f34000c16494c0024080015d08006fd0117b5001808068d1000aec807a08013f900e6d880040807c8b000c908018054ae0002608387f100006480fa0800089022920804e086c39b00006c806808019db01d194801e0801f39002438821c080005905800083ee0236640014022b04002e059160000e0800923009eb4811a30ba10009608068390191548016080010d10a418807e03684c002a08012cd000d98800c08023dd0a8270800c2fa3a800180854d930000d8804808004eb007ff8801e01bef400540800bb9a0740c806e08494a1000038800a0815d730001d4801eb237b8007402c9c00460080011b9c360080020a2ee4000a080b8270001f880b40800d2d7d1a80803c080038f00844880660824e7b00026480e6080092b1817f0804008000bf01bc3080920810ae9001aec803a03dcf8003c,
  0x806073003e7480de08efcc3000010802e08002a505265c80cc0968cc700000c80420800e270c3618800808001610a97d8800a0a3614007a0819d17000dc0806601efc4008e2a5bf8000e080a56d0080cc80240801b2f002d5c804208001670c7c9080524d39dc003c04389c004e08070e500886880781c1808002a05787c00c00da75400e0080fd31000394861e2cd9f800220e58fc0092080004f080016f03461100760800ce3035364804406d0240192080047f005698801c2682c0001e080da9f0004ec800e7a80a8005a268d44001c113a0c000c0800821002154801e08006ad35494880307b5358007e0805585000504801a080094d004e288042333d94002808018430576fc800c0804e2b038cc4803208d09bb000058800a3754a40012080094900a9b0805a15d34400480d353c002408001af03531c81fa058f3001180800f590224a0804208002c508004bd005515002a,
  0x80132d0068948038022dbc00182cb9dc004011aeac00062f86080012b7c1bc00080813649002e7c80460251e8000e186c34000a0803d19000d08809029185801d00814cc90009e881fc080094d04f380803c5a28c800e008075f5002d9882260d6c74001808095ad009c9c801e0930f00002080062b08a41c80281a5b6c000c08000a308000c1060565002608008e9017f48805a0819e6700024482080a7a6c023a0800bc30328208008028430000a08006231da5348006080019945f4508026080035f00db04800c0266cc0108080a55b0017e482c2080315d038358801aa45a74039002f564002a08043e7005170800a0800c9d0fd16480740808a19001504803a08016d90035a080060804ffd007b248054029f94009208083290015c880240800edb008fc08012cb098c000c080050318bd5c805e01b2280014a2d2e000600800e71001ea080180a6ed1d0000108012,
  0x820e48007e084ec4011c080374507fb2c80709b6d9c0090080002907ff8c8032103bd0003a08a0e4002608007b500ebf08072395674002e02e7700104a548f8001e0800599017c1486ba0815001000428800c08009c700db20804e16121c004c7313dc000c080007f01c5848012080095903b4f0801808131c500030081109b65600024074a68007008018df02d2b880140addd0002a086f3eb000044807c08022e50055a480020800aab02f44080340801247013758807e07f584001e1c6f20000608026cb04745480ba08000fb043620803e08001a50a60ac802e080008b080035b029329005c117970013608003fd00657c830e08009050fbaf8805208003c7058c44800608012d1006108800804b3b8006a0803d7b001f8c83b6d4c55801680807a050051988012081f963000464804c08022870e958c80200800907003a8480520800ab5121ba8800835f7c8000a0800fad0047f48090,
  0x80020b59414480566a102000180801525008a5080640801421005a1880ba080078b00c9fc8276022f08006e1f1efc0006bc7fa0001c0804c93022b48800e08c2ac007e39eb9000160877aa70001a480500800265b179fc802208001d3b20140804e080b2f9001d7c801e5f0478003c0930d290000308032080166f003d9c802a09ec4cd000008800adc536c00121093800002080136d092bfc801003e724002c0800a6101f0fc800a0893df7000090800e07fdfc006609764b3000028801e08032590004c480301014ec009cd5cd24039c08031a902702c80a008009c7001764800e080042d828320806a020394022a08006170033388282074d64004c08000bf080026b070315001e637fe0001e080214114ae4c80480800e17012834803208308f5000130801c080a60d008958802621ab1c000a0800a49103488806e03b4640022247998005a08002e725b81c80061899480078,
  0x80d3fd0005e88042080075508dccc8002080259d0c8500804005838000908782e0000610941c000e789338008e080b041003264803e08010f1012320802a080312d00cf5c801e08eb5b500001080120800a8b00212c8012080044f6737488054030260001c1a0b98014c22309000540800e950b672885ca488b540022080238f000f90821208040250044b480363db4c000100801b5908f9a080600800af3b162a080486a1610005c4bc27800ae2c3cd4001003891c001408001190341b4801025e84c002a0800067207c00802a491c94007207abc8000e3cb88400885ae94c002a2d4038002c08003972bf4f0800629695400702cbcd4001a080855d0003d080426ecc54005aa07228004003fdc8009608276fb0000e4803804a2840004080aed10015fc80181d151c00660801a7b030ee8801e08778c90000848018,
  0x8b291500003c800c105b6400a86adb8c0048080010d039c6c815608001330260b8803c080c7f90045908014720ed800182bb928001608010f302a15c803e080353303deb0804808023d500ae80806c080061f03e7e8801c0804e67010d1080200801c2b01a0b0801008004490065d0847409663cd0000188420044ec8000808022e5032c18802a0801f97016564801c080040797c3d48008080246705c3b480120804bdf0026c8800a02bfec007e080ecd7000198800812b908002a038c2400b8080001d18819c8032080094f577ff0807217d274004e080007f07139080040e1678002c0800337021310802a1a6d8c00280800e5d00378c802a080285105c0b880da0802501000ba480cc1dd59c0054080276b001dd480e2080062b2d96c0811c0b6ae8005a08024f700232c855608004e10800773004369012008001010284b88012339a140012279120000608043b502a5ac8062080094d033cd08010080014b2f1f308054,
  0x807b19005514803e2033f00208080089b0076e0801408403d9000068801e081126100010c80460801d7504743080266375a400163c472800500800eb90019b8800a0a4243700000c803cb5e8940026b318c0009405a1f800060811eed00042c809608000e908001cf03a86104ac08017410023c88130080092b0048d8801208000bf08004810193bd001a12671000280800c0b86e68080980313d0001c0800f6b00d24880381c2928007608097d3000b34804808123dd000d44806e0825b850004f080f408058b50003a880b60810d3500010480300800b57130f7c802e08006852f04c0806c08050770040c880207179b800580356b8003201d21c00246a22a4003c0802ec10463e4800a080232f00f240803608017c90019a486f208070cf000d708030534b9000180800be100176080240800c31505c1880040800e4b019170804208021fb0155c480780800097080035901f705001a080214100086880c635b064004608000e3b31ed08012,
  0x8036610043dc804606ee50012808008235329a083d044514001e6080009d046884800e05ac38005808003b900da2880500801d7b0259e8802a0af8c40042145ff0001c08001010190088032026ef4000a080004f080076d030181005a0800a3d002394802a08004a302d078801408132ad0005f0801850b3a0001c081ab4f0000a880b41f6c80033c0802195018d088002861afc0012080051113f6a0808a08008052b42f480a00803e290037d481442421e40012080001f08000b3230be100961c884c000e0800c91058928807c9a572000066350ac003831a5c4003c2722ac006608002870639e080241d505800547a94b003e4dd9f9800f60800f2501903480c4025d64005a08004fd00b400805a0801f75003bc4804a0800dd300cec88010080011508001a30304090026080280d03da74802e3d371000566d3774009a08000ad080024b03f991000808000e5080017517680100880800049043bf080a2,
  0x800aed020ec8801e0801993001944802a080004308000e3043cc9006208000d3103c24803a275b5000021030cc001e08267ef00011080d81cf7200072062c24008a4e4738001608003df036fcc805c08079b100659c800608003d70086d8801617a594003808012df01adbc82a029ea3c01f8081a99500032c82d00801609001fe4801c0cfe1c0006134bf800360801b83062a2480086cfc64002808005fb018114801e0800e0937758080541d27b8004e08135e9002d6c80207155bc021c709d5c00a80804b3b0077e4800601a638000a0800463172a94800c0801dc5113064802a0806cc7000678801e0804d83033c9c8032077d9800280801a35000d088048240df8003c08297590000908006080ecf500012c8050080195b07033c805208015d706f4208038080595d02105080161a1bac005a08008330031b0805408001d30419288054080017f00c60081101da920015412d608003e,
  0x43542c00a87bf7bc001a0801a050009a0800a0800ab50025ec80500873f1300019c81080800517025e5c801e080a0d9000da080425941fc001001f3ec03f63a7a30003c01a9e800180337c8007408005030b1a00801247df1400b2080038f42a9c8801208002f9050b8c801a080051b0039a08018080010d080059f023cf10066080fb2f0043e4800475705c000e0bff00004208039790192dc80282c673c007408000a3026d7c8018080da0500013480823cfdb00056080854f007d14800c65a49c002411d584009c0801b47011f54809003bf5c00ca640668013e02744404f808032c9000e4c800c03e6940044055c1c007202b678002e08001a30ccccc803c08696b90000b48020080060d07771c8048ad324c006008063e9000c948012955be0007208199930003c4800a0801a11006a98805022a7c8005a0a43cc008a13b1400034,
  0x80384b001a94801e65eae8001a08009f701547c800690f128000408181a90012f080140800ae702ce7880420801337000f1480a208fa40002e08011d70340a4819a0801d87001f1083ee089dcc00060800ae500f07880c230502c004008015370033b48014a5f2fc007003cb7c0078090984024640914000ce3ac54c004807252400580800dbd4f320c800e0b5266f00000880660805213000a7c801008004cf00ae9c80320800cbb01c778801657b5ec0080080076100a21c807818c2fc03ca08033eb0009d880020802af10098b480127211e000b20804c55004824810e08004b1034f20803c08003ad01e04880060800805b428bc80088b448c001e14a6d0002401e0e800ca080017b00a53c804e03c88800061eb5bc0014045e3c00101061ac003e1329b8004830719800300840d0b000088802e082eda7000084810e08000bfd414e082be,
  0x805cbd0011dc804e08c3971000030800208002330bb64c807608004250218a083b6038f74024608000e50131088076170784006c080d4a5001be4805a08336050000f080f80801b2300db4081148cb6d800366443b4002e0800abd4ab1d08026052dfc003cb84b0400704108bc0036080007108000c71f5e4100200a708000580f54300018080008368d060801a7a338c0022035bf8006e081cfd30012dc80160800ed52b8d20803008023f90395408026070d3c021604e03801e408000d36a038082e8118b30002a082e27300051c802408098e3000294805c02aa6400460797d0006c050028001808913690000d880080800529063458806c084fbd30000a08004080529302a1f880380804bad01b69880484e1e380364b959b0001803bbe0001401aa28005e080166f00ebec803e68fd800078080792b00023080360a2c94006a5545b0004e,
  0x8006d3004ef080140801391077f988064441ea000680800bdd08e9f0805a08035c30004dc805a3a616800ea07a30c0082080013d08001af1121d1004808008291d54408036affa7c010e0801cf30d8ee880020804de100d0ac800a082b9090001e0805408038a700196880380803f5f0005c881200802c3502fe588060080c46100500881da0801bbf003cc480044ab3a40006134040005c08010f3324218803c08e635f0000508340080078d0048f0815e431ec4006a080003518fc00800605aad4011401dcf4002002750c001208303c50003e8800c08049b50015b080600b34d0002e08000b30f8d9c815c08001673559a48038086247f0001948064080205f00144c803606b838001a1c817c006a0f5c7000780802051001f20811408016d90058988020080417701d3c880520802ed3002d0c80620243d0000c080799301787880608debb80012081b4ff00065c809665b0b800ca08006530239c48054,
  0x807fc300a3d880301b35c801a4180000b58d630c14a0802eeb00ae74802a080204d015e388058402888000c0435c0005c08002cf00de9881d46a4c20013c020bc800180806b41000288803889e318000ac9120c009808823400301d844402d608008e1003a8880a608d504005049cc6c00041942ec00b409afa400360800c89006b7080240704580014073540006001f400008e1fc4dc002abf727000062448fc0044080327707c55c80fa080013d79ebe881ce085ca190001a480bc021f4c004c709e8400560800fa308a7f080580814b33000300808c3183880018053d28003a0804325000924850c05aae4004c08e3935000024801a10a1e0000a080048174316c804a08011c501e8a8800408041b700111080020800fd1001d5c8010080094d0453e4802c06cb0c002e08004a900e08880aa0806ca100058c809a,
  0x8025f7002c10804e08004431e642c80548605bc00482916cc00360800059047730809c8b4b68001a1e053c01980e0bcc00fa080002f0800745060781012608015b50620c4809e52f198007008000671fff3883da080069d0150bc802e08059e3000f18803608390dd0000cc80020981980004080183702e290801e080564b02e2e48068080496900052c80220806899001740801e0805c0500158480381f270c002402bacc0046080001d36d140819a2846240064080b0b10013a4803208008e900ac6081de1a65ec000c7fa8ec00262831c0001e08222a700009480e408983c002a08e83800820807ced00adc4816a0862300370200070003c08077d500037880180804223001ea8800208004c70037b480700805fe70050348024085003b00009c8086025010002861d7000026080895700ad5c811808002957301048068080148d09610c801c080125300474c8006021990002c,
  0x8018430087bc8006083c48003408039a700e730806cbd90480020080686b016208800c080017f026f008018133f70004008003f50800647006e11000808000350bdec080ae088c42500007c80060801039085d68801c08001eb1bf96080480804031005910805a1bab0c0036080004908000c51488f1002608004cf9650ec80580834327000294800808002ab08002dd017165009c080380b0047fc80280800061080008b063e65004a0800e17035e188144080b0530082c0806408179450002288014080025101b1f080240ebb2800360806ccb0042bc80e8080222b0162fc80b0080111501958c81ce2a90b000162f553c004e08010c9040e7880320802b3300cfec802808fc04001a080022d1c726083f651bf3c0204037e5c00047975bc00d40816ba9000cc4800408fd6c100002480480806fcb000d5c804eadf748003650b8cc001a163b98000408002d7015de08014080049d089fc880121bb1ec0028082459b00120c8044c57f040016,
  0x3c770400600800e57005acc8002157408001e08101ab001cfc8030928a14007c7c3674018690235800d40800fef00319081f20806607001ea4801202343800820800acf001a04802a57e55000300800b1b01ca70803601fb3c000e5482480084559100007c08010b103f9d8809c055230012e01d1ec004e094325b000028826a08071db0041ec81ea04ca100014080089b002618803c080c900016080039704304480126144c00038080312104e1f080888d7d40004e0800185080019917964d00a208008bf1ab2608084080035900505881a0028eb800042865f000080804459004d8080400801279011a00801a067d54001e08004450045b080ca0800f950011dc804e2f77e0004a0801357008e648058080051706fd44806601d91001340840f2700014880160801bef00b28c80380819a0b0000dc80fa080743f01ba0882700279a8000e0801a05001334845c,
  0x3f4e8000a080642b000fe4809e02a0e8042a028cec005c02560c00c60800ac11b406081601d0a60005408390bf000408800e19a9bc00880800337075f3c808008001f3016324801e02ff9000100800aa90092708036215a6c00320802e0100d1e0807801d8900136080080f0ed3548026080ed950001b8800a55ba2c003629b6680012069f6c00140d53ac010094ce0c002c08b6717000044803a46302000140804fbb0006b88096048f1c00e40815adf000e44803408000bf040e0c803c052d64006c6b930402644d0b5c020c081686d002614803a2b95d8013e0858b610000b480260802ce302b550803c7bd148002e080022d00840c8044d37c5c001e300d7800780d9c78001c080006b080023b059011007a080bb4b00023c833006d504005e08009ebaf71608080080046900afa0800403a42800b0a1a158008e,
  0x1f2b8802ba08002f900ec7480d802f78c0036043718002e052e24003608011d1049470803c08011a717fbf8802a04db5c0018080121f000dbc800e63f728003401b21000480800c07001500804208000df05ee548042080042d0776b88032248cec01fe2d61180468027248013e0802f57035c8c801294064800340802975007bc0803c0808923012408800c0ee410003c01fa58001e450444002a0803b21015c1880563711bc00547c74a4004c080224b041c94808c08078a1002224822e027418001008b25b900001880062aa6d4000e060880000ab578ec006c395cf4004208c2b00018080179b01b4208026080162514a0dc807c080125f00105c801e080002b080004318822100060800335080033d00576d001e09fdf8004408009fd214a5080101c7250002608cddc009435c51400080227bc000a080fbb10005e88128,
  0x80085136a6d080a808001e7374140814808015b5000e10810e05e16400a8080019101d7b48042080094304c5c08038073c300028cd5f00002c08004eb006118801c09177000380800b5701d0008052153d4401b8080035908003e5007c9d027003515c0018035e340004080011502946c80321037b0010c080044501c81882420801475063d4c800c0f66bc003408006a300b304802408010f1003114805a0805bf100fa98800208000650466048072035e9001da17cbdc013605cd90001e08008690bfc1c8024c8664c005a081b383000108804208076f100c684802c080016f1114ac806a080d18000e0801b91018d548004081405900231c80c208011a100c7c0804639567c00de0d033802d82ed7e8002a24722c001c071cac005c2282cc0046085c6fb000048802c13ed600018080038f02b9f0800a080101f16fd7c802007b1e40040039144011a,
  0x424c8000e080315d0004fc800605f69000967337b4002a08003057ab33080b208000e31894448072086d8e50001c8836c08093430002d0803c08170870007f88062080bc0300052c8010bd942c001e15e658000e0801d3f0143a4809c08002e30aefdc810e08001df00b9d8801c0801145003630803208018ad0048f480280549540002bf28c800280960ebf000018806233a2ec002a01df30006008034ff0039d0800a05ffdc00446b1e74000c09e195b000014803408001510e3f4c8006080aa71000a6880142442a0004808006f75130b08262d3089c004a080170f0533d8804e08007c901d5cc81d88f9e1401980a2d2c00c83e1a9c003c04427c004e22d87800340804ffd0003f08020052ed0002262fd3c002c0801849000ac481a208003b90b8dd0803001a670000e080042500400480424394900040062d300114080044300475880ec,
  0x8fa54800224db044001adb03d000a8080005308001eb04a981001008005cb030060800e236314004208002870b59c0805a0325840046082407f0001808042659244003c2abfac006812ed04001c287cdc002a08c47510000488042080138b00191480080ba1f4003c096fbc00c0023dac0096086b8bb000050810202644c001e0facf0002a2844ac01d840cbb4015c0800b2da3401c842e08000b302b9a8807c080009708000bf136ce1001a08060530166348022084aea90000488036cd7bbc00322cb82800a6118cd4000608033f1067980802a0807e71003f9c801a08045f7006bd88048246f58004e21656c00160801105002ee0805c05945800160969aab000024801208af1ad00004882fa0a8dfd700000c800e4ddab800180803d2d0071c8802a06eabc002e08001913a4508801e0800a9311e4dc80da08362d5000068803c0838c090002c08034,
  0x240e800b4059f90001c0831369000078804e50601c0042080144d12ea788038080285b04bf28800a08005a70323348030087b75b000024800208006fd01937080a20801c8b00308c8006da2fc000366b9864006a0803f5f05c70080483b4cf0001e11529c007a080d159000340804608017f3023ff480060839be70000d8800c080008308000ef04209100622d40ac011a414f3803c0080b03f000b1885260807d3f004b0c800c01e1a4003208001190800175267b91000a0800b7b0032dc80260d0210000a4b449400140800481194d748004080011507a8a4801208000b5080029302eba900360827e9f000d4480082652ac005a1794e800c4080013d436530802c36c2380076182d240048d855440020184d9c0010145cbc002003d42400460800151170d3080803df6d000be08020ed04bf3c8032a13330038e1303bc00ea08018b901290081b6080008308002bd03aeb50026,
  0x814b790000ec8082193e18001e0804dd7000684807e080060d006c6080362e45a4015606a60800301e523800028897bc002a2b37f000820cdb840026080042702b34080340800641536e3880143f53b0025008a9a5300003081160800c6d0064ac804c08088c003896f7f400720804e9b000bf8801e0800287006d7c80f40800cf70103bc8302b3d1d0002409c6b80060088f28007203664c00ea12b0300030080611b000b90800408005cf002da8806008000433966d8807a080038f01e19480a0080e521001ca4800c08001150306fc808a080031d0f4668800c080019108001c900ed91005a303f0c00360a5030014008258a3000e508268080015d020700801a0820a3b00094c801e0802c690022108012b6992c00a60b71e0008007dda0006a0483fc00140bf9a910000048034080151f01dfc480366807f000f00800257009e10806e0802e85006a6c822e,
  0x8023350358308004053568001e1467e4006c0468fc002a0808a79009900809608015910049bc80120ded50000208069b3002c5c805a08001a3279da8806a08000c108001e7020a85000c10a43c006c3d5e7c0066080040902b3688026080adff00ac2480b408033fd0043cc80ac081fc330001a4801e080062f03246080362c3f340054080244100063c800e0810c0300571081d808006d9086ac0803208058d300344c80420d87e8005e01dbd400060802851022650804808023bf02b8008014028e0802760a9544016602472000144af038003a0801bc5000a4480069a0908002c1ad52001c6c1a784021c080025f00c74480240de87c002a4ea5c0002c08001b1063028801249cd2c0006080024b016888803648bc0c004c081a771001ee48192045e7001b808000f1080015d0fa5a1002208004c700408c803208008cb2f303880724434a4002486f8fc0018,
  0x189918005a08006df00789c807408165b50027bc825e080224f038c20801608065f300045c8026080008b0b0b5880342dfc000026048364000c0800ffd00239c80460800679059cd0807a080c0b300016c80120807c930004a880521446e4004208001af02da5080e40804a450028f880fc97fb3000ea0236c401c804df1c003e08012c1009bb0801e080135701fe04801e08002874571788016059b4400ba08003a9133008800e035a7c006c08009fd001b4c803a0800851026d9080a808000a71f1160807ed4edac0008080743f0005548024081173100016c80340ecb4400200813a41000de480640800c9d03e2a480020800e2101caf880180800277645bf8802a0f18c4009a2d9960001408007f7014378813e08032c9005f2482400800f530027dc8078041e34056aa8d2b8001c2a414000601e7e00000636d2cc003c01ecfc001a080035f00575880640cdc800008,
  0x8a4a34000c17357400086f78d4000c4630f400280800445005994803019542c00660800a991e0b7080269ae67c00ee080095f4653488018081bda3001878802ccca12000ae082c4fb00011c80060806e7b0030b880de33b74c011a14b2380016c835a4003230e498001008005bf073b188020080c5a1000628806a08009a388e6fc8002d8400000d60801597001bfc80181c305c0092080015b00e30082ac08002c502d128836608168dd00019c802a06c27800f4095ee00030080044301aac08006080221b00365480f6080058f01bb288006ce69040026080300d0013d080b80800083080011903d081005004322000060811333000eb4802a0800551096c808034080129713a748801e08000bf037b84800608042890039f0808408021d70046c8803c0dfa70003c6484f800320800f4d0def44814e080254f03262882a8080b91d00180880e403c2c000c00801ca3004ac08004,
  0x23970003208486b300028c82ce09021001c408007cf00e82880107a3118001408009fd79040080d20802e57003afc803a0800d1f2cf4a8808408005c905c3a0808a0ea5ac01323522d8000813a098003423ceb000060d409400c80800e4b017444803c1cb844004e2585c0002e080312705a90c801a080476f00893080040800757199b188050080107300d738804239c5ec0046080009d08000a76d9279005a0801c4b000bf48036080130d0121f881620841a710000cc81820800eb10026f0807205d314020a080169f002008803c08013d50146e082f8032730008a0800aed0959c4802ab05ba80014d661e0001608042c500cb048014393fc40010989e5c000c02565c001e08004270215e880201182e80070d077d8001408fa1000580806751005520800c3243480008207878001c080001f08003d109e70100684dfa50018402365804ce,
  0x812fb3000b34800608016e1025b00807408010f3050ea88058452328004e0800137304a1c800e2328b0002e0805a95002544804408265f90000748034080485500e394805408275ef000084806002ae7c005408722330000e480060800dc9006e28801e080078d005ba4800c0644ac002408034f10011048006616860001a0802ec1006bbc80220809e53002628801808001c10623e8802a080120d041e74803c080026500d85480360800a7b01a640814a3f9ccc003608008ef1f74c0801808d05f5000030802008008dd3e0b908018080574d000fe080700801e3d0558c080de03f06c044c080ba79003fbc808208012df0085c880483bdbb80104903c70000408000e5ad5f38808c0805bd500155080480d44e0002abef054001c083e15300003c800c0800d3f10c59c80807209340120073d74001e71b580000c0800aab0150688072085c527000134805a0867d001fc024198006c0366000018,
  0x80b74700024480702a168c004808001250a7eec801a01f54000780803a31042e5080be0807c8b0003fc870a0ec240003a222e64001208007ed077568803c1aceb000200800c89060a9080d2080273501237c803c0800bb90214e4800c0802f1100094480100800b4700b06480b0081b11f00009480221b7458008623f62400243f73b40078027cac00060290480022080cb71000174801e081f4350000a8800c0800133080026b0942f10054971298003211a6a4002e0a74180026080152509173c802a0ba15800582ed7d8004841d40801ce035604033e0380b003a84b0e2000100800161027cc08032065d04002e22dd00003c081bda9000528801e7dc6ac00204e8b3c006c08000c105c24c804e047c38000a08af38100006c807a0831b3b00005080de10bc2c001c0802d4900f8ac8018080166901e54c8014080151100a09c801c,
  0x800293009900813e1c1ae4003802a9dc005e15121803a407b71000242f6098001c035130000e08004c12c611c801c09c5f400c808000bf08000c113566502380804453001b84807e08008270027c0803c080094f127d58800808030e5001448801e0800a3d4cf96c807e024e8000a202f83c008407db240016080111501ec488026a634b4000a0800eb7021fa880601a25d80014a16a40004609dbbbb00000c803c0802e850008f480602b589401500800e1d001284800c0817d71000ef480f67fc5a80002965dac038e1326a8037a085644f0001048066031378003408011f5000d508018082c3cf00012080240379080030087a303000108802a08020110009b4804e04e94800422daa0400e6080080fa5a628803c086e46b0000808010080020b035ee080260800a8b006a34803c195a1c003a0802c4100b0b8803c080044500cd508080084bb00066,
  0x2d7c04005453eccc0028026d6c00860800ffb002ce0800a081387f0006e48056b32420002a4a158c003adcee28003e08002810800283040a9d0030126ff400282ad05c00a4052e34001005ea9400860dea78001c080067f002940802022aa80001e5da4d400f60801391000e188150464c4804e6080296901eb6c82940801ad70014d4809a080095f2b1af0800c08006f1194748800608000a357d44c800c428784001a04d320002401a9980040080224f0d5108806008240e9000e28806c0803f0b00a5c0800c7f4328007201e75c000e6dfce8001008000fb00e6588036080006b0800107024fe5009ec806e0000c238298001207457c0030080bd4100019c802e080210d0007388006084ee3b0000b48066dbf810004212f18c00061c0f80004e1c0cbc004e67bb28007208041090187bc8090104ae40222,
  0x1ebcc001208063e90020f080160800841001f2c80300800e3b06b5ec800c067ee400980c5f1a900000480340800e9b0045cc801215d9b0003812f82001180290700024080010d00e1d880aa079994047a0803e6504e3e082e808186b30000d080580610200042040b240068043694000a0e32f8002a08d8eed000054808c08026c300e594800408045bb00375c806e0552b800240810b9b000fe080100800223a91280802c0800685144418801016a328002a04986c004e34a238005008009f705fac8800c08000e901406080160800f6b0429cc802416119c005a1f975800720d75a40062280330003a4ddb7c000e0800bb9008e00800a37d3340008021b3c00be05dae004260803db501e24c846e080017500aa88800c8273a000783e5cb0000208001251012dc801c08f19c0026086c29f000058802e08eaaf90000248014,
  0x80092349cab8804208001e70800a310079bd01b0080295d004a4c800e100a48001c08006cd01290080200802c3501ce408010081e8d50001e08026093a6400880dd4e400da089fb1b0000b0802a670904015a080011b08001c10430f9014408001b1080031301200101c2080058100ffcc8096080003508001190664b10006080458f00369c806c081171d004644806ea897d00048050500004e0800b57029e0c809c0e768c0024146b6c0078028294005a09b3c0005414e2c800f608001152cb24480fc080033b156fac806008490ab00034c80160800095210408802a0ebf2c0012782c1000a408355990000f8808808003d708e3c8807231c68c0024080e4c700012c805408056ad00db5480bc08032d10165f4851c08017b9029a7c804048c86400240801159049c8c8036289d400024080004f0cd668800c0c2520000c080884300e508802c0950ad500001080641e8bf8000e080bcff000bd480468454000116,
  0xa65af8001e06b6c4003c081198900048c801402062c00040800c1100234c802a05edd0006e08002cf0066948022080062b00aa1080aabc7a540022247848002c0840f130004a08006080432500e5b48046089c82100001880020803c01014104805a06ec30003c08001bb08002330098f9000a08134d7000f3c800c0800511005e5c812c13d5ec00840a184400f8168e5c008a02ee2802160800f3101b9ac822e21d1c0044a0800b110037b4809a0801bd900c22880420826beb0008ac803006ab54002a080061f0074408002088634000c08198e90003ec800a08000df5cb5f0802c080dc0d000c68800a07968c00242d2f04002408013eb0025bc803608001bb02ee48801e0689c40012445c9800024e8b54007613a6b8000c69e040006202e64c017a0c31b8001c03d29000240802dc7000648808c080051b06b810800608006851f69048016,
  0x80044500f38c800aae2070000674418c0024a6e03c00260802d89017510801009e31000060800aa9021624800216376000300805da90062c080d008003df2962208002081378d00125c801e12d9a0002802b6b000c808020a102120080ac080015d080050901d11900ec0de9500430080017fa9c1d0802a1e1efc0032081a7e500021880600db298005e0800d8b62d1748030080a64b00236480f2080b8550009988078068f6800064090f4004097215c005a03d2d80002087494700011c803a0800dc7001b9080ec037fd8003608001cfde200c806c080103906d9fc801c0818ae100267c80423bf0580012a7ed6400262ad1680016055b24002a08006fd0023b8805a0c9e04001a0800fb32508a0801234cb74002a8ce0d8079608001d3045414809eb3e8400016080c93d00075c809c08009770618e4804208033cb00163880620460340016,
  0x803d1f0021f0809c0845580062081a579001b7c800a08002d70b2920808c3ec228001802d06800060866f6d0000a4800a0803dc900c978804a059f2c00d20800db7002980801e16629400ca0841c9500009080680800cb521fe208048080052700cdf08012081178b0001c4805e0824163000f30803c080041b00826880d83997c8027805bb0801c00659b801aa080288101d814802c0843ec00cc03026c00a6047508005608000e50130ac8018063e2c01263d89a000fa0236ac001a0805cbf012a88804c08059450188a0809c084497d000078800e044e84000a04a68800185f88480002080660100724c804608236e1000348805a080028705a834801408009550194ec80b408018d710430c80124c285000220836b290007ec8060cc2db4000e08024d70017b081780803f370195c083e0080009d77a10084c201f73c000408027350010d4802408058ab0111e48014,
  0x843333000090808c19a5e8003008001f30c32f88028080296f0c78a880500800083080026915f749001c0803941001fb0802c188b580046151ee40012080003dbf92f88044021da0000403dae8004208078ad00039c803e9ba48800180467c800040801837008220800e2bc3e400600c7dfc00960800427022318805208008dd239f4c8170d8455c032a080016f08001a508810101500803c53000ee082580800b650153508022d1cf4c010a0810753000418801008011fb01b19880f25de6b40030080527301d3e4800a080069d310920801413e098001602eddc000c080031300552c804e873618001a4faeb400340806cfd00021c8030080120d00d0a481047f81dc004608008f96b314880060802ac5008eec801808043b50021cc8110080191503f9448046051ae001740835c390000a885160800655018d5c80260800151359c0080421e5d4c000a08463f30000d8805c3d6d500040,
  0x80bb4300455c80127bc910008e25c4c4001e9972780074a765f00034080007f08001370f7879001818b3b8000e0816cf3002d04805e10f800000c0df2480008039c98006a6be62c005a08006a10e07308006041ed4001a406190007c089d3270000a8801288ea44002a2114a000360827f91000234802a021660000c5e63c801b608005274c5e6483d201e1f8003c8d2f40043a0800bdd22f63c8016080101f2b0da0802408036610288d8809201a2e40010080051b02f5448012080118d006930802c08001750c46e8802e08004eba5930c800c080016f13806c802053f6bc0064080179f00177c80200800b930650448006100a90001e0804a230006f480180800bb700683c802e08057af00133880080c27580010080189b011988809e03eec4006c9c9104000cd03f9c001005c6dc00564864a003ee08058c7017afc84da,
  0x80001f2d6c008030080021d01d6a0800cd70b38004401c70000120800f172ab60c8018997a740088080061101fd34802a114018001408003a903bba0802a13717c00e802aaa4046e08038a70004208372121164012e082e2470009208088080001d1b3d5080600817aeb000390800616182c00020801a23002b00803cd5e16800060804b2500203c8018317c6c001208006fd004588804e0be48c0004081b529001014803c36480c0008c3b91400360817143000530801008002d743afd08012038c4c00aa0d2b780064080013701eb108024b116680054080016100f6c0803e40973c007608012bf1b1ba8802c08052c7000380813608011270366cc800c0809497000ad4808c08d4fc300001c803a08201970012908098080a4ad0001c08504080128f0033c882d0080051100312880480802e9700827880468dd0ec001e08000e32dc6c0800c080476f03e598807a0801d890015c48030,
  0x802dc70548c0803c5b78a800d20cd10c021616838800700683e8001807e9a800480864c9f000078800c6303c0007e01cac4000e418ee805be879e5401ce0809fdf0005908024080011b18a538801c0800595094f50801808001674f9ce080300c9180001402ea68005a24e56400540c6b3c0006036b500046a00d34003c08078e500029480660829f4b0001208008d29d30001e08014a1069ba480160800511028e4880c80804e1d00032880788c6fa80058121f38002620ef34001015fda4001e08067810032d0801e08002ef322d048018080007155284c809008115630000e48006080044317cb98807401a470009a06f6b405b43132bc02a0080018500c094801602fce800240808e7900570080140310480010039ca80036023634002c080109d00370480b28a21900026080103f0049948022,
  0x15838c004c08087170002dc80a408003e500901c81de021390002a02dffc001208556010000788050082723900057880580803623001968801e6c8ed4023008ac10f00007c80160396c000b60801c33000de480840806b2d000db480ae0801afb1a8c10817e3c8f3400860801ecb001b88800608019b5000b2c8016080038f00bfd0805a080421900965480b60800acf0f1970800a08095e30002c480060e349001680801f7b00276080b408004690a2af88110080010108001cf02315900fa037e8401c2080b23f0003608038080033508f6f0807c080397902abb88008087f2d90000288090098c180006081f069000f14801608008bf05fbb081700eb190029224891c002c080023900bfec80421d129000700803ab7012ed0801e080059f0514148008d87fe400060b4238000aa6a484001836464400e60800185080033d01a6c9002a6fed5c0028080281b0c4914803e080214f03ab68801c0800709037b908008,
  0x800dab09aef080140800301617a6880e8266cb800aa08e19a90000148096316ca800b20809b630019a4801e0208680038080012508001a502a11900b401bca000600bb12002c4086c31f000068831203c214007ca7ed94002a0840255000168800e24bca400220e1408003c0802fe704d070803810ab6000dc08066d10169088006080259f004a4c800815a924000a0807d59001b788018080005308000894e06a90042020fdc0084080017508001cf026e4500ea08009052a0b2880300803299003b2881160db22c007808006a104748c808208000b304120880204978a80078080078d0ad438807608000430990fc8096080812f00ee2080180616500024af7418002a080385301515c8014087e0e300007c803a8484d8003c0e6640005c0a1b5910000088366080079d044374802a080384b014158806008036b9051ec88052038724002aba5cd0001e04e21c003003174c0014,
  0x800aab004d4c813e080f8210040b08086071d4c005435493401c8355a6c01ea152d480006080ec69000384802064aeb4000a03c768007407ed7000101741b0014a29c6ac0012080003d047598803c08004c10b3d00806208035330010f4808a71d4e800820478140254855c4400b802496c004a08007d395e5f880166722ac00061719c000624ad61401600800bc302ed4c8014082bac90001f4801e0801edd003bd8801c26316000480f2670004a0802b3f00433c804e0809dc30001a082080800335b8b03080ec26637800c408001fd08002bd01461103d868124000de080166d24930c801409a117b00001480280805ad300a9ec805c080875b00191c805a08020fb011c20801c0800115019758805405004000081187f000b408f968006c08003fb01103080340289980050080041b048248801205b43c0016b681880024,
  0x80119b022c588010772998004a0306bc002e082bef50000d8803c111ae00012080015b0175bc81dc080011901937c80dc03998400720800185080074f012f190038080166d01a398800c0e1be0001c19b3a8002008002331452f88030c0ea9800660800d850d396484cc02a90c00b6081e2570001b88028082604b0000788036099ede100000c8038080a59d00418c800a036ee8000e3cdb64005aa392980072091354004c27a974009e4cb3d000fc0b5e9390000088094090810012e080307900118c803a36b34000205b598000e20807db7002e2c801e42a680000c08000f101765880120a13c4002c0493c4006a97add8001e04dd3c00de3a18e00074080747b000dd8802e0838ec700015c807e045060003c080051b0e8b488026080253d0010b48222080009d0179d8804c11094000980803f0d002830813c08005930df5788036,
  0x8065fb00576c817c08021c70029cc8234b7bf44003c0800e7100496c804608000ef08004090252f1000608002572bd004802a0809c2b001a7080382782a000480800a61010450801c01bc4800543e8b3000200811e2b0008308060027a10005e080a18d00b6348006080006d079068800e2970a4000aa08af8002c080d8fb000220808e08018670012848048080fc010000e48020080477d001334806a0800199011760805408009e3016578802608001a5016a24803c10ea24000608051e30003c8800a086b39f00009c803c08147dd0009e48042022ba8046e0803be30010ec81fe08017cb07410081d0080c5770009a0801c0801849007ff880140800bfb045b00801208176f3000a7c802a0832015000488801808000b30c723880121c91bc00c6080a5cb0048f8800c08065c50004f0815a080399b007b24803e08026150019a0805208007c92f36ac801e080079d082f80801e080f95f002e44804266f540004808006b9005af0802008016550381b08024,
  0x8002a53b0024801e533e2800180803c4f00080887ae08033cb0006cc8014126ca400160800463714a9880840800049177300808003c2000064080037320afd8801413f0300084080545500f9588006080566b0077ec800a0800427cefce88018097c38009e08054910050d480521882980006080103d013074801e080033b9f687080620cc2fc007808000b302554c8028b6c9f4000c08007e1a171ec80143a19d400e863eb5c005c239cb4014e5e1c8802160720e4028a58ea880244475da0002a080015b28dd0c803608012b300bfa08014ba33b800240800f43015af0802220cc3400ba033468000808b99e100008880c6768a7c0040b5aebc005408009ef033a8c803608016a9003d388032061a8c002a23fdb00060947f5000840804a570007e880060be81c003c080068503efb480ca0801ec108b830816a08161a100046c8364,
  0x435a800de0800fa7004584807e02b5f000566f5f9c00060801b4105a578807609805c500000c802a08005d100679880c6080032b0a7b74802a0802eb1010158807a08003cb069614800c0b8e44001818258400480844d4300006480120ad4c8001608000531645a48014080ba0d003aac800a0800581011d00802a095403d000024809c6ff2c4001410738c0036080701f0108208048080044f019090810808069c500cc4084fc0993fc100001882660e530c003407119c0020080099b02149c804c229a7c000208000bf02019880640801a7d06d830801201b65400b008042b5029f14804e099cf450000108012067084004608000b33089a08012080540d00c1ec80380801d3501afec8042585598001e08000c703d324802209fc247000018805a087f5370000848032080030101a750800a34bc0c0006080260501d010800e08030a300ac048028080002518843c80542dd4f401226dc628002a,
  0x81c23b0002408032080102b00159480223e02f80032063494000c08082b10005d4802465ac5c004e08000b5080011510f8590060032a38001ed640cc00280805ea500125480440800cc71a78e480640804f490144b4801a08aa167000058801808004a30065388010b5e978003607a61c00120631c8008c27e930019e08000df080089f011c8506120800593002db08018100000bd35e60808a71d3ec0072439588004606bbec0030146afc002a179e980030094a58001a139c9400a6ce5e18001202919c002a0802a7308ac908080023270001c0d66c800540fc1b0004e043494001e08047fb000b8880265b6594004810eb24000a080003b0793088024211b6000140804f1900c578802e90afbc006e14c980001008001cd02d1e08002072e740024324b9c004608007eb00a15880560804045005cec86fa,
  0x801b3b0e70e080580823bf70001b08018100000baa2200801e4540740056343828000a0801b9d1b87cc800c168924004e1051500036074afc001a1820f0002410f2c8004601acf40072080074b30a698805c0d0ac0005408004190119c8809a080fe4d003b0482900690a404140e767c00f690e0500112bad32c000202e29800460801949000f3c800c0807ba900063c802a19d5b0001408008dd0096e8802e01feb4003c1586dc0048083264b000354806e54f458001c0a54b0008ac46b6c00600801a69050db48024080113902a9cc8002351430000608008e100a10c802a0849df3000050801e08041b7004aec800c0698140046081500b00021080144848c80294085dbcf000040801c0802ff505971882ca0cce04003647adf803a20819df3000f5480d8094f909000024808a08290cf000a80802683624c003a,
  0x25800008a08089230074dc813807aae4000e0cc62000180261d0002e04103400324c5f7001301cdd30010edba9bc00d8a147d4008c081b66d000c048024080006b04aaec800a0806efb0002d080bc1092b800100801b73006e58837431541001620802ac5040a14818408003970b23a4800c080ecbf0026dc800810000594ebf9c801e080b4e500046080300cac400022052e3c008008004d524b60c8052086d49500013881dc080195b01292080286f5070002005e79000580807ef1002e20801e700f74005a0800089080084101a851002c042b48000a0806ff700a95c80a2080158f000e408018080008b02e830800e080083f091144801e08015c5079238806c081f0930000a0817240dc4c028a0262280144a3a4a000240872d1f000028804e09817c007208057b501f228807001be58003608009c7c366fc8066940980003608001a500bb14801a,
  0xbc6e0003608105190005cc8046551058003805d488000a037dc402a208443150002208052080049d0e3d3c80860810903004490801e08e9a6700005c801c0829a4001202d258006629a1d4000608007579777c0800608019310015b4810e0800755002a188204080015b3d8c9080bc0848480018aa78480046080082700d284809808000c701b334801c081246d0000fc807405a86c00240801cf309fa94808a023e30003a2fda14001e0800fa702760080de01aa9c007802c25c010a9aeec000600865e2500008080f402f8680020415258000c0800955642340813c861198001a5a74ec012005fe5402fa0bf66000f6026f84014a0800a136b01208040080016702fbe0800e0804ecd00040c800c32eccc00a06cb9ac004e0d4d90000c0802a130008e880c008000470c5ce880c00349080026080e6cb0025c48076,
  0x4965e400780446f4003624c810003228564c00580800e3b03528c807830035400b40e06dc00020816505000fe0804e082636900017c801604b228002605d03400463ec4c0004a01cbf400f67aabc0005801d07000063ddb4400502d2bcc00603468f40252080a05b001a80802208ad8c03120806f1f005418800670a364001e029a9000841d4528005c0278f000fa080093574ec5c81760808321007ab08024034838005410b340002adc88a4005a080609d004f8880224fb75c002408022e5003a5c803608085a5000240808c0ad69800a80800c31220558800a0800751010a1c809c0512c400660800c0b793ec0803c080e189000258803e08028bd008e3c80100801aad002bec80480e2d4c00da08000df0afb2882a0080058100f84880ca52b2940014097a03b00002c803c02de0c002a,
  0x6ad4e4004408000650527b48024080085901b0f4807e4b881000a63f5c640404080040f0041d480183f04ac0030080121d03f91c80ee1649d000e00998c97000010801008000c508002bd057871015022ac70006236d07c001c080002f080012565ddbd000218a870001cc4f7e8004e0800da30052a48006080023903cbd08080d6f2d00028080083f2b94a080500b83c0000c1277980040024fd800020a2b0c0034080149f0166ec801e548a00003208670f90001e480120262780072041bb4004008002d70056c4801e667ae8003e08d19d100001480d2080094d004e98803602110400ee080c395004e308096083d663000054830cb6e1f400200804c8d015134805a06a04800187bf8d8001e6bd61c005a0bb5c801440825e43000fd08312412dec000608012d10a61e0802e1ed32c000801c90c0010080107b0020dc8054,
  0x806c65000884800c080ce2f000b0c80480805e690002b480f6080071f012610818030781001980800581002b40801003b8200038150dd0002e0829d4100012c801e4fc158008029c4b800843c0f50006c44214800340bf4f00012080065b00c99c806008006cd00ca7480261cdd2000e4072e98029808086f50021a882223fb84400360805a67026088804406ee70010e13a5b4002813656c000208000f10a6d00808a0800b9b4d035481c00872adb00003c80cc502fec008c0800eed013ef4802208000f1b9dcd8802a080036d00d85480c008011a10295d48002090f20003c0802185001a988060080146f0124588034080002506e4008014080015b01bec8800c08556cf0000408036080a03300a55c802a08003cb04f100800a038d9c002a021468001408000c7b04fb0800c08137b900027880641f8d5001fa143ffc003473899c00020800f4f0087b0800a,
  0x800053065f4080620466b4002e08001d3d525e08006ac998c00320801d99000af0801e51ef8c003c082a84d00024480a03000003ad0d2c8002118b28000a07f1f40066080031d1f83488056080021d1e346c802a0818c71000628806008c54a100003881ea0813483001e8481d008025270015148124084a2a50000fc806050850c00120800883156f18803808025cd00218880127dfcec007e082c05d00071881a808844670000d880f831f71800a0080075702c44880bc08003050053b08018020ec00060825e80002a0803ff102e52c8004085008f0000cc80c620a4f8004e080f99d00030c804e0800a9f0a39e08014080002b14db9880040801241000c90807a01cc1c008a080011b01b4a88058080328d01a0b8823008107c30014c881c6081f7d5001344814a045d98002608d31e1000044803a0800185032d48800804e2d8001808011630a0928806c08001bb05c8a0805808013370d53f0802a021ffc008c,
  0x80006b0b985880ba0831c8500016c800a080e1710021f080120811d2500231c8062080035f034fa880d20801aff000c94806495e1c4001e0567c0016a944744001e045b9000167b1c740008a7f6240078080061f103e8c82b2042a6002e2081f2df00143c8018082c5d90003bc803c06bd2c002e0701e8001420251000220800b8906a224801e91b330004e048d740020ad9e4c001c0e226c002a08d5f17000018809c080051b070ad080262817a40028080ef6b001434803608dde070000188012081053d0001a4803e996bd80052080c8a10093b4803208000e50111a0802e0828fb70005dc801e0808047000618807808103ed000708808608032a70005548006584bc000400800f670b3ac0803c080139f0179e88006082f27300092480b60802225000f708052080a49b006e94802c08012fd09e9ec815a0802db301a7608540080021d1207e080d8080033d00909080320800be907549480a6,
  0x80122b00d7d480460800d7900ee688020022ee8000a08004b14736dc8014130de400340802875000dbc800c1131e4004208016ed0522d88200080020956d4b881c0081205b00034880360b5e9c00c60800e950ec940803008003b3031920815e080bb4f00a0dc80360a07b39000008804c023fa0001208005a7050bd48090080da29000abc8032080041920bec8825e0848c2500029c821c024034002208002c5978cc0801208003014010648036272610001e342924004a17c7a001ec080259f0619b88082303dec01040806c9101c8f4807208001d3080020b0a0c8900060802da90035d4800a082ee2b0009d8802008007e11a36388016053544001a0807b8b002af880340800ffd17da50807ed5b6f401f808005ab00df44810211328000a86ddb50030208aff400ae0802849012310800caf3df80024080033b018830809a0fde24006c080135d00489c80de0812b6900028880383474980030,
  0x10c144003a0204a80024043020006003d9e0003c543d08001408002650e6a40800a0803d430024e480120718380008080ea890019288118038658013808006a3005d7884f4080217d032f508054713f0800060800eb1025ef480520805f99016b78801ead46b400261a1670003a30cb1c020a1390980066039f8400140801b910ab6ec804608131630002e880b02178f8001608009a306c00c8008084f36100003480066895600030d2368000ac080007f08000b50484f90072021edc0002080014b00ba4080160803f5900057c80740800a3931b5cc801034a9c4002c38bdd400be10001f703b05883ec0800c25759f2083e807a9d0008019a9b0002a080748d0040e480240807e0100a41480244a02840022dab9c8002c023cb0005a88b8d4001c080480b02e46480180804273003bdc80600801e07001be480480c57e400b0,
  0x80013303edc0802c0870b7d0000b8801608001510de1d4800802c96c00060ff760004e080c3d300059c8046875478003c0844d73000480803e707c440136080052f0336d882a631de440050652b640016039180003861f7b000823fbde40014080074b04fb6480120801c81000c408006045304003c08033c1024814804208005c91518c8803002648800240819d2100115080242623e8003608004d503829480d2080028305fcd880a6023154012236be8800180774c801360800a4900366c81dcdbf434000a08043f102c4c080020805c7700232c8096080045500ff7080101e65d0001e082ab6f000b1c80240805eb7001d64801e05e5f000ae686544020c08840c00ac0d99bc00bcd74764004e0800949046af08096083a2b5000154804e080103f0d26f882523db17c000ac1e390001408082fd000278801c555c30004a,
  0x80035503f2dc80540806fe3000894806201fb98005a66a5c4000c08d285100007c801008008a5005514801e08000b506a3b080023a434400ba0809e5f0003588046439fec002a322c38004408001a5031a508016890724000205e8e0005204d874000608037a307edb0802a54f05400380853ac00600800bdd3abcd48036277340007201f334001e0805a2f01a620807009ce40006089d78000800803e33002c80804208012cd01950483be293e800032180f0401fc18540c002c08b8af30000448018394f34001008000b3071154800e0867b430001a08022080068301e4bc8030080018501aa54804809646f500000c83441f85cc000a09b310003e3bcaf400f00800a7500161c802a0800515054860801e0839d4500004480161be5f80018c5ed280078097e967000018803e360664010c3e1dbc0390080045d35e74c8072,
  0x807a4b0077c48002080329f065d70800c080782b00026880300801e3d01f0a8804e56bcc4001e08041ef04f9c0803c615008001c020070006038f2b000260802c0f000c5c800c080026500d40c80462420a0000808001b108002c5059951000a081c69d0005348048070d3400067ac6a0012c08000d30800137090679057c0854a2d0000908038080931f0008208034d1c35800b608036bb00078480360800eef06dde080060537d400040800b8d10d424807808012bf007e84816408005e707bb4481d4053924006002da8400040801877209424804408008bf002b84800a080351d0050288008037df8002e1dbd94002417307c0018080020b2d45b4802c0801091023a1c801e2cfcf0000a5c735400ce080021d0393e08010676380001e0bab940002080004f03cbc0807e08002f907e4cc820e88dec800ae080326b001344850cce3e3400dc08008ad002f1c803608000350499508006,
  0x801afb010de8805604d2b400040828bc500023480500801a03000e5c800608007f70744f88046080c86b00222c806c0802f810014ac801a1f34f000600804d050015108064029358003842ad380054194210001c07f2a8003c01b5a0003c08008a5003e88803c60fb700326080251307138481ea08017bf001e90810442d9a800b40800dcd0c6620802a080107325e20c80a8048fec00162f08500096081351d0001a4801402adb401d4080f8b30020a480240d5c04002e08017f302e3b0800e080079f010d54801006aaf4000c099e32300000c804e080512501f68080541b79f80026023b0c001c08000670249b480020800be11284708046423b04008a410910003028c6b00096240b040018080028702aa74c3c80231a400840806a400943b496c000ea03a7800f408012cd0dcef08480080006702e77081020806b230002ac800c,
  0x80264b00209480680801a6b013214808a0797c80012abe8fc001608450b90001f880b40800c7339a020805c7de1a801500aa93800343518a0004e080005308005db05319d009e0800c31022238807008160970009d8830608004490146ac847c0809e33002494803008008cb0db8e4801e080015108003ad011f0900302467a8001686757c000208055630003b8802a0209d4001006023400480d809c002a7caca0005a080015d00f2ac800608007cf1a63a0801e0860fc500012c800c06be8c00087fa31400be080007106ea0080080800ce5007570802a026c14004e080041900d300804008002dd215880801208003fb17e314806c080021d32c4b481fa0466700510080060746d750806c0a9dd800ba080858700560c807e08041e702f698802249b51c005008000ef1453dc804c03267c000c1f6c44005c0482b400221a26f8003208001b1292454800608675f50000e88040,
  0x8060df023e80800208000e501c78c800a04a9e800186d273801e82540c8011408003c73a70c0820a24a43c00ae08003a1006cb0816e080afab0020bc80161eb4a80042080320900456c800c080010103b934803c34407c000e08002654956f8806a073d3400723aede0000e0802a1d012344800a0801d950174f08006080083305b35c801a2f05d000522667b400120800e7d0175988036082920900078c806008023c90130ec80720800443017bf880382572b8000a080030102c22c802a08200ef000240803e01f754003c0ce38c00780804ffd0004b48042080a5d9000f288034083d4c9000510803206382c00340808465000324819a08003d1032030809a0802eb70010bc803806a8d403fa02c83801ec0801c2d019080804a01d50c003608002e7668d80801208009351242c4802205ba28002c2f7a40002808000250f24f08024c9007800260800265d7cbe480d0,
  0x627cec00160801ebb006a6880a80891ec1000048806808a8d87000058820e08313bd00006c812208e3117000038802804dc58003c0831c0000202b4bc021608014b700f2b0812016817000300800a9700c350813835ce00003a4b4d1c001e08012710d33b0804801ca40006608006110c417c80120801ce100117080d40805d3d000e08804c080048b00c7b0800e34dd04004208072e3000f50801c8a871800ba3f82bc0326080059f004b288082080aee300030c8018084a7fb00015c8038080281300141480580801b4715fe9480de08002653e7c1882060800239080033b0068e5016e197e00004e32caa400780808f3f0001fc801e076e280052087baa9000114804e4c58280024aecf300042080692900171c808c613eac001e080095f0018f880180800fa30837b88010080065b0098b8805407056000aa0817e25000a6c8034499ddc008408004fd052f2c8122238e28022c,
  0x80044986322080560814ef7001ebc800a22a160001208becc003013ff7400540308c400060a282800200811fe3000178801608000ef0800239075655003c080015d15189c80ae08039bf00a2d8805c080aef5000230801c080030103bc2880060800295005b44806e01a150004cbd5628001e08009e30350ac804e08002bd0ef16080060808a0b01128c801e5a51a80012c1e5dc00060800527025ae880180809ac70008288030080052968daf8804a914c3c001c3d554c003c08051b901f104804208004bd009810800c7716180036dc173c003801f39c008e080011b49560080e6075b9c01720800d03792e10803e0fd34c0114080033508005f3005c6d014447f56c0388080553900e544800e01a03800120800779004c048034227f1c001208040eb0244c8800e094290300001c8010032b2c00480b4f6c00480d248c00da0800623010aa8801c0800115447f008026,
  0x9bcdc001837f14c001e023700003802bff0000a551e5c00506864bc006a2d0708000c086f6290000308074080142102b62881ea06557401a60801843001978800a080ab0d0001a480504e8c8402340800943527f54803a329418000c08002e304dc408044080c9d9000fe881f00800503069f48802a1c2ce4000e080413b0005d880600949ba3000028805e080490d00041480240afbcc003c08000a3057d14800ec6dab00006045cf4000a08062210002d0802c080006508001150a79a900060808ff900323c8016080214f01c0e080bc0964a7f00002880840aee60006a45b22c0092080e92d000278801c081412b001530800202068c001c080203305069480ce596288039c082bd6b0003e084e0081c277000e608066850e040012080103f007d5080280265200008080055d86ad708052080239500378c802a0805363013938801e4d6904002a080c6f10002e88054,
  0x9d517100001c8060080685700ea7c808a0fb08000640811bc900364880120800c111175c4807a03062000c6d59404008213fbf001d0cf02900046081280b00015c81040801349202dcc8286081c06f00087081f20800101035244803c0804d810016a480680bc32c500000480300b0464005808012b30571ec80484a1bf40032081eb5d0000a0801c08550510002e88054081da6d0000c080620801a35000ab4804003f9cc008c0aba0c0030080136d01b46c800603aaf80028080df010011e88036947124001a172198003c080006d08004250408b1005208053fb01d6dc80020801b4f0edea8809408099290102c0803e08079cd00081480120826df700082080e4080404300041880c0b7752801fe08015650d93b4836a0800821002ce88206c4c504011e0805cf90015c0800208008230192bc805483d35c00106f07d400120cf870004208b835100005480600aae7400020800c6d1228a8808e,
  0x1cb978004e0805d400140806449000c44801e468ae8003c0801e07006f40807208256b700056c802e3af980000e1e529c001e4441d8001e0805383001f9c82a60800dff0071e083ea08001f302a4b480a6064c80000208013d5155924803a01c09800503f720800720809bc500021480284d3bbc004e080035b06fe888078991008009c073ef000020803c110579f4806c08032cf09665c800608136250014f880940803d2d01f560800c03cd68001a083677f0001f480160ee3f800061a9c4c0020080586d022484802808012d10026ac806e081f42f000370800aa3f5840014080e8ed00053c80400814a40012035c7000c80815e51000e008118cad3d0015008047b1001e3084b60762cc0120a000ec00e401fe3c006e023e60001608020a1002a848008080019908001d300b1bd00480f18d4004e083114d0000c8800a7a088c0008,
  0x80010f093f0480880803f790005dc82dc0801f0f0077948078080010d08001cf0bf27500200d5b0c001e02010800300803bd70017788012080260b00968c809608078830098f880de77d0dc00482819bc009408014e3076e3c804e080051501dbc8808c5db65002580825a0001e080015b00b0a480660841039000088806008007db470b48800a21d9a4005608016db004a9880040800859005670802408004a9003b2880060801f490023dc80680821401000844801208022630053c8801e4f05dc000a08002b3013ab880120268a40086080319902cdc8812c0800a931566b0807c085fc930001f8857053e0f8003c080035f01f0e0805c08028bb0151d880462d195c005a5e1f58001259e50c015608096a10058c8800c080087116a7c0804405fdf8001e9031e400640676a40030bd6dd4011a080336b001ce080140815ddf00021880122d7634002a03dc00003c03f2d80028,
  0x801c4508b91c80dc081d1430011dc81204828a403080800f2507175c802e0800b03026ec8809c02f3a0013e082adb700006c802c36884c007608085e10010e080440c425800100800223029d7881dc0801549005140805e25b24c00360800b1507f30880de0814b4b000564803608005f3002bb08008273020000a08036530503f4801417804c003c08018df041efc80060802807025f60809c080a4d5007a388010080003d306c188086081a85700086c81685f34ac01c801c26402be16e2e00078080260502ef30804c0801e7106b538800c493a40006c3db1f800200863d190000c880720800dbd0036d481f21a49a0000a080038f0bb6a4804e08000a3d92510800226655400760800265008ac0815c080521f0076f8801e0800cc7002484806632d480001e0802905005244807206c960001407c34800c6027ab400d8080079d02680c80160919b000ae632f94008c,
  0x802273008b6880120804219000a1480a20f9210001a08df18700002c80280806cf501f86c80189695dc001414593c004e089499300002880180800bf5a70e58804e0800935054c4480880810903000c3c803e08000d3a93e4080580801b051395f080f203820c00ca082d580030196c98002608014b10751b48082080015100b058802c01e1f00046082bb710000e480c81031bc002eca831800183c1cf80332080817d0002e4810c5cda7401a430000039809c4817619b278004c080007f080014b1619a1003608058f90002ac80300805fe3000294800e0a5ff80010080253101cf98800808051a70005a88016058e6c006803c74c003c0339ec019008122f90003b4802627879800d207e08c01020801ff300be00806c87eb18002e02e2b400a816863c004410147c01080809725000434802e071b38000c1b723000300485d0004a,
  0x5c8784005a04d720001c08087170005288012b1297c0038080314300068c801e08001c110337880642c7ab0005a0800ef9001d1c803208055670004b8800411ca90008608033fd00b90c8016398ce800ba02646c004a079a30007802c3000064271b78004e0801b231461cc8552b6d1c801bc08018fd05658080c00801bd9003c00802625348c0042081999100011080b8b1c840002c08085a50001e8805217db6400a408370b100010c804058995c0024080021d1624a4803208041350013908018083ee5b000260806608075d9001484800a08014bd001740800810b830002408076db00fa188042080c5a1001da4803c039cbc00600f7a44004e079a5000ca045eac0036486db004700a415002887c1b6000060800dff00d23480100463d400360800f25095868815e08002c50f956c80a011eb3c004208007db0965288048,
  0x80026b08002f9006f91005008000c5080077901adb1001c0801c19000978800e080189b003b8c801008034ff01dff480020803be1007508802a0456ec003a0d287000360801655114e0480e008017b304456c8006080075504fd3880580863f19000198803001dcb8000e0800e4b568e4c8082080a6f70003a884880800bdd05177881ae0807b0100c2948038081e9c700008c81440802f050426748226080094f009288800808004630c72f8802e080003b080015b05052d00189c9954001208066950045d8803e054014004e08003a90bae008016070c44000c0801cf3006c24804a08004d5003c988028080063d0042788002080004908000b52f3565005807bb7c00321919c0002208001c9030b7c80440a0a8c0016080010d080013d095929008c0ab55000e80801c4b0091e0820c08061090035d8848a10d75401f479e9c40028bc17a4000e06fe20001808039ef0101b0802e0800089ac7ab4800608021c100511880262f767c004c08000f1080022d01fa950008,
  0x800a6710ceb48054080215f002eec80180801b9d1e42e4803c494694002a082855b0000a88026087c16300007c803c08015c501888c805a081a2db000e308084b1ce18007608024fb01a8d480d40445f400b208019970059d082060e13d4000a2f8f500120080355100dad080920f2aac03ee569af0004a06a1d40010080289f0a36ec800c08024b5008c1c80141929d400342f9cc40024309bac009008045a3000444801e082e90002601c06c00ba0813b950004f08004080024b010668800c08020ab00e370800e0800b1b0129ec803648a5b80012080587300053c802a1259b0003c0350c800307ffbe8013003e56800aa09c9ac003a7586d003f241d2cc000608002bd01e10080340e72e800a808008f552c7e8814a080074505ba6480d408000b3080013317f2dd0012088288f000068817e433b54002c0800fa702cb94808a7620800058,
  0x800d1300af00801c08006f1227c88819401a1a000a80800ffb001130803a080059316d6dc803601ddf0002a06f78c000608004cd013bf080261cb37c001e0c957800340800107108ba08230089bc0026e12d614030e06491800940852c3700006080480839b290002108006080041902925c800e8ff2880054025640007c080044300d7b8804e1ffaf40018080bab5001f7480740813dc900148c80220800805005df08044288f680012080b21f002594804008056e70003b4801e080001d0fd1b8801a080052f481e1c801224f6100078089aa6900002080340a7c88003e076c1c007e02ee40026208000c5025944803e1800005b2858083ca0800b5d00981c80080802a890060ec80423fbb1800a808029ab00bf7880e4080031301e8c0803a08023dd00a89c80369d75e0004e0800a3900d5fc800208026ad01e2c080762266a4004a0ec140003a029e2c00c0,
  0x1a11c01da73de10050a080132d004abc810c8cecbc000608003f1066df880240800265013ad080806793d000c408079d90005b88042093eeb100000c800808001150800301014b3500100801ca309bb8c80720800d010b1ed08038080004905128080642c4678000e20dc4c008a27ef48000c3e8310003a46c56c0018080645d00b31c8030481c4400da08001c900ff28803401ed50035023e5b0000406d188000e080490301629480280802bf30592d4816e080d3970016e083b608321f1000304800a02b86000682f6a50002a08005170098e4800a080068302ef688050080017b0bc6d8802a01f3cc00e2080003d0800139072db1001e080035f0087848014080c205003b84805234ab9800441049e0000c0805e690014c880180805f47002888808208002a12252dc801849073400320800529054e8080160fa3d4003c0eb3d4003c0853a4000808065e30028cc802a,
  0x81dba300007880861cb8d401b4080094d0c068480622acd700130097b90016a53009c00a80808ad10004b480700800fb501c86c801802f49c00680800a3d1cde1c80be080009d080092f01cb9100062371ec001a0807fcf009a70814e28c4dc000e0801e4f10cc888010dc1f88000c08001cf072600806608012711683b4804e52e6a8008c0e0d8000181325f0004e0841779000284803408016d3015b348038086dc21000064805a08012b300101881c044f0b8019a0800ae50306dc83b808001f300fbf4800e03b2a800040800161020160808c82a0a8008238ae04002a059d3000680806439000b20813e083534d00005c80ac28f1c4009e080524b004ed0802e092724001a21c200000601bddc0034215784001a19d218002e2c77740024c33264003008003a9080073700780d0018048f54003008003e5003da4801e08000f12358488122,
  0x80009701b008805a22d47c001806702400400818eab000c3c80560856a8002455c5d0007808239a5000460800406c7f800800d3858006c080006b08001eb06ce81001608064a300612c8002185950002408c4de300002880360800acf06116c8042034918002208002f5624b64801802cacc00380800e7100401c806008022e5001324800c76ff5400f603bad001bc58d008033c0d5980003408006d91846088084080b14d00a1d0805412ca68001a02e53400249762c4005a080353b000898830c04cd600058af07100078080010f01038080360a10d9100000c800608023d501a1188018080052f076ff88002080015b02363c802e68224800080435e80016080147101f914800808003f1169aec805e08004c7005a3080484195e0005a0df77c001e082d6b90001b0803210d0e40076126360010208349150002948086080756b0001f082a4,
  0x80010d08004bd01a4550026049b70008202412c034a064b2805a6382c64005e473250007e44fcdc000806259c003408001eb019b54800c023cdc001e08004250181f8800c020cd0001e0b192400b003a3540022675990001808000bf0161a08002080015102aea480840800a1f002c2c800608003d1023068800c3263b0008207d51400020864da500017880700282d800c8082b981000058804c12be20008008100b50001a0800c061be8003408283df000060804e0273e4006e080026502f738808e2c6acc004208021c705e548836008010bb000eb882c40800481c9edc080540836131000468800e0860da9000094805a07a84800ac3d4550006e08001a3026b9c8012235c9000340cf5580018285d38006808002dd007b68801808119390016b8804e080071f00841c80120a8fea7000008802208004690154d4807408029d50086d480a2,
  0xd67644000c1e056c000c0800c913c739480280801d7100234c8006914538005424708000b408feae9000048804a250f3c0036080b105006ea8806a8f50ec0002812a40005e067d6400420800dab02d00080200806023000a40803403c798003608a204001a08000d308001a509335900100809bc500151880d20800e7d07586480c00215dc006e0801ee300aa488804082edb90000d0809a080ce9900026480140802db300214c8028034b24003e100002f776cf8804808021f50035f8803a08009a383f16c803008035650088bc800e08002770092a8802abb7b04001c080a3d50002c48002080ca4b000ea880600807f130003e88022080137b03cad480180807603004dc4806e06a0280046080275f02ce2c802c026c0c0060088f34b000034800c080595701cffc800a031a880050088c921000028805207d724001a5c69000066080016f38ba6c8034080033d08007bb005d3d002ab043a8001e,
  0x8000c5014f808354080262904581880420c7e5c005a08034f1000fa080720826d67000fa4801e080544900568080ba080063d09397c8082414c18000e2d359c000a04abf800302b5948001a4ab754000a09f4b00024080004f080017503f1f9004232a99c01f8278d8400ea0803f41002a608212080103d53432c812608001a506fa1080280803071031aa0801e0a1113300000c806008005cf08fbbc804a0800acfcb095080280800115018c0080020c2e6c0046080d51300075080240803edb01cea8801411990000540801c4f03de688088a3cde8002a08017b30e9f1c802008baa55000074800a081d8270001208008080033d0800a7500457100840800fbb003338801c08010250043b0807e0570b4001e288f78007819dad801740800301017ac0808c114068004e444e8c005a0ff9080006080076d331a9c817808021410934a48086080026903da5086dc08000c708003b9021319002a080232908e32c8008,
  0xad214002a08003d7067d5883b6080010fcf719c802a443008000608007790057bc807c54b394001a60c020000c884c9800600530a80006558b84000608736870000508076200b14001e080fb4d001db8801e24ede4003c08013271be214804208069b501aeb0825e08001b70092f4802a080052700300080301744e000020f697400300751ac0054080da7b00011c801003afd4002c0368b40012083d87d00008880427dc81c0010080035f00a3ec8210085d5210000e482b2080557900051081400806b1100031080480800bc3005740801e10000495aca7c801c08008c3003d74802648000029d2880c076080085d38af9c802a080003d18204080260800949173f84805408741830000f4806c17c56400be0801f9902c4488104080021d0145f08154074ec8015808022390488f8806008014cb0061a880be080be9f00074480a257d6f8001e0800623028d4c804408bd5bd000064802a,
  0x8009ad00eda880680fe708005e038db40164a4fb3400646b47bc000e087a5610000e0801e08dc25500002c802a08001c14763f0807206185c001e064e70001c024e88005c080006b095140808a08054b30003bc806408004ff06c18c8038080568d013fb48222045890012c0800b5110af78804e03babc00c408020ed1303148018080a7ed008934805c080026500e1d4805e0800043080010f1249b1007e0803bb900db84806806644c001608008513a06388030080543700ce88800e0802813021814806a04c938000c0803653000e10801208008e1124824801a88ab88005808010a501acb880aa08005cf005cb48052080037309ba9080180800b5d170d0080540800577186588800c597b40001e0808e7300024c8012080c665000f60824e0807b1d000acc804208004b1cca3c080640e386800360800a610023ac801a392f68004c08028810759c08012080a38700015c806662da50018c66af080186,
  0x909780114417c6000980228b00010034fb0020a0f33cc000204a6d8004208006550d033c8028ab7374002c1b4e44004608001cf03abc0812c0697c80008080748d012868802a1b7d84001e08a8455000068803a1be964002a0800337013680809c0857b290002e8804a2845640042080115f14641080420804d6b0013f4805408001af08001cf025ff500fc08003cb010dec802a181fd800a8080080500ec6883fa08036e300720c805c0bd254002a076fa80012080020908003ad0247ad001c2c8194010a1e3d88006a089801d00003c806c1956b40002269288001602a5ac00200806e15012f148010059d6c001e08006cd029b80803008032d1000c608048187d10000e1871a400f402becc01580800851002adc812a2de8080108080060700bc58813e084206500042c8008080018d02e75c8078080326300080c804002778c0132,
  0x80058105ec68802017ffa8005808000ef017688804a080d6ed0028cc80b82aecf40036085ab8003e0837ce1000044802e08019cf0011d08032080156b3506ec801608016130561608080080396b075da0801e4df3b400160f69480024334ad0005a4052dc01045c3114007c080157f0012248294027a8c056c08004cf00565480d6080071f008eb0805a0a0f06b00000c805008017d50a0c04801e0824a5b000700803a09346590000248002029e18001e51c97c001c05181c004e0800e8f0ce838800e080038b08006850042d500120803ea100ad68800c081395d0002e0801c0801159004ea8801208001390fb00480080807d4500476c802a08000471b42208004080e97b00013880260800eef08b75c803c0c2504000c06112c01bc1792dc0084062a34009a0f1d5800a4080011b09bf80802ecbc73c00260804c0f0032f8801c08003a95807a0806808071f50006d08130080153712e37082f4,
  0x807f390023c4805a080b2b7000228802408000490c828080c22355d400be02868001680800823026730804e0856d7100006c80020c3170001c3e2cf80006080045500339c8014a57aa400660539a8002a05057c00060b716db000008800c08002090568608054689c1800783061b8001008003d7b9f11880020803f41011fa4801c3d7b740066717120054608008db21e04c825875c0cc00086b8744001808202810000c48010080046301b9cc807208000891100a08078992c100006083755300021c803e1c39d8000a080030107299c801a01c220001808009850026f0806c080152b00831880120800a7b0116cc8064096d4bb00000c805c65138c002208006c50867f0802c080065b028268800c0800617083900814e03e91c000e0803fcd0024f881560800755003d7c83ae0340c000fc0b6f98007e0800a6f6a084c80b80c6c54006e0800083079700804c,
  0x8018ad17827880204ab2b8009c09ffb0004e080040708007ed00499d008409050eb000014802230000036bf5d88014048980004c1dc928016808014b70067988062083d9f90003ec805e26323800260bed0c002263b9e8000608053e90175d4800e01eee000e2080015b08002e301fa05016208003fd63e3e880440811b670044b0800c08070bb002bd8813c0800071030fc0805c080017b0230388048111de80040080090710582881aa080037304206c81760803cf70033988204027170000608be1c50000148078082f5eb00035c80047ca3dc005428941c00180807c73016344800608046c7002118801a0824abb0000c48046081452b0001f8801804da1800ba06ae840080086ef530001e4802413ab940022073338005c05aa6000ae084103500052c8496080049d520368803c08022b7102d20811a5529fc001202449800301c1268000e05674c002408064090088048004,
  0x80bfad007c2c80a22a6408003c08008dd05e830806e46373c000a08007550021c0801e081edfd000294837a0800fbb00217080cc0863c8900018881da081b7750000f4803c080010701d2fc80b8080102b00978c80065d4770007408000b501edb880040803b7b0011a0800c0800d690039a880120803c53000c3c801a080050b003f10801808003d13abdc0802a08030fb01e1cc801c0808dad000594802a1000035080004339ada10050080006d0f53c08034080f7ff00022880840839a4b00033083da0800e5700a604802208000a3bc317881500cac38003008136f90006a8807e080b387000d8c83c62e2570002029b13000241eea98000608058bd0007dc802e350520002c0801279004a78803c0800511242dd0802436e0480090c9f638003020d77800341bafe0000e211364001608006bb028938803208003350b24bc80343865d40006080092b0042c080e0d1930001fe03176c03ac083e93300005480d2,
  0x800137080026b090b4100360803517029afc805c08fd07b000034809a11d0d8007a080425b00206c832e5d85c802100800c311596488012080221b021e1c80480808c470041ac8060083f98900015c82160800a753db58880e4aa37f00008080013d019300800c0801297002a58801202816c00780d0b8c00a605fe98001406dee00024080092b003548801608001af188cf48014081c687001844801e097088001201b79c0018080146b00197c8012057f50006a0375cc00981da68c059e0927b2f000030800c0800c8326fc2880180805c47015dc8802c0f0a3000480800c0b00abe080180a52f00028be9b6000080a22f0007806f2e0001c08e1e8001408001cf0161c0800c02615800520804283007adc8056080063d070a08805a08042cb0004c4806603a798013811aed80144217b200022080079f00b58c804e099c000008080052f01a4708082,
  0x80239505d7208356087edf3000034801c0800761096564804a7145180040080c7bb008148800c12fb10002a5adbb4002a08cee07000048802c080007f08001a508f9510006761af400b208041ab0004208002513a3c002408042f1002e5481020800d6900b23081084fb20001f604388400180800c4100359480480dfe6c004e02e5d8000e08056710097fc806a05b2d800020801b25000e74803a023a9000b61843cc001e08006d308b53880540dc700014808000c59e99d081280800ae512a8a08282081a0230001cc8022377a48001808025d905f328802a08001af10a4b4801e3dcea80278080738501ad5881ec080483101ae7080a608000839b11bc801808003350389f4802c514184000463ba5400446aa7ac000a01b468005a080160f0029f48020080315d002a64811a022bb000760824cd7000aa48008095d94001e080970f00057880040270900018,
  0x804e2b000840805c0800d3d004c5880f00e20d8003a080c23f00015c80da084726d00028081120a941c0360a16afc0018080023b008f04801208002570136c8804a094894004c0f16bc005a08001df0800251009d0900260801cf317102c803c025b7c0034201354001e08003b3d6dd0080020ea644000a0a9ed800ba0e7f9c000e08000c708004a303eed901de291b340140a8580400220800067080017f1b7639006c080024104f200805c0805dad008b58808208001eb0accbc80620800761007480804e09ec3c100001480a2080043f3fc9a080c0095ad3f00002080c60800e177a156c800a080002b080003522e7810044081a915000208801603e61c000801c55c000c01d93c008e0801feb067cf8801e0858b310000e481220b5898007e0860173000154834608000490a5a8080920800abd00e2fc801c0800cb90b0ed4801203ed00001808005cf191070801e095ef2900000c807e0f0ac8005c083053b0007608100,
  0x80016108003df0229e1005010000a7841b8080dc0804fa500682880f6085d0400180809809000abc8062080215b0401d8803c08092f300103080280800815013260801e080011b18fb7c8026080259d00b9c8806c6a01c0011819deb000540955d6d00001880e60800b6501267c80244f213400de0a0988005a08046c700035c80160539b8004208092c5007284800208004fd1227d0816c08006d3d47e2880b0d5b128001c08000c508000fb07d4c10020080001d08001a3a1bd010124084dcb100028881500803383025308806e0800097185a14803c2eeddc005a08006dfcca7b082440546a800d808741f7000108802408000ef0800139017251004808014d5001500803c2b2ee800fc080314300363080c2af70b400de08008ef007850808e080100f001bcc805c0c1c0cf00000481000801a4d13d274803c02c4fc000e09432800281149d8001a027574001801c3fc011e0811fff000168826c0802c0f02eea0800c080e68d003cf88064,
  0x8010250033e8804646a2d4002063a714006a16df28004a08001af216afc800608012470015b8801608005a736785480120801b59003b8880260801b3b1352ec809a0800ffd0a540880304eb448011c096c1000040800d2108c3b8800c9bf55000120825b0500027c804205d5b800f60840d4700012c83de08000e9288c00841409affe1000018809c080003d08000434bf96100020269a40006749dd0000a09325b100000c800e0815fcb0008e080280dc950001401aff8006c080438b00b950801618f7ec000206bf600006080f9770001cc80360fcec8003ca66cd0004e08002e3007a9c8046177018001408000c7018f20803c080009508006490358490066080bedb00223c80ea08006a30021f880040807ead001f80803c08030d7003d388092042c2c00c408019b1002a3c83ce05e040005e051d8c00d8a1d30c01dc5eee2c008a6c8588000633eecc002e,
  0x138ebc00060392b0000408003a1370c988018ae4e18006602727c00360800fd3013320800604bdd4001808032a7009e1c8038080b5e7003c8c80160d89480074080010f0ccb2080c00800be101efa0807807ce7003fa83d2ac0018080430701646480c00818f9b0013a48330080003508007bb05ca6d01a4085710d0000b4801e08004bd5aa0c8800849f378004c080410b0009c0801408007eb02a1588030080665b0111b880060871e8100004480240852ec100005c800a2d3d5000264a78bc0010080e401005094800e052838004e1ba68400160800a1301d28080920807b3500bd94801e078b20011e69ac74006c08058270197ac803c08001c9008ab480087c5d6c01300800a39005a0c828a3117b0009016709005460d97140036178e08001c0800233022ec0803c08018eb08c7a8801208004072108948068080474b00ff7480120800d2d023230800a78dd040002,
  0xb0bb78042c08018fd01c110805008004453e2c90801c08003ad03efe8804ad6820c0016361e1800260ca3605000004800608000b308000bf0431010024080e7d7000c2880580afff8001a06d42c00600b8f8c7000004813c2580b403f6080445100075080c805f1a0001808556d9000110800608029050c9d1c80400802a97014cac802c28b48400640800a21018e04801e080305b0078a88020042ea80004080c3cb0033c0800663c51c00080802e070056e48082080018d9d3920832a080480700393c80aa08558f5000038806c5b3060001e081c2c700157c8058075a8c0002080130d021890801808001fd062000805a08576650001b4800a0608e8001a0800e2f60106c80760816f1b000a688090164148010a100003b0831d48304023eec0002080041908005110099c9020a9ce66c00d20800985002ba080248cdd18003a080127119c6ec80660800be9199e4880300800d014c9908807e31107c0050,
  0x8018d9059558806a08001a308001a501b2c500aa02071000940800655a0a65880a20800d8500dee48294082a3fd0003fc8084080004908003ad0606cd001425454c002a0801bbf0008a8804e29b0040010afb264001a0822067000098802e6eb11c000e08000a30b66b0801e0385dc007608329e30007688014080005308000df2bb7010048080064d0046d080f6080023900ad0c80222976c000ce08029e90bfc8480b208010030015c083680fa55000f008ac9d3000050806608070ed00113c806002decc0022085519b0000c08138080028701d7308056080063dc7180c8052052b0000500802a130005e0801011c040001a0d4f9c005808006b96d2abc801e0e3220008c060cc80166080064d0a32b480080821035000344800a080004304c698800e08aba0700001c801e02084000344f1298004408071db0002b08058ab7f20011a03120c0044080023b059614806cc26abc0010080026ba2630c8012,
  0x80109107cec080483d3530001202c1b4004e0804561005430800e3443a4009608011470031a8800c6f2a50005a3e8c54001e08018eb014ae0807610977c00de08018a70ce2c880304324f800320829b790000a4812c08002390094b483de0800c2f022ca0804e08010a5002abc802808036d101db8c80184fdc7c001e08f9347000018804e08003a15ae1fc8012115788001285878c0084080075701dfc48030068b44025a08009fd04f858810e2ff9a4004e0951b0002808009ad0018c0801a70372c001c08006fb02580c802a0800ab512e400801e05f82c004a08114f50000d08060080006b02de908004206208004808402e300007880300972d8002a080398b002bd480542d093c007802402403140800b29027b848082100001f844e608030080003b08000592c8801003205b16c0130080862f0002c480780800d3d3e331c801e080341b06b01080323bedec005a,
  0x501d000ba2cabec00367d76b0002e080b0e9005a6c80244adfe4003e08004438382b08016080cff7000dbc8012019ec0003e1ae79c07c00800d0f001a64821e08006bb2bcc58800c0800abd0016108058080001308004cd28e9c1000259c24c0024031abc0022c39270008001bad000180800125150380801c0808bfd00199880560803577000c8c8004080a3e100080480320801c13005ef080120800cb5004b8c803a0800191100f0880180efb3800120ebe24005a5e4430001408508870000c880640448e000200201e0001e027fd40006080675b000278802408004d5009cd080a61680b400020e798000520819247000174800808cadcb000044802498ff5c006a867cf0027c083956f000078819a02114c04b0080049d0a2544803a080067f8a90f0801e0800e7523a33c802c187b8c000c080808d000eb48012088660008203ef4c004e,
  0x3f999c001403463c000446083c00060351a8001a01c49c004e083bc6900014883340801c4515618080ba425094001808005090d404c801e044be0000649cdf400360800bdd0692b8802601d90c002a08005bf0b6ea880060811e5d0001e4805a03f608000c08128110007d0804601dc7c0062080121d01f120801e08001390bd0ac80ca080c5d7003cf080501bd9100034217ba80188080619d008fa8801e042c8c0060080065b05ee5c806c3cf3bc00520a500002be3fa35c05ac080823f00408c80e408007c9002ebc80960801c4f037f38800c080172700e9a080926fa7d4002804e5ac00080201c400100801381018ffc801a091a0a7000028801e022b14000c08c68c0024277eac000414e554000208010390357e08054127dc8002425f130002803b9a0001a0a034ad000014803c06b1ac0012,
  0x8003cb04d04c804a1babb8003c035560007e0812037000c2c813037f77c012e0245a800c49fcea00620082360007c08218800380800cfb058f18800c080265300ece0801e8738cc003c1cb434003a4828380048080e90b0001688014dba9c0000c0560f8000647f6ec0034082b17b00021c802011295400120800e5d42f130807c41ec980006043b84005ad08c48008c0801d8900e60080345e5e2800a2b73a8c00ce0801b23003a48804e37a23c00e2080887b0078a8800802f0680120086724f00011880ea066f7c002e08000bf016c388018033af8008c750190005808204fb0007e0801a0800427010474801e0801aff059390802a0801127095204805414389c007669a3c8003c08001370800175026491002408028490017588018080370100088883900800acf011e0882cc0b87e0004608224f50007448030,
  0x8001e7008b748066054450005c0f8c180004080002b059bb080ce388b94000642aa180028049ae800f06cf408000208005f300495480300980440004081889f00168c81220d0718000608005fb049e448046080028d4af0108048ddcd000062081d285000334801211d058014a0225dc00ae076f78022c32049001260216b400140fbdbc03be08007510a91a08036080ddfb00744c80960845ea10004f8806e0659e4002e080001d080058f0b4e1100480801145037680801a088cb550000c4810017cc7c00080800623047894807003732c007e0d52a0003edd968c001c0802f29006c848002263ac80042bec5f400b41f369c0006bbddb0000625f184002808002f5014154803e01f6d8004201df3c0078080152b1516cc802a0811905003a70802a158bf4006a7e1458000e0800d4f005dbc8010,
  0x59b770012c153ac8012c162900005c042da800e408800dd00008080240a1198b00000880960800ed500269c8022073ab800260d2dfc00d008000431aff4c80540844ca7000054816a08006a30060a080a023be6000060800443a2411c80180805df10216fc80180801223001c74802c08046d3007ff4802a080fe270003f880600800e710c2fd880b89cd1e8000e0802add0c9e6c8006326fb00064ac3e78004459f3200150dd03c004fc5f45b8003c0391b0005408ad79d000048802005b4c800ac582f9000249f6828001847e72800800c19a8008e01ee64008c080108700a024804816386400423afb10004809c94001de4b5ab4003608037a902e848804e9d8414007e08011d1009900803808018f5036df080240801357016c88800c04b2f001d8080006b08000ef0b7181017607775c008e080098f00a938801e,
  0x8001fd1ebbd88034080058108fa908008095f0000242334e800340fb6d00050067930000a105cfc000c08096d100a9d480300800101013d1c80260acc38100000880060800dcd1c34a4801208005cb003748806c080774b00d75081200802b8d0072508016080562f000b7c806608001c1212928808c0b768000f6080155f039ff480721b07f0000a2899ec0314081f79b00008c8154080fa0d0010a48140080a4ed0065a480160800b9b0052e0804803bc70008c0a70d6d0000088004057510000e6d075c003418870c0036080d2b3000480809c08006a111a70880060819b73001194804e1b67e0006e084e82900007c8054020f9c00948f8be4003ea9a9d8002e086a237000054823a080163302c478803c086dded000150801e0a0914000e269cf8000c2a86c0003087a8a000c008003cb08005fb0052a10024080016106434880dc23cb20000889fa700310,
  0x10798c00700809bbd00087c80240884dc000e081045d0028d0804e0c87075000004838a08003b914f9e0800c17afe80036d963b400b8064efc00380802345007fc48010042f54001e08202af00096080e068162000f6080179b0138bc8396081172f001ef88018af1ed8001c08002e30547e0802a0800eb90015fc802a0812e050001f88018084d080018080359900529880de5476140044579ea4004608142a90004f88024080285b01f50080240a8378002618a7440010ade824000c080049300641480a408002f501fa3c80580808f23000c24800208006cd02cc98803c0801d7b00df408028880d700030080025f0311708030567570004e0802e7f001c1480540809c7f0068dc80148fd8a4001e080f2270003c880160800fe90427bc805608000250ec6308034360798045c080d9910006308068837dc000e23715d4029408000ef0e600481a608d86f70000288048,
  0x811c3c035a2a0b2000486efef00246080026ba8a79c802e080545f000438802a0ba69c005a08000a708000e9026461001e08000650394bc8008080076d19e8bc8030080c8dd0065bc80168e12c800e04231d80012080e00500133c800a02295000c60808e8d000b7c803009d944005c0800119025c4c800a02a828001818000112f40d8801a600acc001608000f102932880123791640054b8f554000e080085101dc6080040cfb280308080ea430001d883101ac5c800c689100c003008268ed000324802a080033d00d9f881100e3f18002e080336b06bb8c810808fddcf00005481fe080518902c8e080089efa700048080134f002f00800c05af580010080010d0242e88018027b58000e15617c00060807489000e30800608407cb0000648004080254300ad948038080085f001cfc805a080011501e84881061f0c7400420806a6900082880140800fd30087808036,
  0x80048100b41880b00800c5b013558804008226b1000408800211fccc000401c22400362f2f200008080015d035930802208002c50383f4800e488e3000040801f4b002358800c080017b1195b0802608b124b00001c8052033120000607344c000c1c1c940050082eafb00009480a0080b8550017c48008bc3a7c005a0828c87000c58802208010f110b8ac82ae089d72d0000c880120915a0900001c8028080ab400840800ddb3f026480cc08000837bb94c8468080019101140c80d80803173001854807e080e8bd001368801a080fe9b000974803413d6940008084c1ff0002bc803a09082800a40cbbc0005a4fde84000a080bcff001308804408008e998111080480800e6b055b20800a08037f7001adc803805c5ac00180270ac002a0a2c0f1000008805a080146f13b7348090060de400520808b91000d20803c0810f0d0007f8805c08039950173f0809c080285105576880dc0890400176,
  0x80926b0001a8800a0800265a8a11c804a080036d570c208034080078d037938802c2d6e20000417e218007a0814aa9003034805208000f176e780807a76f04c00e2080025f080044300700901c4282ec003c008db3190000408042023d1c00280b07540060366d74005608000430800481038681015c048da800160804ed7002184802a0800a1f022c98803c0815683000150804274d1740006531840001e0801f7b000a4480fe3587a800220f29ac000202c1400046086172f0000fc813a0801655000a408078085850003601f45c000601e478004204bf44008203f4b00024483708000208002090a840c80580801c8b001374802a01a880000605586c008408006f1107bec800c07008c003e08381d700071882020801c1900813c81b21ab510001006dcb005820ba65400aa0ba8f800280800647003528801408026d50006808004,
  0x80568f0007a480144561e4004801dd44001c03423c005431a1e40014122cfc00640add3c003008b1b4500003c801e080032b0530e8806c08005932c0be0838039f3e000ae0858b8b0000d483d608000250afde8819e0d40dc004e08142270000c0805c0805f5d002b88800a5027940012055e3000561b967c00241ba8f4004c08008bf00567c800e05aa58000408001df011ca08032c45aac000a080eb81000378802c0801f85001430808408013d9001e88804c0800af1079950808021c6b0008ed27134011008055f30325348034624354002c08011a7053c24800c08f26c3000064801608030df003f3080200800b5d01fb10802804a8200068080384100be90800a080006b02fcdc8398080097700244483b80802419009f9c80505766c40034080008308000bf0734ad002616866800700801aad000918809e0a169f500001480040800bcb0739d4803608054a90006d88038,
  0x800a61006bd0808c06ed98001c08002e300cfc0801808000e9012f3080601a3a3000606d0950000e13e8b400a008029e9066a74814c578cbc0076242970002c0b751800e8194dd8013e080124745984c811008007cf0296fc80726f1ef8046c0b883000020857e750001648046093ea0000808161a5000190800402a4c8004e68619c004e080073754b73080980806713024ee08094081858001e08004274ff3bc80800800e751d5f34810e060b2000482aa7b0000a08111d3000d5c800c0800a671421dc80fcd74b7c00140b333c002e080113900e358801e0805e570063248014080003d8b4e1c8106080002f100003b13a779001425207000a6bca23400920aaf2002ec0c7cc8003808382e50000e8829a08003e500ea8c8094c4ba7400261600d00028081593b0001e0807208023dd00270c8042028a28002cb5eee00022,
  0x5aa34010e0a010000a80844933000050835e080160f165c6c80a204ec90001a080078d2d8e9480360804e53000bf082f2080478700453c80561adb8000180fa8b00048080026902a1c0800a0800727017dcc80120801cc9001998803c08307bd00021080182c78a000122edb1400080800373038774805405bd84007008001cf008ba480326178400054558d88001605e07400361b3d80012c5e0f98002c051b9001d8080008922dee0800c0812907000498854e0800647004aec805a04d19800580881f53000048800e0800aab00193480f60a5b00001808030950011f0801c08000c748feb8803c0802cff09b820804e0ca6bc00480801ab103186c803e08842b3000088803030e73800300800f431ed8888072076b340052080a1870016b08060080637d01a8b08012086729500006c80380800883002734801c08004b11abadc80140861c61000044802a0800301080045d00a019004c,
  0x100010d00e114803a179d48003c2c3e2000c20800a8500744481a20801697006018874c1aadc0001e4a86f4000a08000ef033e1080420800fd15ad95c8032080ede300326880180803e0900047880401d44c8002008013c301c268807c08000d3019020802008558a900032080520878f830000fc802a1f20d8001408035e700a7c08006080ebc10001f4800402c214001208771a30000d88012a66c74004e01cde800480803eb906358880441a96f0009a0dc02c0044080083f57a79c80464d1408000e13df3c032808041cb03248482e40da4dc0222645350007008005db0d60b0803c0be1b8000c12f900000617afe4004808bb3c00302960ac0074080435700372480240800923005564803a08023b10cdda080140642280028080be79002d1880240802d430008a0808008043a90015a08052080112703884480800cae04f000004808a080109111bef88066,
  0x1d64b4007a08017b32039808586080cd09004e6c809c084da1300041480fe08043250014c0806408005d1005088802005c7380018080ab4d002498800a0800b5d087edc801a080002f0800115078dc100220801855065f348032080366d00597880120914a0f000044807608000f10217c8801808005150800859002fb9003c084dae5000060800859195000300800c9d200350801602ccc4001ea6ffc8005a07455c001e08937030000a8802a01dacc00e60805897000298829e0801d5d00b7548056080060d00df7080040808f2d000198802c7275d00054047b1802dc55c8100208d5e7c0008008070570004c0804208014e3301d2c804801e58c002a08027b30021288010080d6c7000be880240822a2f000150801a09fe1e7000014801608004cd03e550800c03be0800180464280090081000f001ea8801e99fd14002035acc400aec08b30000a085e0c002c0800f670064f4801c08013d501746c8050,
  0x8001c9048e7c800e08031c3014f20805e31173c005a4792500042136e840068083a23d00043c8034080566b000b7c800c08006f1221d3c8008080035935c0b4800c3a5e9c00300da6740022ab42900054081cc4f000228802a080110b3dac3480080817a3b00011c803402808c005c0800f0b0160f480120800f1700a280803a08062ad001134801405240c004c13938c000e080100f006e9080600800fad00899080540b4d38700000881420807bc700657c80440805cdd00a73c81960410d00114080096b0333d880860800ad901336480e2080214f00dcc8829601ba4c011e081f279000f90802c1a099800162c03c4001408016eb04242480a00805a950002dc80c834f40c001c080006702d57c802a08262630000a880180800d874089a8802c080139d00f62080600805567000ce080100360c0000e08275630000a4802407df0c0028080063d204384802c1d46a401063bc928011a,
  0x9fd61700000c80920a30a000a6080107b3db95481220803749014b90853e0804aed000b94802408004cf0272ac829008e3dd1000044804e080015b072890805a080224f00c61c801e63e96000300840e91000500803a0801efd01e8648048,
]

theorem S0 : RSFrame.seg 52999846000000 52999846997446 0x410400000110500114000114100000414410114510104144140045110045050004105104505104451445510110544515014115145100555411414511144504110101114054015154514004504554145544554455444445155554105115145514555551144514155105554115155114555115555555144504150511105054541540041114515545555510104154540015515144104145154515455154041544515515541515454515015115555144414014545155545155055545145044515445114515114145544114504554055155115101405541545555504115501155455545544101515514150544515045540151115555555554114514554515114555554454514554455514515115414555155555550514504154515555555514515115454555011555544555115554555554514514555545504115155550554514555514515505554515515545554504505155555545555555505555554555554155155554555555515155555555155555545555555545555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999845991808 0x0 D0 7559 = true := by decide +kernel

theorem F : RSFrame.finOK 52999846000000 52999847000000 52999846997446 0x410400000110500114000114100000414410114510104144140045110045050004105104505104451445510110544515014115145100555411414511144504110101114054015154514004504554145544554455444445155554105115145514555551144514155105554115155114555115555555144504150511105054541540041114515545555510104154540015515144104145154515455154041544515515541515454515015115555144414014545155545155055545145044515445114515114145544114504554055155115101405541545555504115501155455545544101515514150544515045540151115555555554114514554515114555554454514554455514515115414555155555550514504154515555555514515115454555011555544555115554555554514514555545504115155550554514555514515505554515515545554504505155555545555555505555554555554155155554555555515155555555155555545555555545555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999846 * 1000000 ≤ n → n < 52999847 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999846000000 52999845991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999846 <= b) (hhi : b < 52999847) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999846 52999847 RSData.cov b hb hlo hhi
