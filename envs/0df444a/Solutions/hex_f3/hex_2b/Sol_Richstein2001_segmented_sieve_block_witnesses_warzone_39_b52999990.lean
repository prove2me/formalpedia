-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999990
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:47.044334+00:00
-- url     : https://prove2.me/submissions/455d139d-babb-484c-86a1-db34ece114b5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999990. Every even n in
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
  0x8b5bcd00001c8010080659300054c806e085057b000038802e0e51ac002c083388100028c8036755bd8002401f4c000484753100018080bb970047008006080089f0749b4806c0e6c8400d2080410b00ab28800c080023b0b2520828808004450189508168082be070000808034081bc1300142883ec494ec0001e0c77d4002486ccd40046080020b0101d0800208248f500021480a6026760000c01b7380096497244000802dc7c002e0e70300006b08b3c000e08009fd00189880101b3d98004e94bc8400204972e4004608000b3271c80800e080c06d004e04803c91b08c0076060f00001208003553a8edc804a8e5028002e037d3400360d1b80004ac7567c002e1fc53000ae13959c0048167d6c000e080052700564880100801d71002d7880320805a85002a1c8034160a4c00d8080b28b00060c957a,
  0x8018d905c680801203346c002a080069d00a1388030080c1cd000bf8800625d9fc0072126ce8001208010a3083a7c80a2080205f0bb6f0808e082401f0002f4854208006ad0041f080127d545c002409344bf00001c800a0802a7301c6508026080a9390008cc802808101bf000f2480020800b652113f0805a080e683000304802e0800047405d80807808001cd01ca70805008044db000730800a08007cd01037480e40a0b58b00000c80240804ffd00270c8038080052700c79c801883696c00128f9ed8003a080296f002454806e0800aed02bd18800c080a8e50002e0805a0a181c0030080122b02c95c8118080fbc500030c828ea10dc0060058d040000c0802c41060ac8802608024df001c0c80120800e5d01d06880289f8ad8000e0849e9b00007c801e08003a9126f5080700800ce50d8a508018080016f00c60080182de67000501bb4b0001e131ffc00c0022174001e080223101d6d8805e2fd774002c,
  0xd1e74800d6334d7c00441a557c020226fa3000085c6f600012080753d013204805803581403ec080085d0b5bd4815408013371081ec818e0d4cb000283377a0003e2637bc0034080030502b11c8014087b833000094807cc4f23c0074080023904376c80640804229028b6c806e080618b012910800a3f0edc00063e19300026100002b8b8994800408035b7062b148048081cb9b001dac801408010f3527d1480120e08c000c635aa34001802c3a40046080f2ff003978806e080029301a7f481c608003732ded9082be080003d201cb480723b0af00008038b60002a05f1140046080003b0708c080361a4aa400140837f5d00004c804c08003470359ac83600819bdd002304818002b104006203c370002204fd7c001add1148002a393b0c002e0801381026178803e7cf09c000c08340c90000f4801008017f31617cc801a,
  0x800a9702fc2880a80801b590039d8807808017cb1c21f8806008005cb060c78802a6ad934006603c648006608001fd8f67248038086ba3d0000648030080390100c25480c40801273005a0c806e080017b0bbdd883ba140c540270326d5c005a2205d0004e17695c024c0aa53400a20801c331a7638805208002090decfc8012080159b025cb0800c037ff8001e080010100f62480060800c110656708014dafab8000c084f2e90000508040080061f034b3080240800f4f39e478800e08003ad01b58c809a080a5c100bb38800c080062f0081608012080599f0013448096645cf0003c0800fa700682881bea2f64402400807ef100904c821a0800419006b88803e080af6d00026c801e0aae10006608038ff01495c807608003cb1234c88054067d70003c08004d5030d38800808024d9026a688046080a1c3000ccc80060800e9b004a708074231958000a0800137018d2c80423eda50003c0827d610000788008,
  0x4d808003c08000b3093ff08020080059500c710803401abc8002a08000e9050124802401a784005017ad04017e072a5001560b8b84034814285401f20802513013d108008085160003a080017b35c8748038080188f0025f48028034d7c00360836d430000c08128931db0001e01b64400180800fb301e3bc800408000255fa264801a4bcb680010250cc800540803701046e0081101fb9e0003c08001f30106a880340800223240f00807acc7e4c00040427a4007a080038b005050805415ef48031c08006df003b10803e1a9264005a298f00005a0800b654106e484c0087962d00006c800e080591b000710801208405e9000154801c6ad5d40006080db1d0001988038141298000408020ef001170806c02e2d80074090c89d0000108034080121f310b78803e6c865c004e034210002a07b85c00300699ec0022,
  0x8f4615000020859e0805c09000ce4802008009d901100c805808017ff00a44c800e08497e300012880184d81f8000c1dad30017e080742d00240c801a0804e79017fe0800a080135d4044cc801e08002ab46ebd08060aeea300080080058f054f50803406e86800060811b550005dc81380b8dc40066048ba00006080001710000ef1a31b5000e0800503030cf8801c16e3c0007a080240b082a6c803c080871f0002a4804e080137b0010a8802e081946900063c803606a0b000ec09653800241362b0000a08000e323cf7c815c5e755c006209ca40015c3e83a804c801d3c8014a1ba0340016033168000e080159b0071bc804208022910006c880420806b27003aac804007431c000e08004fd005f3880de080017f1d1dac80120c4238002e08010c120a5c480422895d800080800337009fe8800a08005090330fc802c12bad400280803c89017f648030169e3c0012,
  0x806fe90091688042080019901b3b4801e08071c9001338801e08002e382b0cc80260daf00013008007db2a432082b402495800b403851000b806ed60002c0f5f38000a41e794001e080023b00b7d880323939f4001c028cbc000c09360a300000c80c035814c001a141d1000940800709142a28808c48e5100010080b63900093080bc214bb8001c0800a9f1737c0814c1fe5980318082a8db0000888018246758016852818802ac0348e00058080003b14bb30800808001eb155b60801008193df000540803612fe4c00980805f6500035c803408014b72e5894810411672c0006080031300cc28800a0809ac7007014800c0800e8f511a1c801e08026c90ddf40804808e872f000030800609852c100000c8006081fe13001128801e064f44004208070a50065b8803008231d30003188014080409100e210804c03f1080092080917b0037dc80e4080007f01fdcc8216,
  0x45b0c4008408012c100302481be08041590167b0812c0804165000758815c080042d0834e0805e0801a3f010e9c80661b0ac8009e7fdd4400940eb35c00c20806b5901327080100800acf068f10802a0800e713ea6e480060800185d5a1d080720801ec50013d4805001bc14008e089b845000030806e0c5e6c013608005ad014d1883380803a5b010288806a047db400f608015c50a9b78804e0802bbd0009cc801a080ab11000c8880420caf1c00161b3a08001aa6d0cc01262a4a78004608003fb00cd5c807e0b4e7000f6080b50f000b1c806c0803145000a4480441dcd7401b6d8efd8001e11e7740018080b4c7000bfc80a60801421060a2080740805c87000e1880760b7a440062072268004010fff8002c22e85000ae08017f500662c84b60800de7004408807c0807835004110805608003a9040e4c80460800065080017f1128490002080015d011d8c80ac1fa4cc002a,
  0x22e0240012043530006607728c003c4fb2dc008c04079c00420800ce5001e1081e4b947c800149e8e20002e03dc2c00d44f4ffc001601dfd0000606db54000c08000c508001b7023335001e08026dd09f3308054080738d00733882ae080040f01fd9c803a082b0e50000a8810808004090738d88002080457d00269c803608004ff535888804c08020650015c08024081dea5000078800c049da00042700074003e0800cb3056c2080d6879c0c022203075000da0803dbb00c16c802a08244bd0001b880ca196bcc00b008001eb3991ac807e1a8fa800d80800aa9019898800c080e0b7005470800a0b7a74003c080422f0021cc801e08017c900a158801a08021c700bce4804c084e1c008a04b738005c09103001fe0775f4019e82a6c80040080b569005958804e129774000c08141af0002dc801208007610030c0803c082409d000708802a,
  0x80222b0089c080120bb93c002e595a40000208130270021ac805e081d33b001200801a3841040058080006108002cf03acbd005690d190031e033bb400fc0c7003900000480a63dce300036032814001a10e410004e02fccc008eafe948048009504250000188042080644900069c8098080010706a52c801c08024a1042e4c800208741770000288016080012503485480480802af1066b4c801208086b70004f880080269f8000c0800ef90057208016097857f00000c8024aac5bc000e0800745319c3080049d04e8003817f33800b40805cdd002f9080b803e4c0009608000df02dabc8164080051500e17481f203ee78000c8e9ff0019808220f70009a080300800bcf003340800cb586b800780802b310015888294080025908002f500ca9100c0081b1cd0002908054025c18007e0f0c5c0004080010d167a54807208003d7092100801208000650d3eb480366013b0004e,
  0x8001512cfe8c813801a8ec006608fa47d0000608002027e54004207451800161e2ff4000208a238b00005880060346fc00ea08068d70003b880ee08007796cf834818e1f5d100142080e07100084c80980801871001984829a0800ae7004ee880841b9820000c02d4a800100800d8529d3a880020369a400ac0801d5300bae4801408130b70000bc80e20b09a0006206193401080801da500100c800a08000f1025ae8802053313800a6080033d021534800cac96d4001e08175330000a8806c0800b3f0025808072047e74005a080030108004070059b900060803379007314803c6f9834003c1c5624036e990550016e1172240046ddf5c8000826fa28002e16b8ac016804494c007e080529d000630800808005d50174e08064040bd8005c60a820003a0e3964021018fb64002c0ef6a4000a24f9600050,
  0x1fdb400010080128f009660803e1c1aec001c0800ce302dfcc8006537de0002c7055d800820800da31b618c803ca0af7c003608003fb00c960827e80ab24012002cf8c0142080011501b4e0818808021950042d081480847ea30003c0800c18f25800b606d624016208006df722ee8800a0222240072133e00007e6d9b6c00987ad71c001221fad0007c4d9d7800a242f60c00180800c317a23ec801e080007f0391c8800e080025767dbcc80300364ac048608029a7000f80817e080309509dfbc80180a416c0044080ce21000184800c080184d07c00c80ee14f3b8004804e588001e02964c002608080d70065c080340278e800060814cd10000b48050121894005802046c0072080060d08006bb00343900120800a7f61dc94804e086263b000048800208005092ce8a480120800a671d3d108072080047f00a13c802e08018d11642b0814a,
  0x8065ad014e34802a0391180022cda19c00720759600098093115b0000108060031e7000a0080071300d4d0800c0801ae3003ac880a2089945500002480d80800e2f04ee1c837a08024af087f5080de080055d0053bc80842b12e400100811d77000654802608005d101c1c080180668b000460867a0300009c807432674c000608017f5001970801808003ad1d40e0805208001f301f11c802a0800097da6fb8800c08019c7000ab0804405b31800ee3088ec00862d7f600168153f70010808004930a4780802207fcd4004e2369a000cc409608005a0bc58c00a89129b404ca02ab50006a08029e308f49c803c082c5cf00008480061779d800260241ac002a080074b00ea88805a080036d006d248084809344000a0800679002d48801212ba9c00020800971008380800c01ef88001808007c3055df8804208002230f0be4809ab35f8000e0,
  0x3dddf800cc7f51600076086e33b000024808c09403c02407d7d5400160802a5504b69080300802db3095310800208002b379ad74800430f9b40116074d0800521b7f44041008005bf018f2c8028388a64004a117ef00018080d2a3000400802e5f366400604b516c0036080018d00d6c881bc0c690000920b93365000004807c02d3cc004208000f105b6e0807201b02400623b03f80058ab75a801ec080f4a30004b080320cce840018a6667c0012080a380006257554000a113ef8007408014210025908204080363500c9b880fc0a1110019207174c00a6100001db14e00800c084beed00004880241c6fe001260c5afc000c0801a11001854806c3564e4001208000a7080010d0567c1000c08025d900073880480809f050004f88038080e143005d9881667c9dac003208022730032088024038c30008a,
  0x80025f0875388004036210001e0800b23033f3c800808000ad0370dc80588bf11c00020805e45002210804e083c84700031c81541285ec006608017cb00456080080800b150047508066085f6a500017c801602809800603ac0f800b008026dd0042988040091db8000208008cb00373c8090104d8c002808000b3080010f069145003802380c005447f43400780800b6500ad4480540831a9b00007480c0052ef40016080059919ab08803e2a2384007c080006708002090266ad002a08015111c872080020b061403a008001d3080046901647d00da08016f910455880e2080a4750039b4804e0803be1000dc880060296f4005c080025fc22c34801808015d700859c8042080b443000cd0810839af4001143afd680028621588012e01ace4006a080158f004e1880c008379cd000438802aad6f04004225bb40000c08078bf00e08881040800709004e208030080074f1d6bc0801e087106300005c8066,
  0x138498005008002c5009cc88022080629b0002dc802c12491c0030080105100cf94802a05df580010080035f080049300b32901a00801fe10237888024089c40900005081b0050cb001b60800f250ffe9c82bc08000c125c68c802623b9600052080186700b61c803c080e80f000c6c803e05a838002e08000b5080045d0517a50048080086974214c80121920d800740806155007550801208015650a235c824a08004cf00346880360801ecb01107c803808318b50001c480a002832c00020801345285d488046080017b08cdfc800c08000290800035162235001e08f616300001880bc05ae600022080327b02622c802c0800265080085f007fc5000c0800b5d20bf3481ec1b6bbc021069e2f4003a091680009c55e318001808016450c9eb8805a0804fbb0168fc802a3840f000140bed480012080034732bdbc80547cdc3c0034467dfc00c80802897028cb483ee080002fd372c88168080147107d118801e01cc140062,
  0xfb500004022ae8002c608335470005248034610d64000e080016702f6b08006080a2af00017c80120800b6f171ac080825d9cfc00a4036364005208042c5000450817c0cc6e8008a0803feb0003dc809c0800f5900225481ce01f630001c0818e71000558800c042ae000140803853003d18800a08005cf10f20c808c08006f1030b74815408141070000b4803e2993f8000c08002770096108022080050904ea2c800608008dd1d3f408062081f5d900099480460803a5b0544b08012c54504000c0800469006e9480800802aeb000f64801c08051c100366c80320800971004eb8802e2648c400e40800371010d9481a61636780166297d14003037c38c003e08015b500130080280800259080033701d0d103260802beb0097e4805a08075a70002b08006480c64000a01ce9000d2080009d021834813a0801997198238802808000c5080040903652900cc08002ef1252b0804e081004900012c801808000c105367c801e,
  0x168d7800523c9a44019415790c003408049e10164f48014617ac4011208011050f5688800e08098b100154481000800bb901013480240af35c00da08000df23e5208124083a195000258806c054c0001820a8de401c2080010f12f32880780873b0b000068801002e60800147054400016080136d00d38c802a0ac8c0008008002238505408012080371b007abc802208cfac7000048800608000ad080014b166f5d0044080164f00190c802a08006c5008110802808000250800067134ca1003c08416b9000168809802bdf800eeb94eac01980802329006ce482e80cf44400de0808e73004da0803605d93c00fe08049b50233c88012205b34005e080d20d000198825808005a700e508805a02310c001a08002b30fe600801e02dab400180802479000ea48024080884300076c801808002234d5e1c8024080f4a90003d4800a1ded400002080142f004514801c0804e8501cee4800e080035f080048b0074f900b4,
  0x8002cf00e364823a266b8000200800623011d408012083e8c70000ec802467b7e4001e08004b100884880885fcc58003c046a10005608000250812cc801c9503f400500802f75061c548046080010101c800802a449cc400200810a0f000164800c0800ffb001bac803608013d9004fe883062b039c028212c23800280808fb70001c8801e0800359261c2480062c0c4001263db5c4010a2eee60026e084a6ad00018c8002080021d00ee0080220800d3d4b0d74804a0802d07011618800a08013f31a4c5480d816ebac00360e548800248907900006080050b008de4800e152938002a09d6dad000014805870f20c018608001850733c880c80848ce50003c88216088687f000074816008002330c294c80142c38f40010080003b08000532cee6d002c6a8104000a081ab9f0016c88060080063d006d3880266ba824006a0816f61000b28803608006a1002fdc81ee1467e000b4,
  0x800d850010d4800608d1b0002008002f5026930800a0804b3b000654802c5ba26c002208005fb2c0460801a4f5ebc001c0ee464000203bd50002208020510008c4805a080076d012858800210e9ec000aafef60016a69890c001246ac08068a0802287004804805808001070f4e3c801e0211680092091bc7f00002c8006d8e9c80058cad4a8009209f2b400fc0800e3b0114a4808a053398001601da9c000c0803571003cfc807e0808ab50085f8803c0676e000061dee9c001a080138b01a7208016080ff070043a480500807faf0006ac802e03b388002a08085a3002ea480300803a0303810c802a06e190001802d54000380812e050004108040081829300015080180548a0014ab94d2c013a024c08008405e850004054e130036c0816403001908802ca3d320013c7dc2f8009e080013908006c500e6d500dc,
  0x6ecdb400da0826f6500069886e4080033d00554080dc70291800122c9cdc00123dfd40001e080040705c754805c56bea400220a2fd8000e0c2f5a100000480a01d555400022d6fb80090dbe07800240d64c0001e49a9bc00520806a3d0004208008b9d610005808000650274e0802a0814183003804800810127c002208014e700b8f88020abd3b80006116d2c0022ddd61800360a2f8d100000c801a4e692800226a602c00180803ec90007d4804808003e52df81c800838d32c0028080025700b6ac802408007c90052d480925994880006080002b1b56d4805e08006bb08295080c60826d8f00039c80060300a8012210850c00d608006f1018e8880783ab8b800120483b400aa08003730058c08516088b8c017208092570001b0802058a0f0008808017f5023be0804a68ad2400460801afb0023408012,
  0x3bb2e80064080667d0081c08036082df6500011480c21861d0005a397504012006d8bc002a0800dab013dd880285cd49800447aee500048a75420001008000d30892808042087414008609a6d000727e675400420800eed05a6f880dc1042500002082161d00008c802881dc74003002039400420800d3d26929880503f8048008208004b1007d048018080043f0072fc80c001cb24018614692804e601e33c0008163c0c00460810d3f001ad080081c8a40003c8c6d88001e080009508008bd01df75002208002233fe4a8800608070bb000b0480143b61f4003a082a23f000060805a53c1b4001e0c2a30006808027e3011f60801208005cf90165480460800679011670803652253400e00844cbf00016c80060856a110000888030080166f000b08800608002e700edf4801608043ed0005a0804a0c8cd4006c08074a701b784801c,
  0x80a97f00154480a608001750c99008348070ad004a65f710c001c06db840020080d7bd0023b4807608003a93954c0800eda827c005a15845000300869b0b0000508004071a78001408000a7044260800408078ad001f3880380800233080024b00f6c9001e079cc400220800509165ca8801a080166d0093f4806c05354c001c9e055c002a080078d07b8108060080010f1318508002115e2c002a23ca28003c08003d10787c0804208014330107248052080018d08002d707672900480d1898002a1be49c002c03d1b4004608003cb0ca890803c118f9800cc08001bb081540818e080033b005bcc800c34962400705c26bc004a0fdda800040804b130007508062080a98500bb1c80b8080010f08004eb017ae50086036cb001327af59c04ba020b38005a11cf04002c080425b000b248016cef040000c08030e500361880fc7bebb000080806e0000c,
  0x9d6e00030022d40000211bc04001e0800a1f05eb80800408000fb16e288806e08003d711210c804808024410035d480180811c3b00331480060800d0300569080040909ff300001880180251b8002a9b832c009e7db8f801bc4dd010007808001c100dba08058315e70003208cdf7b00001483883cae3c032608000a3245bd0802819212000b408013f30032288030080def1000af8800208011fb0eff24801805122c005a8cdef000300801e01001f708010080021d01dc70801e0802a5f03c864802a03cd20002a0806b870008f480420c1d5800aa02e8140022082715100057080bc08c6680040160188001a44479c0016082033b000288813227830400020800a9f0018b080280800059080010d0526210020236ba0003c10e818005a020054002406823c000a080007108000bf027be90042109d94005008023290108ac804e080006b05e0588066,
  0x2abd401da0800a850827d881b608015d71d19d480283eccdc001eca1cd00030080015b7071f0800e0805ffb000fc4803a08000a30b7180803072d26000083986b0003408017a50a00c8803c080089b05f910805008000d30f66d08004815478001287f95400561b2ae80034ae91b000de0800281011a84830008009fd00a884811601aa38027a08007c959c39480980b7434000401b534003204e3c80042146d1400300ee6fc000c36634400408cc43c00480447b4004407156c0010080607300fa2c807408025ab094b4c800410a01c00147216fc0012080028d442868804202a13c00780801aa711ce6c82d032cf9c002208015652a6330800c0d7448002408046cf03d770805c30d3580058db94f8016204a0ac01700800e3500290c812a080013d00cb708066080c55f00033c82281e7a64014a,
  0x80099b05c400803c0cac98011c0709f000d6080009d05439c812c081515100090c835408007510f9174800e0801b31003e78800a82719c00746421dc0010083ef6500012c800e3904d000400a719000c8030bc0002808742f100003080020800527013b14801c08134bf003f6c8002af7b700034117288002409120000320369c4007e01d5a000f008000fb010ac081aa74050400be0801c3301bb70811007bcd0001008023ad00111080020c84ec00121bc3b8002808026c30aa778801a08059e30017e4807863a694005808cacff0000548030080002f04f2cc804e0800aed2ad69880aa0800a63185c148270085dd2b0000a48046084f4800661a9844003006bebc00380800dab08d72481503b9f74007c033264000c080160f02664c80aa4a733801d408251c30001a0801e5a3dac006408001eb13f1f4800618fdb0001a,
  0x8008290020d0809e033c2c028065bb9c000227c3b0000c0806f8f001df8802a2c650c001e08098fb0005188004081122100024080508875a000341033f8001208018e5000c5480485431d400083e0824002a21f020003c2e4d9800340823a8f0000c08300519b40002c080150b0f57688040142938000c0800f670e9250804402952800046f18c000060800fd1014e44800e08008dd011d5880ba0801ca50a906c806408036110067748018052fec00260468200138025610006044825002f80800a571ad0c081580801e3d017f3080d20a510c0012255f0800361fa25400040802c87000e7c801ec28cf8001808388370001f88002080585d000874807e774ea800480803dab01b928804208034c900047c8042080b173000350811e081fe4f000474814018e3a400ea0eb340002e080044fd118ac8054080026ba548b4801e,
  0x8001eb04c72080400801a87000c60803c080a0b5000228806e08009e351a03482160806409001fa080723cb90c004846bf5c002808186e50003e4806204aaf8001008027e3000af88020081e9d70002f880a0026a48002008395d10000e8805206bf4c001806da7c000608005d500acc880a808010f300823881462e6e94049861f58c00101771a4000c080033d178d948006311508005c0800119290db08016024dd4000c53f8d40060b1df8c004a067658004c080317f001c20801808004b1283290803c0ecd18005a08024b504df4c800e08044bf0029d88054087380001603c15c00420808f4b0002d080f2080efe9001654800a080016f00c7f8800c08019331671c0800e0803341054b9c8048082b3d900026c80ae080277700078880580aee2801ac482650028c080044f076f38809c0800493003420802417a3480044083c05b00025080940800107080013d0fc919021c,
  0x80621d001fd4802008088190006f4800c0cd23810000048028080e2f30006e4803c08001b10262d4800c0802e030008048026080d7b1007330804e60ba94011202abd000380d91c0001c0826d290000a8800c0800011080005313f0b100aa080292105eb6481a408046a9000c9481084ba9e4009ca02364000a24c3180090080289f07597880062005bc001207813800320a81b4003401c6740134080043f0f4db48186025a68004808003ad07398880660806f11004dec808808006854b2a3c824e08011591646e0801e080069d01f21c800a08115cf000150802a5d44040036080319909fff0801a08055fd008e948076082530009c08980800c61785e400960801a7b0a4f4080202f1a000024080016f080090500cc89004608059750025bc827608000fb16404082a208060650008248024080075502434c802202a810003808001cf02da0080660801f910018348016080064900d6988072080060704d91c8002,
  0x808ef7003a5c807808003ad0279fc800c11070c0114080010175044480140807e2900c50c813c02c82c000ecaa32000880800b1b0193b080320b00e4002408019150ac77480b4080a6cf0001cc8372030f08000c1c98400042080972500076c800401a64c0060080031300846c808a080587b000ea0808c048da800340277e00044033508000a0e1da4002a15a9500066080247f004b8481a61ad5a80088080050b050c58800c0830d43000150802a601e6c0062080a207000188803408662f900003080ae3ccb1c007e08009ad039e2880860801b410014fc81e60804eb300f98082ec37cd88000c130cb0007408024cb0581d8800a0801051000e4c804e08041f900b3b880020800dcd014d3480040802d3b012eac802c08885a300002c8054088bee90000ec806608064f701ca60804e704f6c021a080004720805081760cab6bb0000048010749154009808059b300ee3c8010,
  0x1d22c002c08011d1006634802863615c001e0442e0004e080228700078c8012073320003203c1cc05fe08000c707b18080f6286b6c00305a44c4002a08072d900cc60800c0801af300b0e880240809b95000480800cbfa018000e080a98b00b4d48022b12898001a08a95c000401b2f400320befa8000608136490010fc8018226a44005e080c5950024f0805039119000460804a5d011bec80c00800ce306b9dc801a05fd70003a6c702c011c02f1dc00a80800be101ee2480ae0801a2f000e9880760837e310004bc8060353d3c04ee0327d0009604f20400460800185530b3880480800d8700e748804208000df64a9ac801a0801505005ad0801c083730f0003a880025d5c2c003008000950298fc80460536e8000257503c00220204c000480800269a28cd0806608007b5013794807a0a2f1000300ac31001a2,
  0x800a310172148008080023301450c8052097518005c5797f0004c08007d32705e88032080c385000274806a08070190109e082360e9674008a08006a10c0b60801008002330090c0800808036ad00365080100853b4f000150801e169b3c001e641628004809b208006608022ed002a8480ce4755a000042bfed8041008002510800841006699005a0b983c005a08001e702ac70806a0340a4003c080030103570c805a081d0bd00021080b694898c005208000b5015a808050080d315000e20800a08019c7016704802a28d9e80012082d74f0002c4803e08003a1011308800a08001af0c3504803c0966fc000e14e670001008003b90083d0801862a1e000020eb03c000a0811ccf000bb8801208026d5028e6c80541b1464000c08008ef003d5c80601d1b040012af80000054040428004208001c90090e4802a0800125b3cb808008080357701813081b008007ed00c8508046,
  0x800a3d6332708014084f3b10002188010080157f019f38803c0876a95000030800c08001fd019a28800e88b3f40054080082101619c80660800a810118788300080eccf004ce8800c01a1d000042b5af80006d6c3ec00a203d968000c69030000360800cf12a7e54807a08003b908003fb007b21001e125354001c08029c30416ac8002d4262800640800a7514b0e08012080095949dc64805a080035f1c3e4880b008007270b381881aa08014bd0054748028080006d08000950ad37d003ea98f68000c08000dfaffd5080100cec70002a8a063c00ec080110b00ac7c81ec03b6b400c00a1684006a445a2800c80806b8701b9e880b80800623009ca88008cb4008000a1289640054080610f00156c80ba02a46800b6090105f00003481006cd1dc0032156ce801da08054610061b480120800f07010db08004028f680090080136d2b5f1880480801df9005c58800c18ffc00012,
  0xd718c4001e080017500b0b880a40d03c0003608054910039dc80360817cdd00014880481bd2b80058dbd338026008004551d1488800408000a308001192c4ea100140864080024084f205000230801e02545400280800097066a4480c6080028d019338806007c518002c0800d8d1a23c08036080614b0017bc806608abbb3000068846008001af06fa3880183ff37800500835f8d000698801e080d9390004048024aad4240006ba52e8004e62623c010e09d6b5d00001080461fa7cc00060812763000d088012199a7c00060802185096b58801e080312100078c803e95f6f0002802f76003aa43de3c0106080055d010680800e0884c9d00001c80180808d7100065c806a08dc0f7000060800804dfb000284e3f0000060801e950680ac80b083cc6c0022080c0f1005a308078080b37d000360805c080416b031cb880520800611552dec8044081d9400de96574003e8,
  0x3ade8000226168c004e12f6b8020a080b9a7003d7c8064080016f00e04c80da081314d000d588196080fe2f000594800608002594c68f0806808005bf1e48e080d20802077007174809c0ec7d4003c081654300024480181aa67c0090086a0400106cae240018080074500c93c803c0801a8702fb148018080015b042ef4800208b76a900004081cc080006b08000fb045289021008056830146e88006080033700a77c803e0811fb30002808016097cd2b00000c818220a97000780802d61062260802808013bb00c9f08002025544003608006413e402080220851f1900018c804808023ad0b6ae4804e08002410800277052bf100360805f4700fe948462080010f01b60080083537500060080149f0100708010080067907c9b0805a080082101194c8008080032b0464b4800c0801c73197d1c80240507bc00185c719c0012069dd8003cc5a3e0010603bdfc032a080040900b940800608031c700b1e480660803a0301cc088012,
  0x10073c00d80802d7100067c80fc0814b19003874812a0bd15002b2083bc8d000384837208004e1007ae8802601aa04001e0802141008980801608038d700a584802a0da100000607dab4008a3f70e0016e023d6c0026a6d348001e08d929d00001c804208011d10043e8803c0806a6901d18080220f8e8c008c0801d9900221c8012080af75000a00801e08005090100f4802a357d90004e0801c271a665c80220803f3d0016b08134080d6bd00068880f008000df20562881cc092396500003081dc08003470043d880d60f78e400322c76e8001208004a308007eb003b9d000a89de1000141c7a28003c7df8700058080013701ae20801e01a6040024794afc0012083d55f000048807408004cf1203b080280800301403980827c0d06c80068080138701f8c8807208000e371ca7c80120311f0002808001a300aaa0806608062e90024fc8032181f70001c0800dcd0011588030,
  0x25a724000e2f71900060080654b0048d080300801e8900a8d080660800a75355e9480a00809f3b0006cc804a4dcd50007608005271e042c803c08005b301beac8096080230305b920801e2d47c400260f20f8003c08003a101f360801c08029ed0664f8800204e8a40030080191b000c34801008006230143dc80260803d730035688046020f340078347d9c001a08031c3025ad88018166f28021a08001c10140dc823c08026b3043ba480820acba8003c0800f6b011370801408474fb000178801208defa90000148078080624b000dac803c08003292b2244839a081d63300079880620800f95129094801c080175d005b44801a938c38000621f7640016080005913df40800c284988001e027c3c004208009354df418801208146150000fc80386bb63400a0080042704b504808c81e29c00cc08001eb0396dc803c02675c000a0800517019f68808c080283d00f340806408016750119e88056,
  0x8025f9000660800808014e7002dd08006027c8c000a0291900006906e7c002435e0bc00505db18c00342f6c34001a4b1160002a242354005e0fe610009207466c00360793c00042021304002a08608f9000038802e0896d9f0000cc80020f408800120800617849e8480700800b2d02027480263603e8004089419801860757bc023c482ddc0046080dcbd00208880fe03469c00ae08003f12cb2b081500b5b70000a0db4a400a40957e5900003480060d92e80114029020016e08009710024a480340811b150006248032080007f01f4d880d00e19d8001e01f0a4001e080a11b0001e08062099dfc00040813a81000da4808c0800ae502e27c80c68a11f0000408050b700a638804205553c007804313401da4ded4003600802831000a8080b608005d51563dc81a808033f100066c809c,
  0x802231108e70800808002c56aa5a080dc08004cf00a30880a2080031d8d82a4805a080017b29cbb0805c08062dd01e87880060a16a400f608007ed017680802808013d50049b0801a0801625000e24802203802800120817bc002002804c00180806a4002ada2cd000a208027af03e644801e0808f69001d90813c69181801e63265ec032a08002c563b838802c085b200042128a4400720bbf4800780800c73003d4880225f0f4c006c08002bd00e754800e080217d0034f082ec0802ed3009bb880780800a391ac53880140812dd500322080600826cef000560800608008290fc42480100245f4002c08003b300739c80580807b4f00177c802408029470139bc8060031ddc000ed7f6780066ac0864005a057968002804c06800aad084b400a2081af7b0009a0805a082b0850003c48030080069d005c448036080121d00e3e0843c1bd6f803c201d4d40022,
  0x36f98015a0800cc703656480322aceb0004e080ada10004cc8012bc1bf0001808000b31b55a0800401c06800a4080259d0089f080940804a8f001428806603d2b4006c08017bf05df0c8096082a0a7000d988080555b080024056c900040087fda100003081a48dc07802c00801bbf0121b880e42b0840002208080470033fc801a08027d10043a8800a4c172400900251f400080800f0b00100c801e0804db1006548804809faecf000008815c0805a17008500803c471278006c080005302dcd080580800a6f001b00800c0b5c980036083105d000054801208001c1080023901b4f900060f8a2400fe04fcf0004cc8a8280014041650000a080010708001670129b5000c040f74008c5bf48c024c080014b00ebc4838817a0cc0056080088307eb9881240287d000840800dc90021a88032751dec006408001510e56bc809806466c00120cfdb8001c,
  0x953efc0046075a20004a0bf9095000004800c08006a3059f74802817037c000e0801997004018810202018c004e0807edf002f088408025348013802a188006c235e7000c6080034716153481fe08029a1071ea88030053eb80004080239508316080020801279027cd4803a080006508001d302d4f9002408002d7411ba08006080098f0faddc80600801a9300f744801208003a900a470802a080950500e5748018291384006008001cf010824803c08031c30035ac8054080d9f10005ac80540800823003ce4802408006fd0097bc808c068684004c08005990223bc800856abfc004808041bd0026d4805e08391d30002708030032c1000b0021fb00054dd081800baada9c401181fc92c0042725dc00666083b26700054c806601fde8000e04fe7c000608009e3007b80800a08038b701c0ec8044080024b0780f4801c0c5cc40002081c05500008880280ad7480038,
  0x8013070127ec814608000950e21a8800c01fb10005208d06c007e902310000c02ce38003c08148000121f92e400268a4d900202080cfb500017480f8080004709cf7c82580806265016594805208003ad07bb2880627d6aa400de08029690047f880100804a410357a8807208001a35b83fc804809c6b4006c080468b007be480560467f0000a08080a5011934800c1415f4000c0c882c00ba0807dbd0011b8803e477c64001808099f1001984802489290c003a080132d02caf08066080156705e95c815808002330163ac8030ba9d9c02e0080954b0001ec841c080016708006b9011d8d00040800d79030aec803608014e7006078800608390f1000084800609d8f0001208e2cc004815813c000cc1c68c0038080c5ef00043c802401c75c0004086d58b000054804a04ea300046026874001e01a32800300801c2d04fb7880540873e050000c080aa,
  0x8006df03a774808e039ee8002c0813c250000e0800c080169f021c28810c935a90035c542d6800ac6e4ba003980801349001090805e7fd034007e08028f70007088048080074b768fa88114080402b000540803c09ca08001408001a50dc4e0805a13b4f4001608031730297c08008087c7230000d080060823a430003448004033bdc004808003df4c3e0c800e101ed0007c083327d0000a8802c16a6e0000c1842f8003c086214f0000b08120080ef0006645b95c004e0802f83053888803c08001f703f7708048065de0009604160c00281b42cc003c08dec1900005482c05ea264034e080060700c59080640800529002cb8800603e3640080b0fdf400040800151016df480f00800199029afc809808769190000d4804c4eac14000c080029300bab4806c27fa74008621ae50001c0faea800240801fb501323080200361f0005e,
  0x8125cb0004f4808a0e3f380034080358f008100802608000fb32042c801608001e7011988806c0842b9f00009081fa0808bd5006df480360801aab029990847231a5ec001e0802da9000e10800c080014b015348806e0588c40010082136b00024c801808050770073bc802a0806d61003738800608000bf08000e97c0ac5002a22840800080db8a8000408055390002a0800e080328d010ba48010054f540012096cc000747d90c80046082a88d0001bc800208005d100872880222dfe34000e0800c95002cc8807c08008330209d082d877fec0043241789c01444903dc0010020ed4005608054e900cf0880b208007e144eee4800608277210009a880060870cf900003c802a0681d8002ab6784c0032030d000042080032b005884800408004190ad3dc802408001851fb42c806e0801087013790804608001bb080022d0ae81d002c08013df00315480360803a03005600801020ece00018080026b0a3650800e,
  0x8676a00078040bb0006a08000c708001cd05f0350030097ab1d00000c80c00806b57001f14803c0800ffb00255c805004a23c0040048aa4000e13d218003c038150004c0934c8000c100003b7c4520801e66858c005c2c1ed4001008678c100018c802a083df5d00061880a408002ab046f70801c0807d45015fd8803c080007f080016f0ae00100440474c802ca0800e750041bc810208009ef001d2080be15b61c005a38a7b0021808000954f7780810e3f326c00ac0d230c001e0971d0001808003e558e360804e0810ae9003cfc80d4daeaec00f60783700028080014b080048b00f1e10030080061f03ef40802c087f2a300012880280720a800e405c490004a0800833010c548022080050b00bf888018082a12b000228804e080017b04ccd4803608002dd00d2c0805ab7fa74003805a2bc0054080909b005234806c0725140064080010102af3c80c60804ce10007088266,
  0x8092cb00191080060839b630003c480b808031910118ec801ab756e00004080254b0011b88006080b21f001ee4800e0802c09009950800608043a90190f48004c18684000818f07400340800577367b0c80060814e610019688066381d8c00540ad40c00120c0fc0006c080028703b8f8804408505430000e0800a27986400064ce840009663155400da082715b0003e083fa420cfc00480435b4005a0760f80002080741b016d7480d0080e045001f5c801e0fb9580002059144007c080564b0003b4800c08001d3009d448054080670300060c8018399fe40032091c2d500003880280800313027c48802408abb930000608054080040723f59880b684281c000a01a8380026028f6c006a08008cb00bad880303f13c800020801b5911e91c801805d8b40004080045d003c0c80500ce278b0000048076080011908ee9081400800097071e30806609097c900004485e2,
  0x802f41001308824e0801381004c0c836609778b9000010801c848dd800260800f0b00143c804803035c000a191148001a0dcdbc00340801d95015f5480b62638a00034080413b04336880da7c4e7c017a080a5d3008a7080480800199080051101dfc1003c074048000a0978e400083ed6a4007608000255c1648800c68862000a208001f3032364806008048e5039ccc80020801529103088801e1b18f4001c07abbc005a64bb10005605e2dc003a08009fd002730807803e0a000789f67b002d83dedc0003a0801931002484800c0857e5700003c80780f10a4000c04b3b4006c08002dd46d82c8252c70ad000320801169055504801c08300f5000144803c08014e70018fc8012a20cd8000c17dba00002a589740030080109306fa4c80ba082be19000418811808025bd01e8b8817c08003df1644e080900800b8d127cc0807e0800cbb01ae0483ba,
  0x4c5cc4002a2ad730003c08049e100a6b8808a0800f5b0048148034039594001208036f7013518800e74b99400280803383001344805c56f8f400240800511080064100445d007c080751f0003cc802c039fd40042080c51b001a3880e2080b52d000a1480440807d7700172c8066080038f2522e0807008074e1000540802a08b46f5000054823a04bdf8015808016cf0104d880ae0dd53403f0020314001208014bd231848805408002ab006740803a0800301033054804a3397180004080078b18e850801e080fa990009b480200800f4701b65c80120800269146890806a080016102d2348018404934003c042b64005a0beb60000c10849800500806fcb015ce8804608000bf080015d0ad64d002c0801981009c1c804008003fd2b73f481140db8dc00240800935031efc809e082c0f90007788132059b6c01b6080015bace628800a0803e330057fc806601b1f80018928b4800480642a80018,
  0x800061366ae080a408021c7113678801e080079d052514805a8f12f80034080001708000c7bcac0100360299f400380804723002ddc800c080bfdd0060c4801255e178000c0bb870002e0c3e04002c0803a6d000cdc812c0663040318080095593ba1c81480808fe10051fc809e080443f00129883d84df8180006080017503014c8018036814001204b838001208008db02a01c803c0825e1f00067c801c0813b8b0008948078293dcc002a684de0004436ae2800340800115020c10805a0803481001824800c09eb42b00000c80240d6dac0084085558b00029480129f27f00006080033700afec8018080d31500710480d208029690dc2f080020801bd7102c14804009fee4500000c8006702600001408299f30002a8800408006c5018870802c06c2680042daf1bc01900800d0101985484f2080021d040dd080de6c120c0008080026502edec80d00800a61034c8c803808003f500e0b48018,
  0xdcb8680064080017502b8f0801e82f0bc002408001e71286c4803257eb480042c13aec0010081b9d70000b480440825ac000c0802263001fcc8082080e0350001e08002298b1c000a0806697024a08800c0dfe900092080fa0d00024480ca080a6d50076088066080408700f714801408038210042bc803c0565ac000458f82403d40a4e3c004208004a3005b488492080570b0109348042040ab0000a1b4f2c002a083c5a1000228803e08c7741000074801225c298006c0534d0000c09a50800fa05ee2400120803d1f003660803c08065210029b880126fe874005c0808687002c24807c0814b3900249c8290080089b0708dc801c080219705b71c800c4ccd040012119580001e144d14000e01fca80052937764023a08005cf005df082d60800329580a34804812b7e40074080259d0013e48066080316704eb6080340801e13009fa8800c,
  0x81a3d1000534803008006d90322bc813a18323001de0343ec017a08004c708016080360314dc0024080b03f00a014802608008f50324208082059acc002c080cc59000fac804e19a7f8006c080a22f0039b080d80974e0001008069b50003c08048092001d000030805008189000dc319ba8000c0808a49000240804e0800167024e9480ce0802db3000d58820a08105cd000d0c839089dbe4008a0802c0f00eec08070963f600044058fe8000a27b9c4004e026f88002408006ad0fe7608006084388f00030c805a0803ffd003a2080862eeb140004032a6c00060800095080036d0346810060080001d08000b50c33c100c008003fb06bc4080a20d722c0036059730001a0800a970499dc802e080010f075300802a3e70e4003e3a6f90001e10777c005a0800821ae26c080242ff1e80084143f5000b2080028115c87c8122082d1970003988262080d1d50006548476,
  0x8085a90008e88026080024b673204800615a55000c6080514900040c80460315780096c232d403020af7e17000008810208042dd001d248004040e54001a0801229019ca8800a08003df7dcf1c800209b4747000010838a080149901b514803605579000a20802b4f0084ec8088044cdc001208063430088c880420841a790000548014359cfc00d6120540006604536c000c0800ed504dff4805a9fc738007804ace8000c081e347000120805008001bb08001e7015b01002e08017d503116480120800ceb005e80803c2bb4080048080285d00115880080800709023b288004080b80700a7a0803e045c5c006a3fa890014a08027af00e13c81d60804679007c10805a08026ad002c9c8054080452b01858c801e080041902e0888018081e167000908802208323c30000cc80500b087c030a36f6f0005c092008000634ad44007e080b32d0019908004a66218005407c7a0001e,
  0x80206900e83c8090085a08f000044802a63cbc0005e02be0c005c083d0b50003ac803c08000e90185ec80b8143814001e08004c1005808800e080260b005524814e02a0900042263ebc003c05294403066c32280074057c8001ba367f2c02060800ad903320080340800265b6c3588002080051795ae9c801064c1040006027a6800240c22e00008078a10000c0800d130220888018b69a5800780811cf50004288028081b919000468805a080098906a65c805a1e19e0001409d8980012be739c0016358c68001401fa8000f47af2c801e2080079d00841c8454089e8c02040802a73000d448030039804001246b36000200800175080043f01fee1004e01a66c003a2751900006100ee40050a25aac009008026290028fc806a0805215003090800e08000d3049e04807c0800b9301b57c802001a54c006a,
  0xc89214001a0dd030003a080026b02625c80062725b000560dff1c0022080011b02c400805c2b662800b8a2f5280134080141b1207308420080006108000ef1138f100c06a8f1000180802b3f00238080760725640006082fb010005b8801e0e96dc002409745ed00002480320807bb3002060802e0800c4102e37480a22b9e00008a0800a810034bc813e0800853a961d080681319e000300801105004240802818de90005008006d30074908012aba49c001e086a9f7000130804c080004f030a688008052ec8007003ed18006008025b1006a6880784288080050396ea802b20db7cc0172080189b24b2b082b2a5954c004a0ef9780046087f9b500006c80080856f9300004c808808005cf002e44800c080016108005650113dd00620765d00010080040914a030803c0801f491285c88060082cf8001805c95800322f4a6c00062bc5280012,
  0x802c930006cc80260556c0001808173b10002b0801613a43c0006d08798004808a6115000018803ebde8e4000a08015b5001c388018109188006608003b3003cb4803002571c000655a0d0006016edb000080801b7f001700800c0803067002828803408000c701f38080080801b2f02adf080400800595080059f002b5100426b628c001808188090008048044080146b029f14812c0bc72c008e0805bc9001140803c080001f7864f8803608003cb00fa5c800e0800359658fc080100800af101c6e0807a0d03f403400801aab00e274826a080a87d005d48800e01cfcc001c08001cd080029300933d0042029d000002218af4003a08002ef066888803c05d51000540831dc9000798803808035bf01c568804c080050901f7a08272084da2300006480280800443009aec802c0820195000274801c264fb4001a083cc130004a880cc08002590990108088080427d01164080204a218000de028c3c0010,
  0x11f700000e080079f6b4a24802a0800f0d001c7080d61451dc0072080228500de00806eacd2c4000a08dff0000c1ace08003e04fcc401a20807b9b000258833c0817ff90009c0807e080010f9f5064803608c2c803660800259882ce48072409158002a080050380c1e480087aac140034034284003808003590098bc801c0803c4f002cac80200229fc002208001d300ba308092082a79d00053c8012080269f00d498803c0800d01001cd080962d7d9c001e08016f70107a8805432fba0000a0868e1f00005480600c2b44000281cf68003008099c70001788054081320500020080de01a5e4003a12cb1000300c36900036080026b9279b481d00576ec0066081006100291884e622df9c0030042e440010abb28c002a61e6a8012208409400343d2bf400201476bc005808244bd000b9480062126d000a2,
  0xfef24000c08023f303d85c81ec0818b15000f3480040824ac00e680ea5000880803367000660800808003b359a6d0803008002230077b080ca02ce740362080093543ab18834808007370a7f4880040801039001f80800c09e4b17000018801e08043a90100448060080cdd9007314804e36acb0001808002cf2f8ce080120800449007a94800e080453100ab208006286504000c8a6644001e3596000028cd37d000ba08018ad063324802a08096ef00034880180aa628003c08014cb009840809e08437a500005c800c08024a100194c80109f9e9400ea08007e1cbfe6880060a9ac400322d9538002208010f318e70c8120087a27500005480f2080004f08001911e976102f2353c1c0078028b24003818204401bc0254bc02526a5ec000ba06130400040e3dfc0008095894000ab18fa000623cd0dc00228d013800020844c170001b4800a,
  0x8c168004e0799cc000608040b104de3080100800511003390803c0e21580018080041900ca38806008066c50007f8800213f0b40016082e4450001c8805a03a134022408027c500514480de2b7020008248552c013203e8c80050085c131000028802a080013d0800493012a550070a394c400d8080010100e22c800e0801979067fa8800408017e1000ed08014080010f0a1ac8802407cde000400802ea500afe0802001e32000225ea544002c080169707ba648070072e3401740800abd05031c83bc0dd2b4020e0815a5700040881020800287402d5c8174077334008a08005b3025548805c080914f003dd080063430dc00361ffdc8003a080dd9b000c3c801a1c89d000100a5030000e11a7840052080032b3e5170800208023ad0028fc801c0801b2300704480260800b230abe4880900b8988006408000e5080020b05f101000203281c00040800ad90040148020,
  0x800139b679a0817e0642b4014408001e7053d2481ce08000832ab34084800ae5400020080090501d50080060800a8b0096dc800476905c0008036c8c002805412c000808131cb00319c801c9a9464005a4d01900002080037704699c801e0856f2f000190804e3782fc0084473f9c0012909b780072053c84007828e20c002e08005510160c8802c080f805001100812c0d4158005a173ce402be08001c100a1f8807c11778000060d178400ba47f40000620a681c000408056e700096c8014100006516a5cc80160802bfd000de080540801bf70f487880c80a2ed802683c634800261861e400e80eea4c0036180210000c08000894dc9e8802603a9c40078080da1500333480700cd9ec008c0803f7d00eac481180804f1900f8ac8002080065501c630802a0800c2f00e0bc80b2656ec8029a08013bb0c845480b6,
  0x80041b020c6480203244ac0016139668001a3a62ec00a00760ec003e7f58c8001e0800aab59a3bc830601bb6002340b3c19f0000088016080003d08002770d8415002008001853014cc8052083acbd0001c88012080548f0028d480120800acf042ae0801e08016bd00a974802a0800a97d8b730802a3aa2ec00140c0de400540801ce10007f480b410312c024601aa68003a0283140072080094d0bdd2080120801693002094807202a0d801580800515693de88048080023b316f2880ee080003b080038f06489d00360800199031770803c0801afb0219488084080018d215cd080420841c9500029480129584580014030800000408003ad126318804280ef7400561217c800400801f4b0511c8806020ae58001408054f701f060802e01aa54003e080f9e9000178804c80b950000608003590094bc81502ae52c005a0801b65013fb0802c0800c1100c02880240800bcb0045b08048,
  0xdc0bd000f61ae7a40006080ce7d0008c8801c02154000120800287008ebc8014065a2c001208030a9001550801e08018d1000cf48022019e3000380800fb3007ba0800a080296f045dec80200587b40018b9cf14008a0800593016fe8801608005d14c39148062240b680078245578005a1d5d24004608c4e2f0000188038080025f016888817e1714d4015e08008ef0e920082ee101bac00b208000e5c057c0800c07f1e8000c3d76d000240341580032080028702aaf4802201ec60006e09f01400b402386c03ee0800e7d069d80805408000ad08000b55bbf4900380a44351000008802e08044bd03978c800803e8fc006408f4d4500002480060800905004b4880025092f4001208000650d0900809005f8a00082037494009c08010a304e3e4837e080d04b000a6880a205787c000808557330002b4800c080465d01184c802202f298005a,
  0x43d880008080011900f1b8800408001b70de42080422fe11c0062806b4800340807db70002d08020080e2c1000850800c184eb8001008000c708001670efbc9038c0e156000ca08536270000b4827e0800d3f003190809a33369c00c803e63c000c08000490dc96c80107010ac00320f7f3000163fea3c002433d8240006080011b0bfeb0800808008bd5e86e0808408274c9000278800a0802cef000a2c800e086880900003880422083e4002e08004bd03c168803608005950219fc805405817c001a773c0001540314280014080d0a3000250833425fba8063008045a3002208802c0800f430256d0802408013d500434880221141ec004208000bf08003350237010002086484f000064800a0f0708003c08054d1002490804e01dbec001e081962d000c188002034bd4001e08020b1003d18808e0dcb6c003e1915c00010080007f037e60808608d76c90000348012,
  0x1162bc00140802eb100c88480960f6410001e0d6654007cbf34cc003208092150001a8803c08812e9000160805812e490005a08038d705d5ac80f22aa6a8001008009230d294880661a8efc0012058698002008cbad3000028824624f38c013629faf00098080a58b003be0806a9c1b8401e8080065344be04803c08169e100016c800a89dab0002a08004e15efd1c80260800d81058a5081722419bc000208010c1001fb8800a08060d9008afc80780801f0f03fffc8018080321d01a1b4801808003a1279edc8002080de6d00140080120800959001e04800a0801d3500c3d88056c39fa400ba08022b703ae0882ec0800ef920ab1080fe01fa3c034008005fb00e42480180804531003c0c802c03ba5c002a0802d0705dde880ea080683f01fc6c80480806ccb000604810c01d5a4002a0800c890020588012080014b01e3e4803e080050b0ea9e880d20802da9001a5480040241140012,
  0x8001cf08006fd00e97d002c080009d020f148034054cb400140801e4909a70c802e08010911645e0806608008230027cc807808029a100d7c4802601d998076c080e83d0003c080200800481006580800c080202704e87880540801ff30041c0802808001b70085b0801e0800907016c4480680804fdb001c04800a080b9d10018f0805608000350954c4805405aa84000c0800d0f0f0d64805804a52c007e09966790000188092083295f00011c801808097330037c48016076548002a0801ca501491c8006048168002485d430004408145ed000f38803a681bf400440802309018d54802a0801727001c48804808009770131988006085e80b000184802a05dd1800a8aedbc800ba080188f0056ec828608e5a8003201fb1c043008002d7009744808cbe314400344ed5e4001e7447c800060810585000294805007fef400ee105990000e080035b00b884802e0800b6f002a1880320bd54c90000048028,
  0x324c400825381d00018080277f001020835c0202a800d0412b1800ba01c46400240801b4f017cf4811c080e7550004048028080438b02ee84800c100001d08000a31ece7d40500800c6102579c819c63bc04006e81627800e40800c25020b7081600800469011bb0804e080044300d6ec802608005a70385a880160800b2d00648c8014068eac0064047bbc00080800e95001594800619b1f000220803df300e64c805c03ab7402ce080017f08002e304d6b900200800a2100a7f883ea08b174000634739800a66ff11400300803b53039fb4800608000fb0aa2e0803208014d506bf2c804809ee94003002a46c00220800d1f001398803c07b4b0003808000c108001cd1a4ee100100a0e0000320804f0700b0448018080702700128c80420800751002ed8801c08032ad0005d0800c1f7628005602ea540034080089f00456c802a080116304fd7080a808051b9002d60803e05b7e40040,
  0x80003504e844c0fa082112d00094883120457bc00780800cf7003b64813e1df208002608020770017d4802a08000e308003b30774f9001688f3d401620806f79000588807a08007f7004aec80300801ec1030c34802a0800851040060800a080013908005290139d500500e48540076080072705f880800e0335440076442fc8000844f3f800546f4fc000fa080127300c47481a60800503006080806c080006b02f2e880060b89f2900000480600804e3700083c80f6933af0002a080458f00ba6480160803263011130801405ebf8003ac95394009c1e58bc01765b765002d003f19001ea0819c9300009c801e08003a91344008078020130005008e19530000108016081eb390000cc801e0801aa71cd7a8801a080108500debc8078080072700ab7c803c25bd0400b8080016f009e4c806808256f90000d4804008008f90242f4804412585400400802c3908cae48062080732b0002e0803008001992a05808096,
  0x47edb80074080365300344080764e578400320806f65000e5081c009a0b001260969229000024812804eb9c00f4081399f00026482240800a9f00572c802e0db9a800180800305080040900d15900263a00840016080be7f00072080620800c9100440c802a26bc48000c08006d300a510801810bec00060084be6300008080ae0f194c00160807e470019c880a80800059038958801801c84800de0801079001c7481a0081c8bb0003d484e0080008308002930239b5003c0f2434005e080317301d868804876156800060801835020634806c04683c000608027e30031688032080327500dc4c8088080004f08000e513f3bd009e0800125080028d0226890070b5a568001202a4bc00420807af90070b0808c24a118005a08064a3009794801c082c68f00087c800608002dd049440800e08111eb0023cc806a0800959003810801a03fc4c00640db1d4007205fbb0007a093281d00001480b80803ae10310448158,
  0x31739000640cb9e80038080065b0499b8803a08000830b2d948080081f93d000e74801c080217d004ddc804a759718002e0800ffb3c2afc801e080044900f8a0809808052c7002f308058080015d08002d700e1c1006608047ed0012fc80500801d9f014adc805e08005d1566c5880180867639000048805008002772062e880280804c0d000498801802b39800260821b9b000b54808a0800e8f077458807e08000490f5b848076036a80005a0801f51078c2480121c4f580030080013d08003df01be5900de080011b080049d03582d01980867b4100002482e40800e270d3b6480827951b002040f4488002c08092470088f080060efc14001289b60000305785a00034355578001e66c564001a08162550017a880060800d2b00ec1480be08265270000c080302800003b242e0803207ef4c001e6940c0001c0800043080045d04f5d90084121500002641ecf400941b054c009208088f3000478806c080b41300823081b4,
  0x800af35aa11080180841e0001808001df03cd5081ce935b14009e1383680160080ff4d0001388014080305903ac70807e030ee4007207867000120803373002c2c83de080dff1000fd0825808019490013c0806c08016bd029c48803a0800bdd0046ec80020568100022080021d12b364800e082a191000c508034080232707c038800c0801357017550801a08024b5000c4c80283a458c00020893b8d0000c8801625cc74001e3023a0000616779c001808024af0045e4809c0b9ff40552080ce0b00025880500c5468001c8716b0002c08023c5007688800a080089b00e214801a0222d00232080a4e100189c81220801795003d18812008e208006a08002dd0051fc806e09e88800100800679008e08804e08005bf0bada4803808032b7004a5c801c0801c2b00bc4c800c0809b95000174800e20e6600036080b8f90054dc85520822f91000670805e0800427015654802a080008b0614408008,
  0x80051700f0d8808c189b90001e06fd5400240802dc700233c806608000d30bb6a083400802a9d05cbe0810808090950017d081fe08001d34e60cc811409d032f00000c800e0d9bb00036307004006a081f5410000908174080006b21bcb8803e0803577003a64801c08003b9007b84802c06d76c001803ae2c0018352534002a080539500554880c4080035f631320803003000000200802861001f4080641413d8000e46ec6400a00803e870017948032034b080006064a3c047e08001d301a6d081a4080279d04a448806808002dd24eea8800632152c00840800a130025ac802e0800b5d12f978802aa5855c0032350110001c0816c4f0000a880060391ec00b0c40e8c0018080017b017ec4800608027170c0670800a11961c003608ab50f000090807808003d100fc60801a0800209020e7c80663971e000760803367005c948002080109101dff080460802c87005cdc802a,
  0x7e1cc003004fd8c001608000f106a278802401ab8000020803139053954803c08b304006a08c8e6d00003083b608077cf007f0c81d8080001f27b154803c080486b01764c82fa08002ab009e5881ac080118301ba30802a0d5f04003c0803703008f9c801201a720004801eef00006078d54001e3b33a8005a02fcb40004080460100050480062e9bc0001808050d500bcd0803062ee90002c081bf79001f58801c08003b908003c700e221002609cd13100001480781886d4002208027a7000ae080720825cd90001d481e60800119058d70805413258800d408185d10000a080b810d07001c2080696500086481aa081172f0007f8808a080668b01716c805c03d66c000c06ce8c004813f3ac00240800a1fd697b48016020a90003808041cb041f8080b408010215834d8800a0803aa90064bc801408c244f00005c800c16f9f4000a080230300b130805045cc700004,
  0x7cf9ec00d408019ab00217c801c26fcf4001ea3884000060bc6f400021000017b524d0805a0450c40004081123700018c809c1c6ac40002080e419000188802808000ef0793c8801e81aeb4004808023c9002b14808c422654018c0801af30032b48004069e34003c08054c5016b3c8026032ba0002e01efcc004a080363100a0d0807e08089ff0020cc805a046d80003c080012503c328802e0a6e5c700000c800805362c005a08026d5007a7880a008003b30332b88030080055d17d6a880c00802573002e38853a081d5750013748084080121d1095e480300805d4f00803480360800de700be80819e0801105000d4480d208010933074a0802caa29d8002408006110c1000805440f0e800522efaac000619fde8001e08087a9001734802c8a5f9c0042080017f08001b701b491001808006a3004460804e080c5a70065d4804c23c484001a184ca8004203e1ac0090,
  0x3d104004208001cd008dd8802c62ed20001003e7c0004208028d500201c800cb745fc00129ba780002c0801a3f0a20e883b408036af000f40800c5d0bc800100800133080044f00bce900624433d400400ad196d00000c80a20c3900006c080002f0505f8802408012cd005ca0803208544df0000ac800c1686a4003a230a90000607f3bc0024195e4c002a023d7800ba0a5414012e03135801300800d2b7442b8804e0809043008d6c807e0800463a56a80802c111938002408000e91704a0802a473d1c01f208000b30315588070255eb8002c08004a94737b080360f63ac00520800a2114802080a808078bf017d3080188a7da00002083a1990005cc801e1f6820006c08a4d80046080040f00552c801263a8a800660802eb700b46c8014080120d066914833a051ab003e00800139052850801c0825a87000648805408029e90aeed0805a,
  0x800db704c62480700800aa984fa5c81bc46da5404d4080041b0b91e4800803682400060812565000560802a14071c0016080aed1000660801e1000151016d94805c08003ad0040648058080bee700324c805a2d0198024677cfc40038080c6230001cc801201d618001e081619f00160c801e0eb3300046082a0bb00018c8042418860007e1586dc00262b08f800ae07a63c000c3066c4003c0809cc100163c8018222efc00360820843000c1080f008b561f00007080c408001a3080075100c2e900420424a400720806a8d000240803e0b811400b4080201d0162c4805e06d6200006cd4c7c0050080215b00f014801236c07000060c36d400105458bc006223db2000ac5a8c2801b208011f50053bc8178082e253000b7c8020039964000c084c1c500004480180802d49004954805a0800101031618826408017c9001c7080120800241015f5c8028,
  0xa63708000c42e4b0007c080ffa9003c18802c0ab6a000b808006f750b6b0814035b430001e0c35d4006c08001252dca1c80640800de70e95d4802c43f00c01c29e4a88000a08017ff01deec857c080078b09483c800c0800fa70ab57c802603131800bac45a3c00180c88d5b000004803c0cf37c001006ebbc00ba131b680008082250d0002688006083bf3b0000d4801208db3800160307bc006c03b54400424ac1f000323fa75c00b8095a6c007a52644800120facc4001608001b71b52f8806e0802b97000a24801c08003fb0289bc801408000a3080031d036fbd001001b054002a0ec298006202764c003c082e1270002ec802e080018d01a010801e08008ef00ab6c80500800eb7001024809a08006a142e160805c0802eb10013888012cf96a400dc8c8f140050080066584250c804808003cb00a94c818a080157f0012788026,
  0x12c8e00010124c80000ed417fc001c081355900012c801274f5f8004810b648008a0800a13004d34818c2fccc400120b60e80026080001708008dd0caa6d4096038630052008008bd0021f0800c08193ff00031880800804b0b007028800a291c0c0050025ad400120800d81002a80801651d5fc0042087cf0000c487998003e15853c001e080099b02bd00802808028310039f080c8080166f2d02e0802a08000a7a4d17c8060080276d00670c801e06ac70000a08040a9000384804824663c00148d4cf40096247cd800ac01a28000c2082b85300010c80041132d4002a0fac20001812a650023a327c54014608001af00d5d0801c08018a700301880240804fa5002130804a14542c002e08005bf136e008444028488001e0401dc004eac60e000024ca4640066080005303e9f0801c080a80b0049988008,
  0x8000a3080035902f6ad00361d544000080805b0f006070804e08027c50009748106080a22f008ec881ca0802d890026fc85c20804297017e5080380800c110127008018080855d0118d080360801e6d01907c8004080100301d8d48002ad7c8800280f1f380044080007f06f080804c50347800f608005fb051b4c803609c3f0002a080089f224034800e1c38a00012080827b004a0c803008040f90015f48018080384b0005ec800aa8640800380802d3b0021988036176e7c002e0a82a0004409a798000608002b3005d4480240805cdd00134c8082080025100924080202b9400000c080307100bea8805e02accc03bc080c10100019c82f415384400760671a0003e54fc04008208003550367e0806822bd30009008354890001f0801001b690001440a63800ae080aa5900709c818603c7c0000a01dea4000e08008e979b0b0806abd42e4000cd71aa40002,
  0x801e17005be0802a319d640026080005915f2c08090087bb9f0000e0805801b870003e0cc4dc01e6081224d001bf880e8030078001e63470400480413dc0312080096bb9ad98808c080ff8b001270800a08002ef3bce8c804a08146870000b880961227a4015c1f0db400b20800ddb0203a0803c0630d80002948db4000c08993fd00001c802808006bb023b14800ea11520001e08007c30f0124818a0804aef040350810e45b04c009208b2d0004c08006a144ebd883b031ed480034409c50000e08039950138c480060296a800040800685dd9c40817c050cc8002202b3ec02c0080c59b00047c80280ba35400082f263c000a08018c10069f08020080017f081130800c0805fd5007d18807808008270404088006080033b0a846c804808026ef00144480702947a40014351cd400580808d37000234807824b934002008003d1003e3c804c,
  0x3117f8003a080017b769efc801e093525f00001880e01acb280064413df00002ab06dc0042080153d012bd8801619a7cc015060734402ee0261c00002105c34001c02e6d4003e080013d080067f01b789003a0800517034ee483e00803635007f1c80660f10d8001c01eff0002cb33a680006025724008208000bf20848880267cbc7c00340bebcc0026026cd800602711080090d19008004c0800a93009570806c6fef8800f2987cd403ba0675400022081016b003ef480620802a8b012ea8807202c7d40022043a700024289c980006102a5c028a0807be90005c880de0807b1900065c80101a6f4c0072080094905f29880f2080207d0016b4800439e1cc005a966c78000c082230008c080220300296880480684b800340344a0003c01bb280014020b000010,
  0x97ca8900000c8006080010f08004ff015991001208a14400566997c0002808030b90084908002b1326c00280800647007134805a0cac38000e08005c902516c800a06ee08001e08011d701aebc800e19a7200016081cdc3001194801e0810d5300034880680801475000d28803c084e26b0002b08046932ebc0042080024100c120803c08000e902ccb880aa09e35402206835140006080098f45d1e8801e0800d213d5fcc80022c2c880178082bb91000198800c04164000c2080563300e284815c0802a7300079c80fc08029e3001b7c803008031d5001214832a080205f0094a880640800d3d025a10807e3cd9d40032022ed00024cfb698002208013eb01410c80666c25c8000c080eb31000540802a02543400422a40680014080016100eec0800483ebd8004e080002f0800043065b2d40120233e8012c0805135001fe08084080059f017ec8801e74d7bc00b608004090038b08024,
  0x1c577802b68c14d4000e08020ab00a2e0802208007c90025ec8020b5f334001e0af220002e100002b477624800e080055102981880460800623006ef48104197b3c001008020fb03000c804e08003fd08e218823008177dd0000e881e00808d9b012b08800a0801183063f54802008026650bf4dc80820800c2f00546080de08136490003e4804e08001fd00ab1880b6072f6400247611bc00be2b77780074272cf000100339f000b4080152900511880480800065032958c0b6080041b023bc480420800683045a888012094e4d100002c8054080078d087ee4812c0815b570012dc8030080017f08002a500b20d00161cc3380048064428001e1be06400260801f510200e081e00467e004a4080144507e74880040ab0f0001208433fd0001bc800608f26e9000060801e083e0d100024c801e0800239012f78802408019fd012ea0800ed46684009c0ee88c022614c2800056123554001c,
  0x2b27800260806593000efc803c05dbcc0022bc0c400012080266f000b7c80020391a8002e080098f001b248024080006d08002ef03ef05017c2f628403ca08001cd080024b02ce09006e8bcab4001c0800c0b02382c8416d41cf8000a4a06f400f208066cd0036b0800408000c5080021d068149001804a9b80018122e0800480800cf7044e98800e08033d3014f0c80841874b4001e080132d03aef8800c0800bfb19da40800ac7695c00120281b8000208059db006134803c08b014d000044801c02d3fc009608002f99d4928803e544c9c006403fccc006c080009502522480020ec5a801b42bfaa0020c0800161061798801208117ef001e8c8022080079d8276a0802c1bb6f8000a01f3bc007a08661ab000140803c131398005e03590402e208097f70010c880380ad7e490000088016080159b002274806e08570d7000050803c0801a2f000b68807208fa4d70000348006,
  0x8072170014f4800601a73000c808048590115c0801eb3f4c400241e9dac051a191838004e080078d55a73c807e081be530014d0813e73b06c0032080b3ed000cb0814208005ad0093fc801459998c001808008cb178f9c80182091ec001008015670055a4800e0a4918002861a778001208000350aa49c809806f5d400302a538c01120278a0005401ab380014bca23000402fa510000208331330001ac804008012410027e48042080467b00484880421edd7c0008081721b0000d48004081057f00270c806208000c5bc90a8801e3160640264059794033407ccbc00f60800d850d4b5080f207849c01727f93380020083c499000188805a08060bb01c4fc804608028f7000858800c0837f850006308018080003508000678dd501017c0800e95025388805e094524700000c805cd2c2a4004c15b1fc00120804937000678800209c9f6d0000148046,
  0x3b38000ac0a3b4800baa0a0ac00325f5bb000160289ec000e5b7768004c08000351d21d0804808050c900042080420800a63026f648002092b58005e0807c07000594802608010790050b08046178d640026080ab190050c88028080062b00499880301b6dc8002008001018e6c28800c080040f44c4d0802a0a85a400601c4f4401380800a6f53c46481861fab6001fc121308009023a1f8004208080d70003fc80360844c750000a88014080701f01537080a00b277000300818cb9000090801a7fa6e4007001b42c045e08000e30adcc0800c080044348dca88094080b1730021008078241bf0000e0830a2b0000c4801e3539d8004e02380c001e124b20007c08311b30001088068431ed8002e02ff6400ba08013070ce65881e0080bfe30044e880020803d0300aebc80160b4f4800560802527022f4c801e08004ff00b59080ca,
  0x205b8c0060080029300815c801e3f97a80432083519100007c800c02d00400600811eff0004248046172d7000321b6c8c017a0804d81032798837e0857a4300023c8010b9376c007e08019ed130200800809091000ee08002bd02b944806607ad18000c0817add001470806008003df3efc1080180804d0f0027c0801808030fd001e90800e0f9a34002401b3a4004c080051b042834801208004a90056d08006069ef4003c536f7c005408038d5000774805c0801d1b000f34800608000a70d6100800c10f688001c041190001e0804ea10008ac802a080383303b5208012080a83b008fac800208031c30128f8803a0801aa70db54c801e080e08001801c3f80062382fc401020800fd358787084ea27984c0146080146f000f1080220808a490047ac80600800829053ed48006080010d080067f01ed210020080033b00ffe0802e76494c007a1db37001180800097482e208050,
  0x8045c701f07480620801e490008c08028386490000e0801c8111180c801c0836cad00051c8044080069d7c37ec804005693400448f74cc00e8024b4c0026278230007008570c500003080140803dab00888880581137d8015e0832c8900005c80940802f81000f3c80260fb4380052080006d0800137677fdd00140804d1b00256c8016080064910f89080140fd79800344a928000ba18720c0170095962900001c81f0080049d036a2c8308080016f080028d04b5b500580800a7502c1e48020121d44003c0805dc70004248012021fd000540ece48000a0801e17036fe4805c0804fa9008ecc80720801d99001f7881ea08015410060b48162080009701f7408006108414002a080040f008ca080660800db700108c801a08004bd8fabe080280515d0002a01aff40020358cb40046b53590004208035dd00069c802c1eee3c000a080024b037200800c1afd48004e176afc008c,
  0xf8dcc0096080006b08000a311f2b100180852487000060800e0803103006164804205d0800040a6e9000018d48110003e6ff7e40046080060d0311e880060dd0f4000e03bae0001e25d0cc003c0800827b72c2c81f008005cf00470480f012b2a4000203ff0802b201a35c001e0803cbf028688849c08000e30924908038a5e4a0000408022bd00c1088012083bdbf0003fc804a0801105100a60800a0800f17000f9c804e626bb000023d1ac4005e080bf33000210802a0fd85400440800d2b00ed0480044419b4002a09a8eeb0000188038080a5a300674880645616c0001802025000541a79d8004808012df02a468834a0c8fad3000004803001c64c0004081dc9b000084801a186f2800360800a6102cd7c804e085d6b9000220803c01bc9800820800e3b00e16c8056031f5800a6110fac0072080252700ad58851808003c7012418800a,
  0x80045d02a7948178080055702a42c8032083c39b00019080761cfbfc00b608003cb1c4648800a080010d3eafe4803603337800802170180012080d7d1000adc8034082d8e900054c800c080062f01040480500800aed1a7a9c80760df668013402800000de0bc5f59000004807e08005ad3a521880100801085000e2880080800abd12a388815ca596a000ae0926a4013608003f5003eb8808a0800ef92632bc80309dae2c003c08e7d1300003c8018091434300002480121c6f9800140806341002b308010189030000c02bf9800440dac30004c03d458001a04720c000c080151100185c803a03937801080897e35000018808008000650800577027f69019608000f10c4bb483c205c698001c15e6a00050083a8001ce1ad4fc013e08004b108b1f8807c080158f0b2e90800c02df18002c334c00008408006fd022da8800a080061f224d54800e08011594fbf3880a6,
  0x811d2500052c820a08001514abd2080280802141006db0804808004930311408044a246a8003a1017e400060d30c8000604ab14001e020fd0000c5356c8001e08001af1b7cec803c37025400146ecb7c00b208024a10155b880122877b4000c08001c907461c802c02000c00040800125089fdc806e081b20009c08003130054e8807e811d0c0090080419302b1e48078995824014a080c7ff0001a883e20a02cc0020081fddb000bcc806608000ad08000ef01b4e900be0803a15064434825e122f4000fc08002ef016f08805c08015912fec9080242d7f28005e88815c0008179a1c002a0801b2501a728800a0806bff00282c80200dd1340030081d00f0000ac800c080017f07ff9c801e0803c850111a0802e125f34001833e3f4004210a4f000141ab23800187c3d98011e89c4fc0044085d4d30001fc835819dd6c0140,
  0x80004707983c806609e0ea5000018811c523720014a17b82c018008007e101235c80280800071159d748002464a68004c0802b4f09a9208030080008905070080140800e71003a28802a0c0ae4000a08032a703ca508030084d8d30000308006082171b000144801e1c9de8000860f328001c0801f97003480807a084b6c006608003351f5ec081680816d3f000a30807e086bd1f0000dc80dc11c66400ea024d9804e20b8e4e300000480941fa85c02060808911004c90803602f4ac002e0800d1f333df8800e08010730164ec80180b4754002e022e00000e1ae60c00180804f91012c7c800c0a8e84002e06dec0006ca785a8000208024df008a348030080d32b00028c801e0803df30085b8800608312eb00025c80100800e5d017afc801208013df027e288006cfe574005a5537880036080258d002d9c80b4026eec01be08047bf009d8883ba0c7066900000481e0,
  0x8001d305547c801208002dd009ab0803c08018c7000d98800c03a6e0000808001190bbd50800c052d380070080812f006eb8801e0e00ac0024080560f016fbc80a204e030000c7918080074080058f0800727002e91008e05736c0026080191b065608802208006fd0791ac80240800067033fcc802ab56b78010e02cd3c030806d58c04c808000bf08001cd0155d5011a0803f79009ab8801c3e89200026080199302371c800a08022ed000780803e755b94000a08000df13a610800808025f710bda08012dcb4e40042a66f18005802d58800500fd2f800160800a135a4044801201abc800242d6ed00006131484001e0802cdb000558800e08004eb04cb5c80166faa400014080015d0ffd48801c0800c0b10c6e080060800161d48d04807224a4700020d16f50025813da8003ac029298002a025fec0042080469d000e70800609743df0000248030,
  0x80217d049860801e08009fd06ef04808008016a90d1bf4802a08307f700007080540800b47026918820a01a914003410000ad19020c804808017b9010dac8086088b7830000d0859a080e6090060ac800c08059f50086a4808208026ad001740800e08007cfbcea14800c04a9840004026c0400a88cda74004e24e6b8002008021c10021388030080065500b5b8801609e690b00000c8030080067920e284801e434c7000320817df100017c8004080609d018bf48006084acb70001688044080183500157080720ecb24006c085519300026c807c0805a5b002ff480240c777c0054080033d080035b00e5bd0026082736d0001c0801008044a5002fa08072681bac001402e33c005877112c003c029a540036080083f1b450080746f173803ea08013ed21a9fc84fe1c4378002a08b6b3700002c80240812f4900019480040801813009144801a0802807058210807e026704004625f66800546ecdc00036,
  0x80181d004b6c803c080330700057c80da08009d900be008034126f18008a3eeaf401ac06103c03b808029e306866480b408e82d100003c800e5a0238009a08023f9000cfc80500824df300032c80063ca5b8004e0806f3d00d52c8048080a2b3004eec8024034c4c001e93a0a8005208029c30135848032080025121a7608028080139d0270f0800201d5f4017a08004090c6fc880520800071080008b09d9ed003c080016f437f9481ac07cfb4004c0801ec7004a1c800e08002e3005590803c0831e9b000058800a0bc70c00060f08580048080004708001154e40090030038f58003c080022320ae10809608019b51bfedc864e0800b8d00a2d880140810b2f003440802a76d7f4001808001cd08002f503c56d0010080146f001ddc806808039e50016248096536ea0000a0804c1500167480a211d7f800840816405001ec0800c4c540800b00b3f3800a8599b58001008116dd0001088026021ac40016,
  0x80b32d00062c80460803c6b00582084760856f4d00005c80100800503013a04800647749800080fb07800120805b9701cb4c803008059d102187480480806157010b9483a00803e77016284819a2ae2f0000c08010f10931e880227cf17c008c0788cc005829cf1c000c0803d6f013824803008008e9014f4c8002086b7710000b080421980ac0082080576100caf8801268e7f40032080020b01b280802487614800460800c07010e24801a08513a70001b880b8080006d0800355021ca9002c0359f001ea08005270f2dfc802c02a77c0066080058f015d7881aa04130c03ba824b7001aa074e3c0028080024157051c805008000c108003a1026ffd000408b92c00300800f5900129c803808002e300befc8004159c84001402525c004612ade8001408001df017510801c08000950219a88002080039706b584803c080325d06b8fc81a2080007f63e1d880120835140006644ce8004e,
  0x8003f500cfa8800e06193c00180802b6f004d5c80781484140054094e1400e20800851043ef08074376858004208001eb03067480365c4b6800421d7c34000a08057af0005a0806e01e26c000a0806d9900f2d08050080025134175080400800db70099f0815c06bb38008008ea31f0000288040080c3e30002e8802c080205f006ac0801008000a308000ef03d3e1002c080bb43003998801e08068c5007cac80287331dc00a20800d690208c8802c080023b00a3a081fe0800ae502a37c808a56c59003ac020ec801fe088a29f00009c8012025ff800260245b400540fd9c4008a080067f609cd0807031ac70007a080902300ac9c801808000fb00e4dc800a04d9e8005a080024b0093b4801a0803023000e3080e203ca8c002c08001c1080035f02689d00409780b4003c1b17c40014080eaeb0040e4802a080003b0800061cca6010040080160f0028808006080373f000564803c2068a400c8,
  0x758a60004208010fd010dc4803031e15c0036080011508001252e065100423aa07c0014080a82b00217c80180235f400d2b0fe1005800800c11001590806206f01c002a1f75e80040bd37c800a4079eb001aa0800445003a9c80e208009c7056658801833dc98003c080006b261f30803006de9000260800359009efc80120cede0002a0800049126c2c801e081267f000eb080220395ac0044086acdb0001b48034080cbff0003cc804e1ea0800006080004703ab0c803c0801a2f098ebc8090067fbc003001ef3c000c080017f021474806c61f74c002a080031308005990058690030080326b002238802a230f04002a0807685000750805608043a504246480c008002a500e74480d808035770005e4813002937c019a3bf6c0027408000351df448835c05762000400800665b2f620803c02e5d8004215e94c001212bb80002a09d92c005a,
  0x800fd303e05880080800ed100203880d20801723000a1c802e0814e87000888806c0800f4d00ab608030080001308004c72db40100120801f4b01152c8042080079f19405880260c343f3000004804c023b5c002416215c0060080685d00198c801e0a4b50003608006d300498c805408104a100093c804aa7e198000a2a39cc0014082a743000124808e08024190538b08030024870003027d71000ea080566b001e9c808a91ef780564080014b19b0c0801a080e5a5000634814208015bb00160880320802513002bac809408003010774e480320800a31007b88805a11370400220818e59000360808c0b0beb7000008801e0bc17c0012087af290000c8806c198cd00006080340f0458ec805408031c30023cc80460800a63174bd0803204d62c00223671e80044082dd3f0006e08078080006b0238708030089b100052083e8850001a4805a2957e8002a02c6940012080b04b000b4080860fdbd4000a,
  0x5ff3280090081ca0b0008888348b19468047408016b5001d7080320803001007de4801208003a1003f98801e081f3eb000154801608000ad03f0008012026fac006e080003d106d00804005c28000140800907d29e3880180800b93003da8802a080058f04126c808a0226400010074ca00008b150b0001c03acc80020790b880012080139100166c8004081937b00072c8006081fa030001e080025ea5540028098403700000c805c080141b003d3c80067dceb80016d6ae740032086e02900005880e47e0c70001e080005302dbcc8048080ace7000a2481d402d08c048c27667402ca0849be500031080181497a0001cd9c038000e0b5ec4002e0800edb0013b080aa080032901050480400800cf703822c801208002770148c8801208001cf0800209013d1d001808003c700c924801e08ab6b3000048809098e938005c080232f001c708046042234000c080686300a9d48012,
  0x8bd5800301737d80020096ca4d0000288034080269f00e670800c08000c10800151015c7900620802d1f0bd3d4800a08020ef05c640804207b2f4000e0805cdd006560808408087bb0048b880060802fdb001054801c080119b27a89c807a067160004605256c0116080105101d9f8802408001df01e260802408000a308002f5092c490004434730001a1fe0dc001608089d10019b0805c0800a6105127888d04a31e800de0cdc0c00340800949039da480122c2230002a0afb6c000e080f047000520806469058800240802d070081f08044080028d016a38801c0834d090000f0800208025cf02776c800a0800c8901e6d88006046b24002a08116f50008e880444aa590008808007555160c0800e08008f91861fc800410000110f42fc8026080079f41da7080220ba4440104080eb3100019480460800935008f88802c04c52000042b30c8000808000b303a8b8805e6d826400ec080060d00c3148076,
  0x830a1900005080ae080ad45001f0c8046080472f03f2b8806c4e1a70000808005d500262080ea08004bd1640bc8036617320005408077cf000658800a04620c0042080010703c2a080180800ce5009f3080020ea89c004e0819b7d001c108082adaf9c00ba0800071080021d2925a901324c0dac062603d288016e08024050006ec80102ce7dc0096080023302f1c080e0027e0000100ec2200008098a2c5000010800c89334800b22369c4000e08b8c750000388010037d88002a09897c00780951b4003c080aa71002904800e6acc40000408001a5080089f00ae49002c0802485009b60801230e86400700254ac00260800c5f01a9f0801c084fefb0002288020ad15380058d877b8003c0800529124830802c0800d010c13a880c0041e58004e0800925b5f69c8042080046900aa9882c80800851031998854008011e70088f880a4080260b0165e0800c0a78780028,
  0xa127d700000882108483f800c60f08fc001c01a364000c0800fa342561c80204322e4003008013ed002cec803a0ec328002c0590f0000a0800239b9138480060a03b0004202a3fc000e080e95f0004308028080f503000120805408019310111d880305c72b800122cd0fc00240800fd3079d6480680805f35000374804c080068500240c81f236cba0054e0804ed1002ecc802208009c70021008024080a795008c2880300804cf3022668802407e87000140daf180022080017b334ecc800208005170074e0803c0d4d280022084478300009c8038ad834c000c0800c61002bdc800c08029ed00d99c80760f7fc800780800509081c78804e08b789300003c805c0803b5f0008a48010083f00d00036c8104080e22b003e0c80c40805b79005544838a0801c73003570826c669d88004e080028d08002cf00964500f042d99c000615b7d0003a080289702298c80120cbc280014,
  0x81cfbd000084800635e14000020800679025ea480180800d8d4aa2e4801e08058ff0003d080300800061130430803c0800043097408803a588aa40044ad0a4c003607edf0004c052c68001e111b94000c0800815002724800e04fa680088080004708001b115ee390030456468001aa9391c006a08016ed002670800811c180009601b80c00964447b80136081f5850000fc82be08005a70dee40802008021b50808008480086a71d00010080180800647009b90805a08061c700122c80d83d0f34002201ff08004a782114001c08004bd02f79c801217728800381a726800180806ae700065880040800eb902e650801403740800340800329008a00804e13e8c400201b512c00720801139009d4080065914dc001c0801e8f00c4d480440801ce10c0a948228080184306811c812008012c100797c80220800a990020a08044097ef800ee0800883dc323c8392,
  0xab0cc005c0805cc901c22c800a01a250001208043ed0003fc803e0800b93505bd080b2080013d0f756c800e08004fd006cb080065b4adc010808014e704e6148088a8168c000808002f90081ac801608004550551b880f20e54bc012415681c003625c530001499aac80082352d0402720801a210058a0800a08031ed00e63482a80802cb30027dc81c00cdbfc0078098829100000c8096049aa0009614ad4400b088ca74000c0800b6500832c800408006f10131c480260807fcd000f6880ba0800eb7003b8c800c149e840078ade06c00cc779024000a0bfc40006e0801cf306c464800a0802e3f0b70f0806816da8000040800c310068e8817a0bc37c003c08005b300684c8102054108003cd634700032942c7400180801607001afc801e08006fb12e7408016083e83100060c80380803d330005148502aef66000c01de9e0026a,
  0x21d024000a08040eb010fc8803c08ad261000060800e0802bfd00552480400873f1f0000fc81aa3dc83000c202bb94001e145d3000165c571c003cb844fc008cad611c00060800053080008b229fe9001e0800137117ac48058080751f00372c802004b3d4012a0800287008d48811a02844c025208003a9088f50800808218003764cb1a401dc05ccbc00240e10dc003a19b96000026a1e04000c080164f20539c800624ae9800b4080005303de70800c080115944c1b88052086214001408010790598c4801008006b901b4ec8014c57fac00166547f8002a0efe44007e0803b45000a08807ec1836c0026080a2310018a08034350b680090394d580020081bf23000668803004f8c80174b932f001e40811ccb000b2883926be88c002a2d90b0003a0805aa9000774801a1773580030080629b0023988076,
  0xa58f4011a06bb08001808007c93cd998800228a5640034384da4001408010210014d48060080538100086c80100814b850002c4806e0aed28009a080074f039c548006080015100b268800e0d7cd4002e0b21d000141b0db8001c1e55b0001a1b064c002a080010d08001a50174f9009a0801e0b031dac81fe29c7a80212ba116c02d030496c01021172300024028da800e80800337c077b8800c080169f004080800c080000b5c1fa880620585740012020080007006eca0009c2ffec8005c0800bc300dcf08028344220004e080501d0004a4803e09c748001e0800eed06692c80460800133080015d01d881004808016af071a9080800806367000eb0801e01a8c4005e08678b90000d880260830bff0009ac8208495ce4002a08019a3084ee880380800139021b38805a024af400ca154d1002127dc9bc008208009f5337788803e,
  0x80085f00aad880066bd34400402b3ca4006608005ab4dba708152113c2c00781a413400104276d4004208010e70017e8800cb44d4000262d152c000408050290087fc80960800a57bdb4c0801a08004cd6fb0e480b85f61fc00140800f4700111480a608023f3060b5880120801741000e1c800608001f3bee73880180410e800de080144d13383c81ee08127b700025082741f75c80170080035b79448880840800a130112a0800c08010fd07ef088010081cc31000168810403052001560809c3500724480280d4d0c007e0c73c800060802a4f000774801808037f700054c81b2080254b00578880161a0d0c0036442350005008005d50d54108028080009703810080560800455080071300659d005e0803dab004b4881460800053082f84802208095170044888020080009d080014b01f5b9009a8835540198080b867001e9c823611d96800060f1f9400100800727046b5480122374380036,
  0x9db50000c0800e2f00edc8805a325afc007e0e904800780801b370bdf888148072e8801ce38bcec0050081f99f0003348012920ed800ba082757d00007c8162080004f0800059210e91016c080035f01b0788012080276d0d929c80180244740014080062b01d44c802e2f616000140494f8000c08334270000e0801c04ef4800c608241510000848056375fd0009c0f6518019c08003f10315c08092080050b4c7b64802a0838d80118800a48008055a818001808016e10dbae8802e0803c0d012774808408103f9000ce4813a08010870ca6108072035d6401140800d690b88a48060205fe4000a08018d10d1f108048080919d008460808408247030011e8805a080040909dfec8006080bacb0066a88036a486740090080042dc1428c8122082395d0009688054080122319dd20850a09f2fc001c08001610ab2ac8020080eee100013c80160538c8001a0800a3901219c80c6,
  0x3626700036083f7a3000054801a02a5f0002e08703e50001ec8036249a9800b66f160c001257a0b8014e0800bb90170f4801e30f5a000a80800c310b3b5080720800581002bec83c6080001d080020b1e5fa1009e0804483006d6c8160080269f001644800c080033500bcf4802a032448000801cc48001c080fd0f0000f0800e285ac4001031d97c004a100002b44e520809c03095800b824343802c63e146400060800af30316a0803c053a98002204f4640056155518003a08030a30023ac8108080001d78054c806e0305a8042a032acc007e080470f0007388012080a4930013bc804401fa54002888d844004a01e5a80018080130701a438802a0801fd30cb9bc802808004930042548030040dac001e230748008c43abf000f40800ceb28bbe881b631f2cc0048080014b0800199015c3d0038080bb6900019c800c080479901e4c4802a,
  0x8001a531fa70803208c100100002c801e080314b000ad080780807fb5000f4081fc28bb5800fc080033d021db0802408018070fbf28802c0869f0000a0812a3700096c8020080078d0490f48196084ae790000f080149febd800c60800755002584807e0800d13004d00809c08000fb049ef88292b6a354014a080026908003b300693100cc05b8a800383294f800460800cfb07a6dc802c0801835029d1c80062f91c8007e07340c00460800f0705c13080b00869ddb000050802a2593640024cecbcc000c080025906dcf4808e17c22000e408001f782336881200800d4f02f5388138081aaf7001608804408252001422106240248082d08f0000ec8006021d40003c0803c4f005ed8810208014b1000d64816c092394001e080003508001cd56fd3100380223c0004852d4b0000c0370e800ac522fc00062070304006044db84001e080215f094b80800c20e2e8001c,
  0x80393d0011cc801e03b3c8004c080163d00663080080801633000f20804608099ad00143480380814aef00137c807e0800b6f00dd1880761379ac003808006c50210a4800a08007eb004cc8803008001b703802882b4707170008a0800a63001b5c810c05e0ec0086199e680096102154018401bda400fc471ce4008608000df158c8081a819605000300cbf70006e08002c502d8fc800c080032b0076c4801e083d529000620808a08062dd00076c801603612000840801ead1663c8806208041e7001a0c80640801619006bf480604c76ac00660800e216dca408044080763d000ff8814219b48c00d2080023300a4108188c2d680007e08012b901f2a4818c0800727043d748022082d0c5000108803e080b4350084948046080015b1748a0802608b512d00005c837028d7cc003808108df0001ac805808001854b600c805a4ac8e0000603279c009c02c90400265ad87000a0,
  0x2a9ddc000a080015d01189880080291580072084a855000304809c08013bb129d3c8028080127100387c805004dabc0144081ff1b0014e4815a080174116bb10811c080ecc90003b88076080556300d9ec80260884d850000a081a808011fb018a5081dc724e5801ce8e018c00820f685800300812095003408802c0988c0000612b4d4000a0802513006ea08054081a0ad00079880369e8494005408056b100093c80600800fd90660cc804808026f500210c8026085623f000038806608000d3080065301bbd50030a63c4c007e56fde0013c2bced8009836a4c804081b2d98003008011050026d8804608000e301ee1c80420e86f8002c0803b590050e080c4c084a8005c5204e0000a0825ab300021c803078f444007859fd3c007e08001b1297d80806c4174c801520ad50c00160800065080017b1b625900bc0802f57001d608022021b6400800eaa64000c,
  0x2c6700050713530004008092c30003f0802aa6f734008c080386f000604822e0803661003328801e3909ac00ae3dbef000780800d853e6b40801c0802a8903dba88048080267b0103f881be081ae8d0007fc820208000ef01d7a880080801f01007af8800c01ae90003c09eafe7000008800ab07684008020470c002808001c1b64fcc801e236fb8004417f290001010245000360802b99011d84803c1139dc002408001af01bbf480420800d550014a0801e0804d950003fc8110aa6fd40016089c001000018803c921d20005008017a5016b40807e0806a69005ce48040080159b07f974807408006fd2088348016080091d0f171080d808000e5018900827c1375c80392080247d000854800a0802a250093908048069b4000681d9ff0001e752e6c001008001b702bc8c800e027cc800460802363024a5c807e34521000140801639024ba88046445f5c0020,
  0x8000a302835080060801c33005cac8158080035f00464c80060222f8002807cab8001a20203c00180276a400240802acd00275c806a080065308007ed0033190174bc39700114080018501bf188122312754003c1bd48c00ba080036d069f6880540822b83000e5080600805437001b108210c09e3001060804b1f00234c80aa6a58900144518798015408040450008a0801e080dfab00018c802a02e770006e08068bd00148c800a03d860000257ba7c003a081f09d00007880a20846cff000114801e793188014c080038b007f1080ae3508dc009a080127914148082222dd43400de186780002c020b1800b42eaec0001c48ad58009e080127300e68c818016150400ee080025f1fe1b08030086341f0000f0805014d89000760828caf00087c801a0800251018310803a06c894008409093c003c080166d2b019480380822ad700008c805e,
  0xdd2b9000ec1ed3e801d412ca900016a86a2c0056080055d7b92d8800c180f80003a01d7cc002a07912800600783a8005a03ad9400c004662c0002080037134e740801243132c061816a83c00160800cb30020408030080018500fd2080140804109019e38802ad761d40010082e9c900081c801e0800017080016f0bb5d90066080003b08000e314bf2d00262185f0000c080105104a678809a19abd40072080038b0168c0802a08eecc011008003550719cc803a08000c7174378c04a080637f002f3c8010b318ac008a19afd000140aa5eaf000008807e027b6c0024028f64001c08085cd00027c804208001070283c8801a080329f00e0ec804608003f50064c8808408009a90047a0806008201790003608066080098f00ae248030bd6a5c000c0800067081114810e46230000360808ad7009264833c094d3400c60801d5d00e3d0806c2443c80054,
  0x800a9306dc00807c084859b0000488044080020949c28080640802653009b288008080480b0032988016dcc47c0072196ed800084cd408019608c186700005482c6595f7001aa01e40c00180800fd1048f14802208008156b21e8801eb8b84c005a0809cd9000228803006b508005a080025738eadc802c4a3854001008002a10060cc80960801d230058208078080046904281080320800cb300a21c801608c536b0000608008080883700acd0809a0803be102d62480060805a6700717080200c94d0010219b5cc01ea080141b0317b8800e081134005808020b9000b94802a04441800540889761000030803e08053fb00cecc80300478b401426cefd000e01c4ff001ae08002a59479ac81a40801367000d748036082ba5d000180801a22546c011e0801b3b001590803c91c87800300816a8001405641000060c81dc009c02c3e4003c0800493177a6480b2,
  0x800029080010d3689b9003c080017f2e8420800e080298303061c801c0800c07141864805ca9e97c00367ef9f804e6029b54004249eb6800060f8cfc007808376550001dc802808048e50058bc80620803aeb035d08803a08489b50001a4802a603900002a08001373d122c80d8087132100003c81f808009a9005ebc813e2005500062595b8c001c080070900f2dc80781c3c74001e113a1800b60800d4f00ed948022ac2ac800240800053080015b04fdd100140800d69006d88805e180aa400420f0438002c0801ca5008dd080040804c1b0004c8804214d9540108078cb4035c08007450fb3b480240802a01000f2c80060813dc90000c88052114eac00066bbf68002008079d90129f8802a080092b058ef4808e0800dfd40d47880142fe280012c08006d304d1b880060800acf002abc816c9cfeac022a08006bb01a410806603370c000401b87c0006080007f0293108008,
  0x816cf30000b48026081d0b70000e08028081e1850017d0804a080309104d704800a0801c4b005928802001cc58000427d1a0004a182f8c0016024d20005a4502ac00420800241044d18808a1086e40018080095f02bbe4800608009e30b7b288042080d7db000bac808a0800107080015b16ed81002a080124101b02480121b5538005c15adf001b41ada380068203ab8004e05a874004202319800180801ec1141e98800a0801475056fc4800c076f740072119b9800483103f800d4049d80017e91202401ac1412cc00604c132c01ea080281f002928814c080100f040600802808006cd002fd080a26c36240008080370703d2d4803a0820b1f00088880480802e790026e880080800c5f0ecc38809a4abc8c00ba080008308000b5041761001a0801b05001e1c809408313130002048168082430500008480d488e184004c08e170700003c80da0800133043b808034,
  0x8015170025c480360800aab002c688076084db5d00003c8020080062bd5b7348016044130009c0801cc909b4d880120800d7904f5fc81d603b8e8003608003710e0d5c801602fe50002c035668000c0800cc70060e0803c086ff47000118842c0800acf0395f083a80817e37000880801807d5d0001002a690003608023bf00ec34800c080074500efc48018082250d0003e480300800097360d1480a2080067f772d2880540a0e3000380800fef019f408024080110b006388801808002ef8465a8814402b9400066080a0b5000f8c8058425c9400c00a0dac000e080312700a8f8807808035ef0006f88046b643fc00186a62fc0024514ca40012080029501ee7080605b9cb0007227f32400140c28f4037855c2ec048c0b8de81000004809c0805bf100c274806c080abf5005f6c801008033a101fb548042097f68007208047390029dc802608004810bcff880580967f8001e,
  0x8032b30313f8801408000ad1ed57080f408002dd004e78801a080c98f000604801c08004250400bc802c6a0a9c00660803a6300b3088088080669b00e718806626aec4029a08005091a6bf8826635c4040006caa9f0003608004e10048d4801c53dd740080084ad9d000044802408015d7003484804006a95c00a2064e6001ee32d524004208057070008c0806408030cb000ac880c802ba98004e9d10540018113674003c0800cbb001394800c080d89100117480fa0817d47000108801e0801237002d24800808065fb00025c800a028338005c11b8800006080d99f00742c80160f1458009e080032b01a6bc800c0b9721f000004811e0800313013ab880363a35e4017408005cb5f942482524c41c00368080c02f000410800a08008e16e571c801208082850007c880420803dcf001a64801e080020b00dba880507c27b800220800d030dffa48014080fff1000394802eaa06d0000e,
  0x8068ed00c804806299f520003008002f9006500801ec500b4005a0800a3100b69080540804577000e08806c596a5001b00801ae3000cb08064037458000cb8c7d0009e13795c001008115e700069c805a7c05c0006608005bf010a048020074e7c048008119750001fc8312aaccb0001e41dee40022ae3f9000300802bcd00927080120801777050eec80020b7d5800480805d47000418801c5e9440002606cb24008e0800e5d0216a88048080009d02a6a88006087055f00003c803c0803e6301791c8008080309500f9348072080e755002e3080240803b0300239880040801eef001c80804e0701ac009608000490b7228808008010f3073da8805e99d6a4005a08000830e764880920242740172a2354001e00800dff008b8081da09a8a9900000c804201cab800423cfb64004a110cf000060bcad3b000004802e0c83e8003e0803199014534803a,
  0x9bb75c005421781c000a0801279009288807e080425302036480125f42e80006080aabf00087c80060b9820001e080038b0191f482302253bc0082bbad000158080036d4ff070826808038c5023280802a0329f40060053d3c003e0b8ab0000c0800c07061b6880960d6c64010608013ed0daa6080a8080118d048750800c136ae800c284a8a4004601c848002a0800ce50259a480180800581b7c1bc80140642140028089edcd0000e481580822b1f00022c809cbd5f84006a08191e1000e10805c0803fad008998802a049004005e08008cb03a12880f008024430013f881c4080049d0035c08400117fc000d80800be1002490802008020c3043bb080120800a81051acc807c2fdc24001808067cd0002ac80720800013080004318ed61001e0203f400a2c2bc20002c081869700035880100801b730cafc8801a080a511003a34801ecea56800a0084eb8002a,
  0x5940d8000206bc2400540800833084764802809afbc005608005bf0046a080040974137000018802c08022db004400801608a413b00003c81a40800c31002bd483f60815a0d00012081f8a643d000b408009710692b880481000071061ff8802c5c236000580fbb50013e080037702987480123517b0000e18620c001e0811ccf0041488066080139d000ed4801803998c0060080cdd900283480062a20b000480806d0d000ce0803c25586800241ce820002219be4c006033a86c0038111754000602c560002a1b019400fa349ff8008c080055d69d540826a08096cb0077ec8292081423d000828805a095a327000024800e0803ffd00639880160800dc702190c80382838f40102082c75b00030882144dc5b0003c080058f0057a880540804505036cf0802c08010fd2ac0c880340a54b0003e01da34000a081b400104afc8580012,
  0xee9a8000c767f60000cdc22080030081aa7300009880420800de73ecc0c80369113080060529a78002e0800a630038c4800e1f7c80000c0d58680016080187d066dec80300c25ec00981b0b1401368f5a400014080043fbe0f48800c690b00006408007370024d8801a0800287094a0c8048080049390e3ec80060801a230009b8804c0807d4d000990804a087f54100002c804c1df8d4002c09a0fc0006080030125244080047a00b8005c080c81100208080a8041890008e0803bcb00998480cc0804d05016d3482d608009a90026708090038550002c346e68004c080033b02dfc0801e06f8dc0044080122b038ef4801c0822c5b0000b4813a0801d350198d08108080a70f0001c0818a0918bb90000248024080e25b00582c802c08d925500002c801211c9980112080070900314480300279e400f80fff14001e080017b2aa6e88012278eac0046,
  0x800fbb00bd9c802a7194c0003e0802ec306349c80120800be10f8720802e0802a970528e48032080c1970001a080060801ec10024ac8042080546d00cfd0800c08054e90013588012080259f0d51248082089c8ed0000f08098019ea000ee08009e301343482ba0800b9b1d1c7080100dec90021008011051b993082d042e25000200c1df000240811225001a68801e080e357000154802a0f6698004c973200001e080da0b000ad48092084d36f0003a08030083d651000040803004f7e0005e080079f00231c80180800833012b1c8006080263b00334880aa08066f5005f748022565d7000f60800fb50035f4806808015c50044bc801e081fc97001438800c98d8c0000a0800cb96f6bac803208001c108004430095d9003c8b0ab0004808017b9001fc081840519780096534a4400de080032b02cbb0862a02d7bc0020029da4002408092d700037c80be070c9800060ba54c0008353d340012,
  0x1f28d801d402909000180594e0002e08000df08003e5045bdd000c01a244001a203e18002e23ce440068463414004808001d3069c1c801619b990000863e84000360800bf500d0c48040080010704fc8c800c08007c906eab4801e0bf400008a0801e0700081c8060849eac00560827239000c8080b21c7bec00c00800c77006edc81262fcdf0010e08003370137648360081e26b00159c800608ef13d0000488032082922b0000bc80cc17f6cc01120805315003af8818c15fc300048b504a0003e01a404005a6023b0000c18ad48002e08003592d3a5c80020800373008008801c08006d90030c08050059ce0006c4354e8002a02eb1c00540803b590263fc808a169d6800dc0800283007980842c07d0280050080143b016b98803c0523f000042ca34800600800c111cc57880201217f8002a1ec1540010,
  0x815da9000dec803095dd8c0224035e64013008bf9c500002481324df9280306085f84f00018c81c8a81b6c002002254c00122a28b8004c0800419d6d6108008d4b40000062810bc000c08ce827000014805a080e5800180802821004b3880400e68f8001a0ba862f000004800608026f5001568800408014b11a0f7080600543300068060a600046080068304f11c80cc0800b3f008de480fc0801807002ae4827e0a716c3000008839c08027b90036708094056bf8002a0800e7d1be6f480ba88caa0015008016af228fc0800687e7cc0020328e74001e0b8838001e7f0384000c15916400600801505004f4c80180377fc000a02952000300800755005b8080200b36c000b4080099b003ad8806408000ef064ad0806e080681700e834807c096eefb00000c810e10a160036008001850241e0814673de0400ba24b32001d4,
  0x800f53036fe8801604af4c000e08032b3071ff080060440fc000c08056e700f464804205a0080054081b2e90000e0801c0c7f3800023e8d6c001c028f8c007ace8b58010e049784001c07830c00c6080023305131880b6080f56b00161c80180800b11007de48018080008308000ad02b9cd002454ed5c001e0800377186d18807c080259f001470804807ad00003008006b9003ba08002025f9400a00807be9000384811c2b6bbc01660800779002ce881220808ebd0071a4819808f43c9000014835408006fb08b5d480100802acd00071480421f86a80008248bd8002e11ee540014080025724684480280808a8500c09c800c08002935384dc800e0800c0700cb80808a0800fbb00721c8042536ae8002401e920001c0800fd30035288084080067901ea20801283eefc001e757500002a0a48a8500000c810422dfd40004081ab4b000b6480861000029232a9080be,
  0x1fc440140396bb4006608049e500d8b880ea1c5f940046049cf8001a08271e7000104800402f994001a052058008213d634000808006830e2ffc801608004271c5f48803008005d50678a8801e08026cb08c27480666cc6900002979fcc008e360750006eb410fc033a08029f3000b40808a0804bb500afd4802c080ecbf00070c8024081c45100019c8022097ae8000c0800c7702313082ac08001a33b1738823a9a49ac01680805e2b0028d4801a2d062000100800b9b0029408014020918000c0800a39002b008030080010f080016f1b6ca1000c08007eb058da8800603368c00600800cb9028954800a9fb8f8001a081610b00033480280800089078ec4802c08018710a9604801e0807e05000770808808000170800061d9a5810020080188f003640804c4ed66800322ac0d4003c0800ef9013f34800608002e704804080240800c9511d48880e80801bef0058f883c63c9dec0032,
  0x800581029b1080a6134cac000654c6180014080625100b2d0805e080042500ac74801e9ec8c8003c0800265547800801e053f64009608f7a80018182c88000808017772abb8880120a3b64006608410ab000578800acdf35c002008007c30800935001f9d0030080ca930002e4805e08005db1e5ce88090083a7170002888006080021d008ed4801408000df17d4ac85bc0800971007d94800c11e1ac0012761a3000080613a00028080010d08002cf02dff1000202f4d4003c08010a302c39c800a148e00001e080576d00b4248006d80df8001a02ac1400b4080028d1449448010080017f02277c80260877dc500007080640556c801fa2c5bec00060841d91000208801c080009546b690803e08b7f1d0000148004080011b080013d229af5002401bfe40066151db80024d93590014408007570036788204081b64f000e40806e0800751004c0c80cc0800d4f00259c81981f4e240094,
  0x8003470058ec803c1ca01c030209cc727000008807202d644004208720000480228d000300803c0d0004f08004087648002a08001c92c7654806008413b300003c80c608000b30e9028807e080ffc7000594817c08005b3005a3482e008306fd0005648030454bb4000c047e1400aa01c13800120831c2d0001ac806003f0ec0072080003505c360802e18ecf4006803fe5c0040080ff4d000d2c807a07f48000220800c6d0027e4805c057b5c00300ba9bc0004080f21b00132c800cc8d2f4006cc04b54009e08043ed0018108028080098501f4a081040800ac10bfc4880ca0802b3100186c86fe0801051009ed88048c1e2c8001e08321c50001dc8028b5ec0c001a96c508002208077d50065dc804408028d9036ae48046575520001e0810003001e6c802a2777100054080fe1d001218801e0a8144001a1edd38007c08008a5cb6ac08068,
  0x8316ec001803d274011e080112d0171488002080509f00977c846008002390ed60c8228090efa10000248050282c2c00100989f1d00000c806e080ffa7000148803608008150072f4805808001c906b4cc802610000c50499c0801808039cd00c5b0802a025324001e7af680005a5dd13c00b8139134000e7d02c0004c0654d8000c08016cf003930800e101894000a080009708000a3247ce10062080595d0225f480d20551f8003c080067902a680802a1a418400940829d1d00006c818616e0a800aa081662b0000bc833c040c7c0492817a18006c08151750011908010080083f460ad0803c1b37c800120801931006654801408238c300007c80462f0f40004e0801b2f0143ac8018045ef4001275a830000635ff6400240801d1b04a64c80365f0070000c08007271116d8803208005170282bc8016b94f480002080006102f9ec8004186d8c003c,
  0x81596b0001d0801c080041908004d50053e90012080021d0091a4805008072e30002b480360813379000a5880a003b20800660831c9100024c8036080006b197cd08014aca9f8001e9189ac0090081470700275c8010081f16300069c800608000e90320408050a386a0009cbea1b8003602593c005802154c0026080021d314980805408036070322288148019f38063232798c017e5c947800483812580026080e4e90059ec804608067e50025808030080161508e020800c08007617ab9088020734018006a6ca62c003c01ce84000680f8500030142110003c4709b80024082b0cd000150801a080ca0100643480300bd81a9000004802a8f721800280801dc500a5a88008723208003c08025b1015f50804c080788301819880240803509055e30800e080ae2300112c8064020c34007a0800b2300e3f8801e080015b07001c80180253f40018082686700050c803c,
  0x110f70001408012310089d8804214b2bc007e080435702d4888408237e0802b2082d4f90002ec83000bd68c000a0800fad025bc08054a12f08000e2390440088080016113e6e480300877c8700006c803c08060df0030548030373b24000c0800a5703ed84802009a2e0b00001c80180883f1100013c800a22cc68005c08003cb21ec6080044348f800140800cf7002090805e08e0e51000024801a0850a31000040807c081317b0017b8804205d7d4001a05069000820800a21002f948030080e1830001748042040ab80054080891100768080028d21740016080021d4206908078080aee9009de080060385440048300000363888c812c08007db0804e4803208010e705e67881ae242994007208001df824ef8857c06c8100126078f240020080cbd10083e48036080d31500839880344bf4b00030081ac990009f080380840403000160803cc82748003ca0dd700030,
  0x1d827000820800611a3937480481388c401800800de700a40480c002aabc013a08003e500789880067d378c00782ab23c00481890f4002a080285100209884c8080067908007b5002bb9004c080ba2b000240803008f798d000060808a08099d70074f481440acc2fd00000c8026049fa8001e0ec5c40028037254001a08003b9242c488060c23f98000608061910015f4800408000a708002bd0187bd00120800db729de40803c0addd8004407b34000040809f370012d880ba9ba21c005063df6c009a081693f001c5080080800f4304c5a084fe08016d9016bac832e0800185030e288026083cd5d00004480160809b930003908054089e91d000048805c0801a7d011170803408001fd080091d007ae90168624b280024080041b3a4f10801a083eb3f00022c804c08052810013ec802617d9f800181f0958001668bee4004e08020330361e08012083f88700003c80320800251155c48801c1a0be00078,
  0x69fcd000120808f230060dc80784c567400160800a57001b308036057f9c001a249910003a08001eb007a34801a080092b0fd6188088080782b002058810e08201970004ec801803f5dc005002f81c02a4080015d0a178480d2080004f08001915d5701000e080194903628c80c6a3fd78000cbfb9c0000a08cfe3300002480bc46e9dc0006142bb800420817c590001dc82a608024cb084c68801288a9140058082a45d000ccc8002140500008a080177700f82c80880800593005f4c801e082f36b0001208030080031dd491c0806cae7ba80090080015d06fdf880260800b6f001474801e080a85f002cc080520bc52c03ec080a693002ffc802ad879300016d9e4a4005a88e6f0002a663f6c0018080139d0056c480680f8e0c001608000b3065010803c080179f0066788012080187f002eec80b60802f81017a38807201c12c0036c631180058082309f000078805c,
  0x801e8901b9b4805003411400180f585400acc801cc002c08077ef0005ec804e080107b164f98800c08013572fc1208058301b300146a2b48c01f00660b40284082b1d70006c480be060840027602058c001a01b0e00012080025f00f0ac800a79b6a80002081e1510008cc80220455a0002c05d388002a0b88f4009c0800223d9f2ec803a375af80032063a8400ae5f21c8001e05d8e4000a28990800746be2b000340aad4801c403f3200046080148d044ff4800828cd8c008e080050b20a6a88062081fbfb00008c805a080de970049708078d064c002501dd2a0000203079c002e080055d035ac0802a08006830227c480a8080031d01458c800e056c8000300800a93001c60802815d5f000740802ec301640881f608000610c2fc4802a0ce80801f203c3fc00a20802b69000d808008,
  0x80300d07d250801a083bae300008c800c38729c00fa05cd300038122e000352080027700f7ec81c808705b30000548030134f1c0060080011b034cd4802c088a0d70000d4800ac4b840005c067538001208a363900001c800625e3c8000c0800d8d08d7c0810203c784000a0804b7700046882f4100000b08000436b34c140081a62900058160080016808002a1022dd080480800cf7031c20801a15a3f4000c619e1400580801d4b005a54804a088f49d00011080be0807b5f00140483bc0712cc002a0801d35000de8805e080026508003fd01cdad000e059ef0000ab70dec0032080074f3669f8803608784570000f4803a08043cf02b7288348c12d980036413844001a0803afd00b8d880300748e800a208cd48700008c80280bb65c00481da9cc008c23545400880803cf700204c80020802c8700d4a88012089524001e03c8f8002203ba3c00c0,
  0xc3b54001227e578000a0a4e53900000c802009417400e401ec14000608192b50001a08040080186705d06080380802f4d000cb084d20935b3900000c80ea16d478003e067edc004c080e75500012c8078080415900524480261863c80096085a1b500007480100801b55000a748008069e5c000c080013902441c805408003a902bd8c802a033248016c0801c8b014ee0810a08007cd0407a48018d38ee4001e0877f5d0000208058bc99700078080015118bb80c050080c07d00a8a08016097ed8100000c801e0800c9d73c368819408000b5036b3084300801a05003ed0802a59943c004e080018d319200800c08014a1048e888002697a0c0082031da0004a0802773003704804806af7c004e080010108001af01b5e100220801391004a348066080136707d1f08006082771b00012c8036080090520db8880420800679043cec80e47c965c0272081937900164880be08075970002f4801a080b0510014788004,
  0x800d69081d208002082f90b00008c800c20ab74001c08021a100891c80320591c8006c842a700060ae7390000608006c542870480160800c830022c880440801d4b10da10802a1923c40006147b300078080c25d000400802e0801d871045448036357a080056084ab8100004c813c080429d000a1480a208017e90803d0807a080453100104c8006080a37b0012708030926890001e080067f02864c802a08003f106e320803c0800089028708803008058d30007e8800646d6bc00420800e3b0030e880ae080352d0037548022080012501aaa8812cd94e8004160aa854001c327384002417e71c0014081992700029c801e0816a8900031080040e146800ce080013900ec24804c0800a9903665480da08000a302db808052082684b000bc480f0080048b13b0fc80bc081b13d00046480b42ac29c004e08047dd032c80804608007cf1cc8fc80c6094ed8000281133400120838a1f0002c0802a,
  0x1922ec001668d9780008080abb90001b8801808008e102349880060801c8b00786480168a8520007a36c17c000401b9fc009008002cf007ac4805a969930003c080064dc635e880200801b410060288222b74f1c06ae080d3750018388082227b440012084af030001508018080023b063a20804e0957cc006e0801a2100c148800c08018c10298908010211110001eb6dffc00d4081bfa9001414806cac4174000a032d60000c08000a301abf88026152c5c0016080586d0013b0802008024f700e8908078510760001e4bb52400341f6254000e081da0000408008dd080178800c080004f08007ed037801003c04ccc800b408004b100e460803808022090050f0817208051e301dcf480de081cd830014d081320800acf03387c81500802419018aa484a40807a690171cc803e9658880024099200000c247088002a05050400781fd9440022,
  0x800065066dbc80140800e717338dc800a25120800144d31b0000a5f6fac006e0831ec70000e080d20801ec70091248070d7abf4015e080019908001df00d66102a01c31e0004608001150d022480021ef8f000a865164000165b39140032080178d03e93080760803fcd000d1480561e64a8001003b838007228038c00660362b8003c16b57000623917a4005e0813283001410807e39a2b4006e080307902444881c82e87a804740800293007180801c0841be10000d880081d5d0800ca0432540038946bbc0022080044f15669080240815af300010880241471e00006080375d05a4ec806c08032350014ac802a0bdb280050080271900e3a8801e080928d001b4480220801e0b000768801a1f9dfc00582f16b4004a72ff50017278ba9c00241a2bb40078be1b5c002a08009eb0736e080300800a3d07e6c0803e,
  0x30c74004608029c30005b8805a09bdb3d00000c801e0801613006af88044080b6db000140803689887400120802a4f002ed080100347d0000c0800a677bb9e88066088d751000084818865b5340178080169f003bc4804408087c500147480b40805aa100037c8016859ad0000e0293e4004608001a3125d788018085b7800aa080202d0e524c80644b942c01be0805d3100df60804208000c708001910e342d012c080023b0227a4803401b84c001e22fb60001e080c01300071480840801d63001d0480128d6108002091cfd800300814c650006e8801602d3b400e0070cdc00c0083205700024483b8243b9400c81a40ac0052083e8d30002888014119d200010080377f068c408090100000bd4a5a080ba0800c4102bf5c800c08000a318995482ee073878006e07073c00d20804847000c98804c1d68e0000202f4a4005e080006b065e20802c09b608000a,
  0x8011c5053cb88060080028d01e8b8802005a5c8005808005090076f88006173574000e029fb005fe0963f2700000c818208000a308000ef051d7100821d148c00060a16a0001e080034701e2348038080012501903c802808ea74900003c8012080095502eec0806608015b501bd14800c080025914bbb480022581a800249d5e900052080052f0066fc806208082bd004e988054048500002208a5f4000e080135d0011608136080059308dbc4801a02200000540801efd0007b880660803e29015cf480040801d7b003e64803e080753d004cb8800a08cd0c00980800c2552fc84803a0801855000e1084220804253000fac8036081ee0001c080004729a6a8805cbd8230005a240a94046603f6300002080033536dc24800c13ceec000a2a3300002601bb0c0016072378003c065a3000260800455007684803a080bd4f0058b0800e048bbc004c3f7cd4002c,
  0x3def0c004a45cef8006c065180004e471104002e08002230e5f98801e080509f0003e48008083c4bb0000748006080f8f900329080c40800337013d28813e28e5f4006e024fb002320803215038b5c809e0808bd5001690805208023f9006bf4816e080074500f4b08078080e3ff0012c080900800ffd31b36080c2080070901145c800608002b30583f0801808004930caba0801e0800335006674816c08184c90002ac804208021350031088002080064dad654c804808003fb2b42b4802e0800ed10014e8802408001190457b080c8abd000024c08009ad00b5888474120b80008e08192b30003e48056568588000a6a971c0020080ba7d0007fc800c41c08400be08000c1150e1080420801bbf00dfd4804808200b3000204800c080014b02e224801803a8e4002a080188f00096080480802aeb053c10800c0802fdd0088388038080b501000de8801e080079d0f413c800a0800e21001428805a080015b0bac84803221782000ac,
  0x80337f008ad880540800bc3081840800808000a3080015d211971002a7b259c001612dad0003c031758008097f5c800c609f59c00ca05ca48003c03afe0002408000a7058c088020080032b06c9f8805442893000129fc05c001008309bf000624807a0ae2680454086750500003080060800bfb05277c842208008bd0025c0803a8cb89c003c01b6fc000e0815869000298806c0216e0000607c78c002418fafc002220e818004813c6f8007a08031c700640c800a0800dbd007d108008080016108001b70524e100460800d3f0098948030080733d001ca48114080201d077fac80e0080e43b000184807cc211bc000c080023308002ef0224050062418a3800c66e026c003a08003a19bc53882f008035c30487d883701c0bd800268902ac00a6081165900066080d8080009501c2f0808c08003d70066f8803408001b1043230800c0800bb9189198802608001df00938c8010,
  0x73a2ac00040801c090146dc802408aefc500008480300800125044a6c801a10cf18005e041d3c008022beec005401dd34000a01e600028a25273c063c08009c701fbbc817405b304001c0801a3500ff3c80180803a1f0482dc8006180678000e08008e903afc4801c080380505dce4800202d2c0002814ef5000120801445000ffc8026148c000058167cd000180803e23047520804e23b11c000e08002ef01d698800408000df080028701ba21002008008ef57c1a0801e63ffec00fa080001f08000299d52110036081116d0001bc801a0d4e900004024ca8001a080a207001d74808405356c001e9304f0007603e184003c1ffb6c002a0819dff0003d8817a08002cf0167c4831a08310bb0000b082c2081c94f000384801408214550000dc801c08037f3015e34805a339b8800020803b9b0006f4800c083ab590003f4801608660950002108008081b9fd000400804c,
  0x80074b002cb8800227551c001e084f32d00003880180b58363000008801e08021b308898480060c1b20004e266c0c00ba0a2a39f000010801628cb8400120801349051b40807e02597400ba0818049001590800c0809e0b0013f8807808009430482b8808c0801795034b50800a08006df0022bc8020224a040030080b2d300188c804208004a30082588072080001f08000fb07453d005a080910300e3e0801625ea4400c296c9b003165b6b24005644930800780800293037858800625222c0034080e717000264801a753ac000180819ecd0004f0804e1c3874000a8611e0002a08019db000ad480123a5a980014081c6db000140803a53ff7c00ec16186c01e604deb80354080029500d180800a1e4d34002a08002810da928801808006837ab5a8804a0806ebd00047c800c0dca0c00360c07300046423864002a08020ff0e0d30801808016e10009c08032,
  0x452b0400100826087000114803808005d53c3fd4800a79dc400050080468b0406a080640802d3b0144d880e60814953000c448040080020912f93c8044344fd4042c080006d05c38c84a40811cb300013480060260f8012a02436c00085d8a2c003a080017b0be2008078081bcad0001508038080a1a50068208030080909b0002c0800a0801b23083bd4802a0802a6501d9b8802408004a308e710801e0732e4001e08000671a77c88026040fe40004080dabd003234800c107cf400120d9668006c532410003e080481d00057480101d391c000c080a7e3000294801808003d70151a48038080ae9b003ee4803a08146290039488024203160007408004cf002f08801c0801241118380811c08028d50071788052080170f00252c80ce0801529008b888142080352d00153c808430ee5c0150080078d0220ec854608003730197d0800208000ef01454c806408003c70bf514802608089630002f88054370330001c,
  0x2a7bd401aa01f358002208002abb7acec807208c1dff000030804e195f3c0014060dc4007049700400240208bc00420801fa50a7dc0801e0e4eac004e0805e7501dd78802413b2a0000e7eb5040034066384004a08001751cdd9880360801af305ab6c80e4b0ab6c014e08000c10800481048a3900c80800ce30062d880540806f9d000400805a0589cc003408000bf03026480363c2da8002408230530000f0800c1151580006cc8acc000c08069bb019884806602a43803f2080033700958c82440213fc004808000b5014fac8006080089b12606080f208036f70201ec8012080002f08000c715b7890004080221b027450801e05484c004a91d8c00010080024103c7e08006254ff4001ea870c80032b9cfbc001e02244800a2092fd400120322d0000c080b1110001e880f010ff28002e0803ec300b55c806040bda4002c,
  0xa6548400460853aa9000030800c0800e7d009f7880300868e690001c88096081e527000264804408003e5004114807002109c00627ec16002be0c5744000c0800eb1011704800a0bdbe800560cb494004808dcc4002e08002b308d8a0804887de300008080047f05144080340800097182658823a0817bcf001fa483ce02ee8800220801f750009fc80060815d63000108804a01d6d4007029b74c00c0080007f69a3ec801a08503bd000170804047eef000080904c0002269552c001a080013d471f08809408208b7001020800208e306900006480b40c03dc008e08002dd0a9bd880bc0801ebb006fe0802a0808ee700f8248070023ed4024c08ebfd900002480260239d800b4036920003a080011900e214804a0784a8009612035c00486899fc019e4f44a0011458eb08004e0800757003154800a160128003244d394009c,
  0x270e8001c0800133039630802a080bc03006bc4802c060cc40004080033704206c80780f83ac0030088c5c00781e092400a4080023900ba4480ae01b578018649e19c0262080109100dab8804a1fd32400584c0be400365ece480026404644008e080269b03fa50805608002950085348108817c54029e5d6fa8009631aebc0024123b1c00440800823019ebc800a0800607004f0880540800d01066ae08012080009713c7ac80e00247cc002802aad40068081227b000c1480280800d79002f7c807e0328b0000608018f50310ec800808007ed00cafc801808df6400820802e370008408014080059f02e508809409e07000800801cc911aeb085a0a0fed00022080038b0d494c80420801a050013c8802406f660006008000fb0880e0801401bff8000c080116f0741e0800a0817a3700168c80480800065080020b1db2fd0050026d640030,
  0x808d790081c8802a07860400460800b650e2f688008bd26d8001608000894032248066131e8000140800fd300245880a00803e2f002c58807e2bc04400560f5ad0001008011d70fa410800c080c7ff008088804e056ff4004808000bf047634804220b3f8006608114b9001be4823c08055fd00b4ec823208001010dbae080448613c801a2081631b000294813e0802b4f0232988168080142117f1a88002091cff5000014803408bfb4b0000548030037c4400081bc3f4002e083f1f70001b0801829652000140b2948000a0800a6f2a566480aa01ae7000be086d7a500002480720970500002080095f58367c80120a8297d000008800c4f4dd0002408044ad014bb88028081db070002588014a577b0003c0800c25003868807808004a30274e88366032bcc02140800a9f2958e48008080039707592c805e214cf8008c091ab000060630c400a23db220000c,
  0xed0ec00583e8344002408001330e7bdc8050d48f0c007c2d9fcc006008062ad0006fc80420f783000266ceb6c01980800b1b00184c81680803127006bbc80b808094c02ee17fbf8011410000438407b0800e030e2c001808004810060c480280800fa33de2dc800e026fa8002a0800779065384805e08014e308bde880c0080009708001190342d90174081fef7000a8080c0080085906930080180800b8d010050803c04b738002008042cb034288805a08021e900d8a480780811da10002bc8054080150b007ccc80040805fb302526c800edad9e800060800949001834808208000c5040ae8808c4cd9800432081fb3d00068c801c0c759c00180817a0b000324803608029110067f880e01777e8030c3d22b0002a026f8c003c0809f43000184805e080115f099468807e1608cc0030080020b00ef7c801208001d30b7408801498ddc00016080a1b700654c8030080061700837c8026,
  0x803437001aa4815c1a56ac000408015672487e480120805bf1006798802a080332b02498480020802419014e0080180811ea3000110807008001e71079d08018025740001e080283f012edc80720802867000de0800208069c500a3fc804806bb64001cbb8bf4002a0801369028f808012080001d2003dc80a22553180096632dfc003008009c711e89c803202564800ca08002cf0098348060d0bbf400a404616c002e45dd1000180807039003f00800608000970ceeec8014081975f0001e480284bdfa400500872b1b00004482cac37c48010e102a24020802c3ac01dc08002e702a7cc80045330c400de09ab6000422851a4002a7cc008001219f62c000e0803ec30484888004080035f9a2a80801e080005908004e108f16d003c0febd4003808030b90066348040040c740032080294700414881ea675654007403f7e40018080585d0053cc8024,
  0x985afc00a808218ab0007b4807608000b50321908020081827b0005b080580800f4d001fe0804e036fe400360801d41067968806c08000bf08001cf01e3c100a4080224b0016b880e41a8eb002fe080377f00723c800c098e2c00540605dc003002a5dc00a2080164f200c70807e05bc5c016808dc09f00003c800e05dc080006584e04003c08006df0800a390021d50378282524009a02214000801a02c0001c080035b102af88018036d9800080800175016fa8802a0815a510004cc80100830083000084801808012290026c480080238ac00660904705000038800c0293f0001002a3f0006608008212a94d4802a081f82500027080780801e2f060300810a06ffa400520801855007638806603f8dc0014080116f01a69c802208046df007c50801e08063c100098480c80eefc403240308140210080990d00b11c809a0ce3280018080059f00355880360350dc01e8,
  0x802a0100484c801208001a500a460804608027a70105cc80b660e78800240800c892308a0802e8fbf44001802511c003804943c0072d7ef00007008001510682e0801414acf8013009e77ed0000188026080099b0580b480120800bfb1cee188028080017b1701d88014080024b0c2e708058080001d5ca0008002364fac002a11ef2800be0800067080007f3404ad00da08002510800337015ab900ac17f9a0008a08028d90023dc820635e60000fa18e484014c0800e9b02a65c80cc0806a67000844816c0808bd500095480f6087df8000e02be74002808008ef24aa3480241cf17c000808006a30025b4804e023bb80036,
]

theorem S0 : RSFrame.seg 52999990000000 52999990998182 0x410410410110504514004555144504415450515410515514104141551005451114514514504015514505514555544555455554415551515554551555555555551515555555454515554415514515515555515455514555555555554555555515515555555555555555554555555555515555515555515555155555555555555555555555555555555555555555555555555555515555555555555554555455555555555555555555555555555554555555555555555555555555555555515555555555555555555555515555555555555555555555555555555555555554555555555555555515555555555555554555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999989991808 0x0 D0 7630 = true := by decide +kernel

theorem F : RSFrame.finOK 52999990000000 52999991000000 52999990998182 0x410410410110504514004555144504415450515410515514104141551005451114514514504015514505514555544555455554415551515554551555555555551515555555454515554415514515515555515455514555555555554555555515515555555555555555554555555555515555515555515555155555555555555555555555555555555555555555555555555555515555555555555554555455555555555555555555555555555554555555555555555555555555555555515555555555555555555555515555555555555555555555555555555555555554555555555555555515555555555555554555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999990 * 1000000 ≤ n → n < 52999991 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999990000000 52999989991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999990 <= b) (hhi : b < 52999991) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999990 52999991 RSData.cov b hb hlo hhi
