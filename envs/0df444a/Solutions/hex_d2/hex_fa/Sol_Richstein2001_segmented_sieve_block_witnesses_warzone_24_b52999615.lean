-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999615
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:05.28327+00:00
-- url     : https://prove2.me/submissions/5ffa0ddb-b85e-464c-bf5a-6c063bf16b26

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999615. Every even n in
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
  0x801bd1002d84804add1ca00028080077970a070803e080ff650004c48022080001f2572b0804e2dc20400060587e8001e08506b10000e4809808006490045c4801601ac1000300af7d000120822997000594808486ed04000808012b3001b04800c08082490001cc8078b0406400520801cb5000d0880780802965000678803808005a70166b8801608032f306174c800c0a8b94004e08006470eebd8802c080943f0005b088ce08580310002f48036080637d00eb68804e30cb7c00329f80f8000a08004270becbc8072080bdd1007fb0800606660c000808017f524178c801e08011a7007ce8804608005272567ac800e080080fc2fad0801208010af1762f480300808a0b0008e48006080211300f4a0808207593c0006080161902c3d08044080026508002ab0091d90018087f0a9000098801601ed2c0036020100001e01d0f4003e056d38000c612710001c080004f0df63880680800eb90046b895d8,
  0x8000d302652080080a43e51000010800c086f7a30000c8801608006df004134801a030b98004008004cf0038288056080030502636c80060800161023da0801e080c7c10021948288c9f5bc000608010bb007538804c08c186700003080260803497021f64802e08000fb08009490110e9000e5cae6c0052b36b98007e0800b8d1c938c802a0d4028001e0803a870019a481a40c255c031208007bb1f8d5082485a8900002e0849cc1000354803e9256a8001e8878cc000c0b9d7c0058071b74000e04275800306d03880042080473900263c80520800dab009d808018081a2a3000d5080060801ff300585c802c5054e4006c080855d007de4802e0917527000018802401b450009c080002908000a70fd459015e08004bd01093c808a6d69e8037e0b91f2d000004843e08007b5022ff0800c08036f7000cf8801c1511a000480638d0001e0800dff00873c8008080360704495c80660803c290149d88022,
  0xe168c00282283e40036080188501b1f8801a0806bbf01f54480ac0800d81093b3480440800b890a108481c808017ff000e44800a5fadb0009e1cb05c00c609576800580800773003c188050080031301af48800c080642b0055a0803a030f9c00720238f8010e0800679179c7c80320800c0745d3a88046070fd40044d13fe4003499b01c0024080040700897c800e080031d00a6e8801c9986d00044080dde9002c088064025e600338092f1d50000108174080025f074c38815c08016e104d9f08096080ceed0074b480707319f4006e08005cb0029a8805403c34000221ae8cc003015ef6400961e3390004a01dc0c002408000bf080022d0172b50094082975900015c82760800043112200808602c08c002801b18c0006ab3318006834f988000a080835700294c800205b3f0006c0ca808019c080673f00066085d81921700028,
  0x8006a3062ce8804803f7980026080139f20917c8060309f4c017e08006c504344080200828657000080805208005ab003114804a031f28001811add8005208001c10526148038080136900143c80542505740010080085d0046148066a26630001a06d3cc002408006790e694480d02c012401200448a4000c23ac5400aa3b5dc8002a0801105000d9c81b4080001f0be80c803c08004cd0ecd9c802c1eb6ec00ae09e2c0005e080008999cf548044083db1300017c805a05417802d003419801440805315000860812009ff20000a01fca4000c03f834000608014bd0177788012651d440006021fd8000e0801a17000aac8004089e5c001a09606370000208006cc17d4000a080050b004f8080e0ce8f40015a080d493000114839e073af0000a080038f15cbc4800c08098b1000c8480440801e8f00233c805808002d70053048014,
  0x801c2b00190c80760800b2900a8c083ce0242ec01720dfa40003208043e100086c800672277000040f6a38002629143c006a0801a210015a8802a080b105005064806c080044901590c8002080094f02eec88070502cf8001eba27e40026080036d1da5b0801c08b78cf000048802a052404006232a7c002406541c00178080462500339080780820bf10001e0800814033000042cd8e8001e7c9404000683460000ea0805d0b00ac8c80200800b9315d2d4804ec6fd70031808001a3645f20816c0802e330018a8800e04742c00241610440016064b18006c0800025951060804a0801c7310b58c801c01d394000e2aa598000408002cf0dd2b0803e04c48c00d608003df005dd880601a99880048bd829800aa06461c000c0800493038e1c8058a4daec01106b9a5c03dc08002e3021c0c8048080771d00048c804e,
  0x80062f3ae30080e4080878501504880ec080aba70008e0801c0818f6d0025388002081af650013ac806a0800af11981b08066080033d008b14802a08001bb958dd081581e748002080800a5709f6308192aa579402280806d9900093c805c08007614c0fe4802408019db000adc801e08025f700b2c0803402f4d800440800ffb0029908012080dc6100052c8024080682d0004f48262080413f0025e08134080011b08e1c880600800065080007103ecc900180818ed500153880b208024cd0c1d048018314e7400089adaa400280c0f9c0024080546d00633c80500821da500011c823a5a102800cc0824ecb0002e080f60808d2900ddec80b4b2b1ac0004081c24000c153f5400180800a21066cfc807e0854c490000c08092080fa13000dfc80e4085ce0100005c80221031700056076f3c00dc5285c4002058f46c00d26ab23800040800fb5020340806cd72ba8003e2a0af400280800a9946940480f8,
  0x1322d0003c0801aad003f7880303000003562c28803608013572cc514801e0800f0d003f3080120800f4300ee4480600e064c0068081462900025c805842fa2c00500800e3b04020480640800295080044500f0b500f2054ca00364080006b080006d053fe90096083cb1500003c80720807cdb003528806c080179b011d30805a0801f6705dfb48246097bf0009e5082bc004801d21c007803764c001c136e3c000808267bb00026c806c100003b59dafc800408010a5004af4800c74f2bc006008019311679ac80501d545c001e39f2d8007602399400020800259005f78805e08042cb02eadc805608000c503a700805a0800d2d0191a484d8b9beb4006e0800dff0a2bc080d00800da300126080e02442e0003008001cf0280008012085a2ff00004480460a9f50002a08be87100003c803008002c502724c802cd90dd4004e0811b550010b8800408008595565608008080396b00059080060802da908ebbc8142,
  0x1403cc002a10ad1000220cdd1c00360fe700003608031ed00b6c4800c07266c002403bd6c0018431cc4000ec1d1e800040802a2f0217e0802408001d3062b98800c0806b270007808032db266c0034082cec004208084ef0058b080ae359bec00480817f9f00095480120287a000060807a050179c4802408077c501b0848038b6afbc002210ddd8002c0674c00046045e1c002c080147500100c800a1216380012b0e1f40062277a20003cc65ee80022addb0400423059a000920802737013e74819608005f30800959002a31040a5833fc03de035780001008001f700906080720276cc000e08017b900da6080340806fbf0014288014080085f2322b080160a6d040032119440000633b4bc0016391728000c0800683011b50801405bd080012080429d00698c805214ca000078,
  0x80020b08003d700f3fd00328e18b80054058fd000060d4c74003608255801022581ac002a0a19e0007806c4f00198080101f00374080160938f1f0000248018085a44b000174800c070a1c00480deeac0012080002b08000654db369001436f5b000460801c73015aa48032080061f005c808322a2ec4c045e0801b7303b3808076032b8c001408000e5012cf48024080011b54bcb48060066bfc0058083d95d00008480060804e3d000978803c79be7000600800119011a30800208002a1051434801c0d4bd400020800191080038f00a2b100160800b4702e59c8012080775d0013e0807a4dae0c00100809d61003ffc8002080028100a08880880728b8001408152a5000970803408121d900106880b612800c0042082fd590001288006080467b015634817821f264007a01c7680156080043f0a96c48492278078003a20a9e40014087c34019808086e90008fc81d4,
  0xcd608000e0800e1700304c80460800a75030c3081280805f77008b008018081eac70002908048080002f080006b2354c1006a02d8ac00f2025d1800661c5efc0004080a2310003cc8018bd129c003208001850800301012a6100340896205000048805a277854008009c1fc055c0e3c6400185dce7c00ce02498000427bbd9400a00d8e64004a08028ed0005f8805808037a9000978804e080653901dd6c8014049f34002a0800bdd015e2080d87398b000d24e3b8400820358c80018080f70f000408800606d7c4001e2a327000320bff24002a02d758000c0871ecd00004080c40800ac10e10a881aa080059997d96481da080188f0162908018080008905c70080200801d7d0037c0802e080110b006a2c80300809f8f0003548098080132700ed94805e080065526c658820c08077b3001000804c0800b932a51a881a008017d512e5a8808e1455fc006c0b8614003c,
  0x9c43bc000602ceb0000c0812deb000ca8804e3efd8400380810efb000304803008004810075ac802e08042d3004d7080181fe54000a2190fbc03d408234b300097c803a08171df0004e085ba0e2444000a080025702bc6880780944b8000e08cc3dd00002c8006080040705c5c0804002fac00030095e200014080ffef0009888034100009d051210800c08126d70007688024080a765001d10805c043868000621471400160800025189c008014080c2530030e8802a3b06a400300801b3b00dc3c801208018d9020f0080460800dc904802480381371dc004e413df800a07cd68800200cb0d800c43caaa0009e0817edb0000f480d8080fb4d003db480c40715d40140080bb4b00215c816c687d1400e65b11c802f80800c5b01c8d8811c0800313013a208028080b07d000f90802a05cae4006e01efa0003c292a4800222c37b40036,
  0x804b65031f5080a808002e7014820801e15c00c00080822733000094804835ad7c001e08006cd010e288012872a4c006a69f450000850c380000a080013908005fb01611d008c03f164001ecf26a800b208006f7ba9d5c801e10eca8003608000d31a910c80060800257007800801208003a98e2744802a0802d4d0415c8817a0830ebf0001ec805c080166913c874803a3cfbe800860801a890e7d3c804c080025f01251c803e08009431f8e98800c095e100016080b7c1001344800e080625f0002c880160800e2700902480fe0800067046fc0821608087350005bc84d40800aa902f12c80c408010390aa154803ca875b400aa6147e8001603b3c4000c080119b2f634c80380846e5f00035c800a0802b690020d0804808016af0048c080a20ee2fc00182c7ccc00240800be926a7ec80e008a164500001c801e0801c2d03c8f88010023628001a080a7ab00382c80484c7fcc00102537dc0054,
  0x21bb44002608001c9080026900b181000427f648002c08002f902cb6080460800b110029c480320998f000340538680050080139d008908800c02af50006c08040a301f888803c08001913aafc0808408307df0000b8803c080195b0520408016080b041005cac803808095750001cc8030080452b0017ec80400cc60c005008d702f00001c800c1df64400060800185029e00800c78daa8003a084450f00003c83c0080775f0003848044081a73b001b8c81ea08003130a0e48817c080290500bd2080fa094c0e7000024800e0811f8d00403080303537700052821e44000209c3e3d000008801c1cfef0001a08d9ec0004063054005608000bf08001190261b9002a08004bd00b57c802808006850d95e4809808003e500b72c800a1000065131e80802a043aac001e05c9d0003814d980018a4ec114029c21c38c035a080161301dd808094080521b00db7881e6082805700075c803c0801517094fbc8012,
  0x815bed00166c8036080655f00cce8802e01dc04004e081412900135080b0080474d000610802208004274c69148068080061700ad9c820408a9ef500001c856a080018d016340809c04e2780048080266f0a8f08813c02ce8000062e40340006021c780012a02d74003e026228002a08435d90004ac801208002d74d47708004048e28007e3353c4009608011f5073320801e0857d1500003c80480801fa502408480140870e6500002c80160bbb00003008017b300162080240800c312094488054051f30004208170db00009c803802a0dc0042088aab7000028801c080055d006c008032088549300001c813802b26400a0a2aecc00f80809fe500298c81303ddfac055801d31c0144080079d00492c807448ad14000a080003508003b3062a490014104140002a058d5c002a034fd800f60e51b40012080458f00d2e8800c080c827006950803a24b07c0018,
  0x35b8c0012d04580007a38473c000a08000df067d28801425577000fa3ee1f4005c0844c1500010c804008031d5007cd4802408008f5001b848012048588003c08002f910b240800808001bb0115d080300800aab003fd0802e0da8740012044d30000c029028003c02b14000901ed0e00176080065501cd4481d208014330015f0806e0802a1d0106b4806aa627200032080562f000f0480a608005bf00c210800e0801da70208ac8120118ffc04900432240036c2b4e8000e1684cc003c08017e1001f2480160800fe9001d88804a23681c002208005111e3c90801808000350800223052e01003c104b98001408064c700086080460803143000abc80802ee604007659eab8010e0801d870066b480f20800115772fb881364b66e4000e08005db00d22080220807033009e048006080509f010c50801e0ab9a6300000c809e080095502cbb88010080a7290010f88002,
  0x802ce901908880b808016150045788044080014b6ba850802a18bee4000a080c96b0008588012080006114c1fc802608276ad0001a88018081564d0000b8800c07f91000ae12556c0040075e3400960662b8032c1455d00010080121f0e3df080080809d9700220080040c24a8001202862c001401e8d400840800e7131b2cc801207828000580396f000380801319005ce080783260f0003608012cd079a3c81bc08004194098dc810e080051b07a630806404e558000201ffdc002e1ec7380008889b08000a080124101d58c80480809c35003bc48176081a82b0000888006037d84014808016d3000c54802a08000c7150c48803c0800ed1004ec08036080033d011334809c080075700c33c807a080014b01b3b88288436a4803ca01b15c000e08003a9229cd880b8082390f000198807a0800745007454800c1ba43c0006478120002e08001f30347dc8030,
  0x82341700033c802a0e14980012083fdc004408013c30051a4802812afd40054462e64002c048214002460f634002408115eb0001cc83b40acda4002e0800a7b03ea78801842160800908b5108002a0800c6d01752c80080804ac30033bc800a08a150005c0804273001208801e09742c012c0865aeb00013c8100970dc403ae08ca531000018800c24dad0000808003f542dd60801008005930800959002a01004208005db011fdc803801f4b400040803ae1000a2c805649d6f800de0807d8f0020b4811808046df0092ac818e895d50014e0b600400240802c7700639c8044c80a1c000618cbc80012167d5c006a0800fbb0b35208068089150006a08003c70a7b14803e88e640021408004a97c58e8800c080cb8700048081c29303e4003808151e50003348018080aa810020a480604b328c01303005f4001408013ff2a3c4c8036,
  0x282928001e586ce4003008002cf00797c807608041bf00399080660afd34004a8560d00006024a5400a208002a10dc6a082aa04fecc013e0806b230014d080c6080085301ece480260812a850044788048141298000a08dcdbd00003c80146462d400160fc90000020800f4d077f6c801208025b100b3c8802a080139d292d6c82b66e1228000c222900003e080484703ccd4800c229b44007c08163c900228c8098080080f1721cc803c08030fb00f8d48052080a3e700c258801408014cb006500803006b9e005808f9520001402213800667668bc002a08016d30073b880120801aab0a45c480520800067080016f0ad731003c08001a536f0788042081484f00015c8072080259d05943080020800581004384806a0fba1800200800301011548801c080015b12732080023076fc00b20fa488007234374c0024c34d94006201b928009008011a70150888046,
  0x52e78c0074049cb4000a080142f0a0398800208004c107679c81503f8a6400048a2a6c003208001c970bd2881d40e204001c008007137161c08200d06c40004660426c004a1ee6e00012bcefdc006a080131940db088048080fd310009d8804a9ab79c0010081459d0000b4801808008ad08dccc8060307b54003c0808245000d5c806cb31f24000c080092502c0c480e0088d19300002c80c40800871184b2480020803e0f00fa408066086bd430000ec81360801b9100622880b004ddc8002a0800a850bc954801e7310480010822c4800360800de70660b4802a48dcc8009008004d500b958800c080003b21de0082840a7908010c1defe000380809e810002f08028081816700042080180800ce5035e5080260812c53002a9480dc473a9c01f2080170921274880ce978bfc0148083e44300009c81ec29da5c005608136490020a8800408003a96421b080bc,
  0xd84d7c00023f63080018496ec8003a08056150065dc81040804ce700092c810c080017f1db44c81c40390ec01b00506d400100d479c000e08ed6b9000010804208002b38f10c4802808009a30070bc809e0c266000d60802da100465c828a0800d8b0180a080ba08001510169e48028195804008cc8112400540447d4002808054370029dc80080a0714900001480161d4a50008404255800260801e07000a24803a13b438003e42c28400460800301114240804e909a5c00480829a830004bc8030084e75b00003c802c670eac024408000c508001cf19a99500ce0800f5b015ba880940855ccd000030808c03401800cc0801a2f00232080160907b190000248072083e30b000150800204a2cc00a8080240b00809c8294113674001e08052eb002fc8800a08002570164dc804228ae800006046f14006c12851400e008000fb00f7848028081228f003bf4800c,
  0x80124701e1bc80740837bcb00026c8066043e7000247d121801240800527d3c020872e73ec5c0006080010d080015b077f790028080127d0145388030080cae5000228802044fc38000a024a14001e75ce580024080040f024f90800e08064ab006f8c806a138e400032080277700652c80ee342c00001a0cb3c59000004802808001a300e964800608001cf080026b02bc51004802af6000140803623008a58802a08157030010c4804e0800c250b3e288016054ce40072080491f00073882b808018b900b4d8809c091f50002a080005908000c50513cd001a0817fdd0018c88084080083f4deb808070080422900cde0867e080af4f00678c80246737ac000e02f2c00036080979300074c801008003d1b6befc80080800b2900b99c801e04266800340800095080013710a101000e0800a8b023d44802e08003b3d292288038031cb80054080404300071080909cd9f00024080044f01dae8802e01c23c0002101e7800a6,
  0x7e714001e080020b08002ab0420a9004e08001bb00bd8481ce0801aff0172b081280831cf30004608322067a1c006e0b660000160801777145a7c806208002a500b35080b2246a440044045b2c00ae1819b8013623fd3c01560803ebd000ed08042080174115660c80140838525000154802a2ed2d0002a08090fd0001b48022da1b8800060d96140026080065330e5c0803a57f0e4000e08006cd0025108040090b7000140805cd70298b880a20804faf00ef9c81201c24fc06c60800b5db22658801c081c94f0003c08036078f9c00360c91680014180dc000a6635ab400120800115149cd0801202144400aa082975f0001b88004251a30006c5013180030128388001404a330002a0a5224002408065fb0172cc80100800683aba2cc80140802fc3057874802e1e3b10004e0800049182afc8050082604b00052c8018080116f004a8c8070,
  0x8023c500a578803008004190095e880728ac534005a08a2d3100003080bc03b5880046037014001e02da500072080092303b64c803c138a74001e08046e5000408805608009e33182ec807608023a7002880806803be1000d8054200002206d62c00628c56b800b2354cfc0086a58c6800480800727002cf880580bb998004e083b2850001a480aa080684b0006b88052080015d0bfeec872828687c000408155e300017480420800ed10d2c488086cc79cc0034084b84500003c80440436c400060b2e70000a473184009c080228705957480a408022a3000de4801e080021d15190080040427f8001a9d3b74004001e624005c0804c0f00607c800c0800c890ba84480be08a85ad0000188044cae4f0003a09bd3c00d2080010fc826f8803c01ec6000020800463012944804e080026904c0c0801e418d14000c08078bf0105a48004,
  0x801ebb03519c800808084110068b4800417394c003e1b8f30003006f5300076080254b0007bc80aa0830077000050806c080cac30001e880700604c8040a091f8c900001c800a080819b007e30802408008e900a398803008204eb0001088002080ba2900085c80fa0c7fb0029c0801aab00224880de5a50b4000a08000e527b20880020800c8303ac7c802808002094bf6fc802a08006f7006e40800e08007570091cc80ba080028d015ad0802208003470ffc9c813808000fb0de33c802a0806a7b000498800c033e10001a044cb40012084f6210000388028088056d000048808c695030007208012710012448402082aa07000698810804c7d8001008000ef01f5d8802426f79000900800a49054630800e0687d400345854d4000608001fd00b040800808027b3000790802eae723c0012715b30000c08014bd0f4338804e080096b018c84801a1a9a98000a528594005a081b91f000c00800c,
  0x304578002401b030001e08005cb76337480144b1f7c001c0336cc003e0800493c02f38805408001c9080024b011cf10040027630005008beb000907ed3100370080025f00bd90802005cd10002813062000500800edb003100804c080a283008c28801208002830839c4803e080323505e71880b208003a1054c9c80680800043080004f03789501e60a8c08014e08091670009cc810a0851db1000098803c082b4830001a080164031ac00321283b000540800a9f021b1880403eaee80024104d6000ba080296f09f63c8012058788002c080036d199a90803a0800d4f001af481b208017270e4f88809c089a67f0000a0828230b39c015c03299c000a5c2a1000120816f6900072c800e0800e8f139c70801605598c0006080f75500601880120804771012d44809008188b90000cc807a524f60021a3b29bc00060cd7a0000e06516400ca3820b00006,
  0x10b244002e0800eb9122f408054302b08001a8276240016685c6800080800c770048b880220803ffd0027e4808432a4a4006222262800ba05200c00d2080028305f6808036534d9400e80714fc000608003fd0313f8800e0be84270000048022080112d247218801e1dcf4c001e08000a301eae0802a080041b02ac24801219da1800060801e4906cd4480120802b6f013ba8802a08000d3022adc80c80805d31010654809a51b8e0001e080177b0c85d4800c12c294000c03f30c00c01b63fc0320081c2a30000c482d0084621300046480040800e8f003d14807e7406100086020d4c003418000174acf04801408001f7088f04801c080bc6f00a74c805c08156f50003d48012080015d06fb208010394800004a25bc44001608058bd00a8c0808a080003b08001070aa82d00a44d4634001205a640012008007dbbf7380831664edec003c29a3840042,
  0x8000b3d1d438804808002090209b880440824f2b000680800c0648980064080002b9c8e20802a080188f004c8c803208cf865000058804c08010f100123080600e91900006080bbed006324801e080032903a27880320dfda4025ca88244001208000a7017c888008080119b016fa8802a0803ebd03ed5c80167451e800f61c625401880617cc018c080f0d300095c82209af38c009c08043e102cae4810410872400220329a0002408004bd1c9a2880f20801c5506719c8028080006b114f5480120807d0900b700802c5d5128001c08002dd00af50802604ba9c00469f63d8000208a854005e558bb8001a0800283080028700975500400fe4e400141478e4006a081019f000258815e080025908002ab026f0d001808077f9000b24802e080014ba541a080b4080002f56614881d62b300405d0080064d05857c802808000356404948042598188003c0e3e2000185a6330004a,
  0x28bdd400145cc6cc00100800419b15e7480360b449800f057517800240c2850035c080c4990001a88142080010d080033d032425004e08002830081188084080beb1002850800e6975a400100800139061b0c80625890700006080024b020aa480780807bd30002cc807608002f5007ae8808a080055d1451f4815807a3cc003a0864f570000908030037f50002a080010f08003f505abad0012080a43b000168803601d784003c02cb74000808013d9003c34802a08005d1003b90809003e3b000880815343002b8080f008000ad4052a080063ee464003c08002c500657c8018033cb400b008039eb01516c802292ab880008080b1e5005128800649831c014a08005170800551002db90138080041b21cc58814452192002e20205c4008a0800089080080f01b009026a080138b0011fc80a6377208003c08021e50ecaf0801808012af06a500802a08000ef08002f90af71d0012a57338002c0812785000110804c,
  0x8003730f155480203174f400160800f170410d080560801d710034e4805803d2b400a2080004f0dd13080120910a4002c08002573740fc802808002d701c65c8032080358d003d00805aba263c00300800851002ddc801c08860e300006c80a2162e700030080048100ab30811c08095b70003b881c0080122b266358819a080568300240480220784e00012080854b001a94809c0814afb002a24805616fc18003a021ccc002a08007270a2630804a0801e711991cc8130148cec00c005a15c0036080064d00abf0800e098a3c900001c803a01b8a0008c0800d0f09a1c88126080227500d9dc809c029be4005208003d7011ca080da1caad4005a080abaf007a08803ab27b8c001e066ac8003608032b3001df481100800d69495fec801e09b3800216365f2c0168080155f0640c4802a0801565022b50800a0800685057e7c800c09a80c00780296ac009c04893c0018,
  0x2229c01d05441cc004c32d93c0026080013908002d7044631000a13f38c00742ce114002e0804c73001de88078114c1800b0103808001c08000ef05649080180800581d73fa0808004b820000c08085f900059880fc080aceb0042d0819e118e64000402b014006208355ff000578801c080011b63edf0804808022b70e4840800c0800239178128807408001eb00c7c080840e21a802da080469d01253482c053ecb4007e0800907c9c098803408009d9058aa0809c08091f9000888802a0800ddb25a9f4804408030fd0116748028080075700ad64807808003a9455acc801a31fbf8002e72f18c00a803135c0024080fe63000ccc807408003b321dc348040087ce23000024800818da54000a0801db7005a48800c080007f080037104a281004401c6280024d32cd002bc0800eb101b58880660800107057ef4811c3b7b8403fc242cec009c12c44c000a08001a308a750805a,
  0x801ee3003a388054080366d034380809c08251e9000b2883688ec49803de08007cf00ebb4801e08002dd06dd80803464fbd800320808acd011d4480825dcf90009e12724401b60abb18004cc13cb00024080abd30019c8802c6ed470000a080b3870012cc80120349980014080014b0800241088bb1009408002c53f8ce880200f61d8001c02ba70000208024bb0866748058080031d00bf7c806205f918002e080101f5ed334838adb10c8002a080496300980480240801c3309a974802c0800757005e04801e0805aa1005eb88076083f2a100003c807808002ab2213348176086f7a50001f080109fd17002880840c00024d666380026086c31f00014c8076080058f7e2340809e080042500c1cc8028080045513fc74801a083966d000080804608031db000804805652a008003a0800c9503702c8002080047f1008b0805a080c51b0026fc803c8e538c00480277e4020a080077300c5008226,
  0x8089b900261882c2080295d07d0dc80120800251080033b036031000e082946d0000ac80100800e3b01c614802c0807dad002084803408001df00bf94803c080375d0364bc806e09104a300004082e00800e09771f00808a0a1a24000e08000c707213080160800aed0d62b4800e0800edb12f268803601ae4c0034041304003809cf97900001480643b42dc00120212580108571878002408000d301e90080140800a75cb5ce8800c0817d190008c0803c84f0f80028c18f18031a080035500cd34831691510800547ffa100002347164005a08005fb00444880300256780060080a4ff000b08801e0801c2d003a5480ae58708000c011e400000a080006b0800151050605001208010fd02ca18802006222800660d1c9c006c080166f005b0480180805243001bd4804c08000e303ff0c801408056e70007e4801e09cb08001608148310000fc800c08000bf080062f01d6c5003c080079d00c2348008085390b00034c80e2,
  0x158478000c1fd1f0000e036c4401b408000b303d19480c00235bc005608005d13188e080340800a6f75a698805a382df400120805da3000420803208014e7001eac82221940a8004e08009fd2bdb548016271c50000e0801b83004684802e0801ab1001578806c2c2e60005008030bf005a4080c0080103f0022c0809ca06d38031e03274c00100810d11000354807e93fb7000200a09f75000010804c0800ddb00ca98803e46382c0054080a69900076480180800c4100851c80ae7471a803000801f4b000ed880a205b5ec003a44ba10003c03f31800e007944800460800c07003e64800608004c704c86080262183d400be08070ed000498800c0800da300bf40802a080005305e6a4801e0801525000bd0801a980a8c008e5cd960004827819000c603d8240008246f5c001e0800101026b48806403303000d40c6d1802e8,
  0x823ffb0001208056ba0cf4000602ec48001e108cf40022080064903be08827222beec01d40c93dc05460829dcd000b5080244a55e8001c080013908001670122d1004294419c002c1c738c00960800fbb001d1880120800a4923062c800a0800d01003b10806c080007f13e768800609a0d400420816ebf00070880301eac680024195a8000309283200030080f599000b408014b892c8000a080084100812480024b2780004202812400160806c8300c030805c080107b1c7228801e08286f10001dc8010100009d1053b480180806aa300255c80a8080010101145481b82ce78c02b60800469135de0801e084a7cd00005480380801d21065af4800c77ca9400821017a800084ac3d801a8433f680300c5ebd800c80a8068002408013450056208018d92eb0000c1f0ad8005a084739f00004c801c0803a5104c314800808009250b2534803a,
  0x8002f53dc588842008003d703185880761a687400960c9b10010a08004cd05461c80f4285a440270a7895c000803640c0028031d1c00180800a67a862c4804a02d6100036080072704b0448058037c440018b355cc002c08f104002a0804601000a788046080035f014c94802614396000346f736800ae08002bd1ebae48008080015d0207bc803c0838345000754811e064f6800060805bfd000cb483e405535c001ed8f1f80078080094f2017c88020036dd8007e08f5e0f00001c800cce1fbc000c026ef4003015ef14001c0803f5f001434807e05acd8001a02db2c00ae05d7a8003603cc340054080fc9b0017b480b20802f4d025530802c55b878001c080fb93001140806622e1d4006c0821bc500006c80200800bf50041fc80120808cf3000388801608006850077f4800608059bd000f00802a0f27540006,
  0x8071ef011f3480e0081b9b90005d48054080882100070c81c8388da400d20827adf0000e08046024864002a08001c909d80080120209dc003e0f2c6000960f9ed40016080a0d90001f8804846fc68000818ad38004273aa2c06040807a6900243c80380ebf940024080e4190002bc801e080278001c08024170038d08020085b841000050805a0456dc002804482c00123b8818003e080133705cd8c8004035ed4002c0827e9900007c8010080018d08006bb00d1ad00120804091004728805a0800029080038f08bc5d002617ced800340807c49000240800c08003f102461880180d17a800200801f7b0aecb8801e0804c990404fc801c080219700230480f606d4b8001e0800b6f1e46ec8030083bcdd00006c804809029910000248018b8746c001a080d2fd0001888012081011100023c800a100003dd0e090802a02b74c008c068e940042080a8fd003160807605d1bc0056,
  0x5b6f8000802b378000c080326f000eb0809008003d7080052f00be3100188fa2c0001eaa92c4001e04c9d800545a6da0004e08020ab006d24803a9c4bf0022808001a33b7cc080cc08306f7000108801a080024103085480ea050ae001da01dee4022c093e1c00800805f9500100c800a069c000002080017b00c8ec80760eac30002608ac64005408008f901726c803cb74dbc00ee86f4780008890c38001e0801b31021b9c801ca28f34000c0801db7007e54806604b720012e64f9640024080fa3f0039948096080480102e090800a0348b4000c12ca2c00020919a0000603ab74005408000a30800527049fb5009a081b8830003188036080044f05e8b4812e097e45d000010803a080037701ad54819aab93680246370d74000a08708d90001c8802601f7cc01b4081ef1f000c84804801c584003c08b808700003c8018,
  0x2006400600803e2900d644800e05d68000a802855001fc080158f005da8818201cbbc004023dbdc002a030a20000e56ec340028080134f009b9480060926580078081c7b1001ba8800c26922001461723c402d04b178c001608001b1443478804e050fc40042080e377000b5880625a226c00ba08009a356d950804203b30c00420803fd30308188016080591b0117e4801202f41800140cb2f000e8080015da25820806e0eeed40066a6460803b21a48340090080e79100620483f6034338000601a3f4001e5cc580001a61fea400463f8f40000c081392d00073880140c778000782fef700048d62a0000780800511011b90800408000b308001e71528090002100002574d95c803a082d8d50002108086154cfc000c080264b0b41c480047a0fac00b6080038b062188809a950ff40006,
  0xad5c8000ec3fa9c004008001510d7b1480a808005db025b0c801e2f5f800044039f68001e080328d0009f4806408005a7045e6481c208003c7c3e13080aa0807fed0018f4803601c99000a205b30c034606f9600012132144000c0804f87000714800808003972deaec801207b410002208000ad01f5e4809e5bb8f00028027ba0003e0f601c00705172fc004a0800a7b0154d0801008001850545d080905af090020403dcc802f67fb184000a080850900055880b084e008006a080553901614c80180802a89000ad4800208002e3032f0080040800abd2e8b58801845f9780050020138004008025310249a88254080013926330080f4080580d000378802a04f0d400260800313080048100d3290010618828003808006bb01f8f8803008029d7002a28802aacf2a400580800bcb00900c8002081eabb00008080be08040eb0013bc81d00e85740004,
  0xac68c000c08076b7000d5c806e0800f31008f208016045a5c002a02b9e0000e08008dd0152b4807804795c005a0800b650032208060080033d006fa08330080003d041000800a07adb4001202971800060800be90085ec8038081a3530001cc80160893629000120808a03896400ae083052d00021080c60816595001314800208014bd0616608010080017f112b00801e0801d5d007c7480980800e350030ec80880801085000e7c800c67d4b4002c0807dfb000e6c801e0811aa1000ff880041fc770003e0804e9100107c821ca9318401f80cfee40018088384000a091e25f000018801808001150800119049ff9000808005110421a8803a344cf4012e2c8be801ea0372e4028e2d7de8004408019b5004b208076080c6dd00021c803e895948000c0bf920000404108800788a949800380800c11002d0880363a5734004808019810243ec834c0748d4001e,
  0x2aff4c002e30a45800140800751030ca080221ba614000e0800e8701f340801014b92000440801bd9021568801008011ef009cd8809cd443c0007455011800a010ed98002a0551dc01e208000ef08001fd09af01008a080007f0b2ef4806a742ba800020b70d4003601c748020829a438004a366f04048008097f7001b44800408008c3144b7c80260c81b000520807d63012f9c800608002ef19c8008032033bbc003a080946d00085880b403924000d40802e9304b0c880040800043080060709b3110006080289f002ea4802602aed8000c080099b00f8208030074840007891aa100118082b14d0000608086088848f000034800c0691c4001e084abc9000440800a01e204003c850044006008003df07704c814c01ab34006429b0ec026c04e26c00b20800599067278807a08015050059fc8088a5540c026c902b7c0154,
  0x4003bc00fe1dcb4800e208048cd000744803664c308002c01d0500066080021d00d87c803a2dfc90005608007db628d6c803a0bbb30020a08001a533c384800e051d400028085fc8d0001b080020809aff00125c801c080abaf006e3480200800f0d0016e480040800409004c74801a0bef28001e0a6b1c00048dc8940062096d90026212464401ec080011518411c806e08009770d0888800608003fb003aac80648a1ac402060801f01000c9881fe1b54ac000405ec1400080803a27000eec80940794ac00380b1884004c08000e9017994805a08003351a41e0801808017bf0012f0805a0800a390017048008038954008a08002cf264e188070080153d009b5880500800829015e18800a08d384008c080f1d500468481de0cf99001a40800943018c1883023f5b4c0022080074f093ba080560800e3b013d6c80d02473d4002a08007c9008ac0800e,
  0x8003ad8f27048024315a74000c08b32c0024081d72f0000e480540802263006c548060080040f1b5064813a080cd3f000b48801e32b6240046083a8110004e080126ccdd4001e0811fcf00294080020c3dd77000004805242aa88003208057230063bc801c104814001e44d840000c9f8f28009c04f290001275f1a40006080ed07000e40803c0818d570001f8803c0800ce51764308018080008b0586e080dea9e8040068082de4005a08b9ced00002080946801a805d8c88bc801b4888de00008598c30001e57a744001208001eb02d550801e047fcc002804a13c006e03aa98000a08002f50080ac801208002e712a3b0809001aaf000200809e870001d080463581f400541661f4002c0804a8f00061c80be0800b29003468807e0807d45007f1480a208017f300106882d80808e79000428807208037f30344e480be2071f80102,
  0x24297c006808002650098b4804658d9e80008080018d080038f0157e900780800925002738803008721ab0000888040080092f003eb8808008032ad001b58812c0804b31044a70810608001d30188f4c062082107300014081f811b1f0017a3ef554017a042dd8003a08001e701ac7c807218c6f00042087cc87000024800c0800665057e04806c08002d70306e48050058454016c084d87b00009c8012080002908001af1c2781001e08000c508006d301b8dd005c6e2574005a02cb4800280fdd2800020800305a3194480e20800841004ec0806808018a70157f081c80807c19000460803c080268300881883de04caa400121dced800100803bc3018f4880140803f59001c40801008002837cd760805408004eb004cc8801e08002c515c98480a4d3e75402dc0809257000424804049a33400180e5b2400500801a11003f64803408024df001dc480903a32e4001202a840001a02a254000a0717d80006,
  0x801da7004c80809603c93c00140809e2700048480360668c0003a08005e709c57c800c01bffc005a2c29800300080025face18080aa01ca0c01060804393009a20800208015c100a00480360800293114230816e12bf0c023e2a868800020800805001d24801608001bb035f88805008004ff096818801c08013d90253508012080047f00438c807e0800aed368c70814a0800257008b1480e008056710013e4815a080a4b900a4b880bc0886ee5000110808a36739c0016080ff85005f10800c088094100010880860800cb30235848022080035b005ad8809e080006708001250a783d003a0c33d8000e08003df07ecbc81a20801f5115e11881940801ff3008e708220080f8770003908018080095f004260803e0821d15000184801c080ffd90002ac800208019ed01b778807240b7c401e0130ba400ac08007e100a9ec80d426a2a4005808032e900300c806c352df4001aa91768008208000c11b53f4801a08003d73564708076,
  0x512e8002840805219001438801c080183700504080200227000090080097700d120810808001eb08002e700b6910166c59e8c026c080159b2128ac806608007c90023e08006051adc000c01dccc003003ebc4001e088a15d000020800408032d1001cc8806c080243d0a71c08062c8c77c001011919c000e080020bb4ed40809a038604000c0718bc0162080230301311080181fd58000140a4dc8004c083bf390000c080140b36fc700000880662b21040166080000b08000532f4001000e2eb2cc077e081604b000348801e027984000209d63950000088016318174004e71fa60001a08008590e2f348006081073f0001a0801e0815e5900068c802228e8a0000c7a05f8000e49fc5400183507ec000c045a9c00a00805f2700f0b4802009789400e4080001308000b3a02ddd00160832f630000908026477e44001808019cf002ec4804c0805471001914804e,
  0x7daff000500802cb30032f080120eef6c002e0213300006080022d0388ec801208001cd0800209016a41406e0a39cc00de06c1d8000a137b44014c1a6e94002a84c2c8051a08000ef0d1fc4800c961b5400f00c1614001a08002590816b8801002d22800060800305a07f1c803608024d9003d508242d7d9ac019c080045503a5e48012536eb0000811c74000360667fc006c03914c00120800517003778804608019b1000dd480080e822c003c0268c40042465bc0008235fd9c0522083047f0000d8800c0801f010169e0800838c7d000060596fc00640806ebf000da4801a10c048003408311e90000608024082de17000738800208fe11f00001480120830aeb000110803c8b42880022080631d0012cc817a0a0140000204d5c40052080e35100556880ec08006d3002bc08004081b953001818809208008ef0022c4800a,
  0xc5268700000480ac0670d40102175a2801680801273001818809c247aa000060d3cd40062080091d0089908040080006b05667080020801e0700101c803c0ff94400544172a4001e095dc7f000010800611f9e4001c05bd64004e0800a811e78f08014080048b022d0880540850683000080801027a92000a2080032b008cc4802a087f1ff0000a8803808043f104afd880040802e370128108050283c10003665993c020a2e8f10004808009f7001a6083720800e3b2316c480be1572c00362035ffc001603c270000208001e708002c505aa0d0022938718000c0800133063e70805a22914c004408059f500febc80480810c4000c080004908004a905dc4d00760817317001860806c0801f9700c16880360801619022b84807e080009d05a66080c00805c29015360803e0800161044704801c56a5f4006e08004cd7942d0803a3195b4030e08007e1003d408072080194900136480a6,
  0x80154901272c801a08000c1023708807c08000e90c939080920801bd102173c814a080007111e5b880e416651001b02eddd0001208009430aaef4802423fc8c003a08000b342fed080440801feb004718801265b174007010a6940026334bc80088080c9cb0003788038754798002a08fe340046080e657000a088030080d0e7000618800c08001a308001eb00ad410138080dc7b003a50817c3d4798002231c9bc04c80235d4001a08b87000c4080095f0114a88018080058f2a72a8800c4bb400006208227dd00019c80460800aab0e86b0803e06322c000c080ac3700104c801e118a20001c0800dd50227b8801201b30c00240819b2300044480d850c3dc00260801b7f00344080360800af10085c480ba08164e70001a0804609f39c003801ec5c001808002650b59fc802a4bffa0009608002ef05911480b8083b7bf0005c480bc5f186c004c0a3ee5500000c8578,
  0x8140210016dc802e080a597005850801aa7cfb400460800b570ad4f0804a081490f00098c826e080157f00546081880800d0101e85080480800a3d078340801204fff4003020f3b4000a08001df0766388012084081d000264802008001b1080028304e4e5000a0b30100284094bb800040803d6f001260819a0831f0d0000ec827c0973ac006c09b75c004c0803161006ce4809209af93b000020806a03fe94000c080a6250001bc80062db9b8002a0801e2f00c2c4800c08001f71d436c800c0801639039a74801e1fc8d8000e0861b730001348054484da400460807ead0161b8802680cb7c016c08003357bc15c807208018670150f080fe08079ff0046fc805803a7dc001e080038f301308803217569c00900801a89001ad4839608e358005816f3c8004408001bb010d80801008003c7007ce080ea09067c5000024803c657f9c001e065328000c080321704ac40806c2492280006,
  0x151f54009601c29800a22e8bb400840800f07016ab48312084883b000068852e0801e95003a4c8004080008917bb84800e01b71800101e3708003e080009708000e303064d00040e0ba4004e0827b6f000978803c8458e0004806a0500018081047b00132080060843cf300048c801a14dca00034081f83b0012a88008026908004603da7c005404152c00963a534800440802cef02cbc08060029c000010100000782152081dc082b1e3000118803c25a8f0007008000292550f0800c09d54800543406b0000c080006b080007f0af5790020c2cb18000a080098509ffb4809c08004070d9b248036080015b08002e700fc01000627585c007a0801115005f0080700808cc50004e0802a065094001e08000a722d010800809548003f4080089b0162a88060080013324ed48800e0802479000d04800608003e500ccb080160801a05008a24803e0805c330055588004080059f003000804a,
  0x80279500e484800808007551f9e64802408142e1000cd4804e08017c9000ce0800c023db800300800d3f004e688012080035b574c0c800a08001e7990b10802008006d900f11080e40803bb700d8b880ae0800dc900261481f00802f8301638c80660804bb50034e0800630a0ec008c0800f0b00115c80a20800b8d5df7788334080002f080010f13f83100180d0e60004206417c0026125450002808004fd01b90080201f48c002080802d6505a6908098464c8000103c47a0005c08000a301c5e880185c7f6800100800463017868805c60cbe00052084a2c00ce0810d2d0038e080540716f8016c051de001680802ce90c2430825208005f356db4c8012080f241001608803608002b300e18480080864dc00240e1584008408020510093948022080137b05a288805627c78400780801c4f0019b4802208003a11b32b8800838b478000c0815869000130804c08001b700a93880840800c5b0b331080ce,
  0x8041bd004550806408bc04b00001880d8080036d02a048800e08096a900078481de080665b00906080620800251a9715c80040acc52b00000c800801c69c000408000e53fa2fc8056251570006c0800b2d07b78880280afe78001e08170bd002ba4803809cd46700001c8006208ff0003c06a0b8004808000e508003970139d90076080027703170481341b635c006089cb2401680374d400240804243021214809408003130446f4802c08592f70000f480a20800d2b00c54881bc08247d30005808018117cb000ee0802d1d03654c80482a737400240801a7d003654801a0889831000058800a0801cc9005acc808aaf11c0008a50319c0036080003d087840801e08007611c74e48024026994001e08007c30195008008081d86f0006b0800c083191f0000c8801c0f29a001b208071ad0001fc81ae1affa00030080156704e48080ae03a9d401f88eb09c000e01c44800a00dba980102,
  0x2d018005608065c50154c484aa04d84800404c7a780012080030553208c80660816bf10004c88030035d1800540801253051420804a080061f04e784802e0800359008c1080380e2cc000187e9df000061ec8b4005e080050376d9e88056080efc5000d34823808016bd002f7c803262cc3800240800623015700801208010210019c48010062acc000e08002b300d4e0804c1266180060505c38002418000050800059bd0f010026080162506503c809a08000bf080016706858100b4088b1ef000048803c080028710206080dab375cc000a0800115012b888210353208032c029fe0008a17359400043c9a5c00020b4440004605a5ac0014259ad4005a087975d0000b880100816315000618823c04f04000b2080029301ac34803c0f85d400180800b1b00b0dc81340800c833a4a5c801c08008f5036a74801e081819d00016880080800e270d1b58803c073db00090,
  0x5c6a4001c080014b0daebc805a0834e8f00007881343e584002ca16519c00cacc4de800080800b0300f328804c080017f00fed08024080025f05c448800808018a701a438801c08000df080026b0113a100aa10003a100e68c81f2080011b04a3c8820808005e74d3cb880560825d3900086c810c098b44009801f6cc0010080202708a8f4801e04b348008a6c8afc0038081b803000d9480400637740002a03840007202589400888fdb9400da9b56280064089fb8f0000308090080030510bb1080e608008ef03cde48364080cff100030c819a9f0a88001c08028d506dcb0800c0823323000078800c0801ff3007b008020080004f08001cf0acdc10006d87a8400160800821049068803e080538f0043fc8024a958bc006c29993c003408002410076d480780800c77003534818e080015d0509c8816c080dbcd00012080021044ac00541135f401000803c1f001ecc8050cacc0c005e,
  0x6a164003c0b5134002a086358005a0b859c007808014e700111c806204ea0000e2044bbc0006080050b076a70802c083448300018880101a3358003c08006bb2c22c08008080969d0005b0802e04199400061debd8009e08013450682c480104078a4001a046e38008e0905203000024807e0808f8d0083a0806611e02c0030c83a5400020800b7b020210812c042d8800d205a17c00040800fd3012c84807e08032f9021930803e03383c000a056460001e080632f00039c8006080327b0167b880a4a8749000640800d870197e8825a0392d4037ece2e280130048498008408010fd001dd080601a1990000e0377a4003c8e30f4006c0639c4001c080004908000832a2575003c100374002609e1495000008808e04ef0c0036933cc000441f1b28001c08000e928668080180800823036750809e,
  0x6a98e40006232f380060080017f050988803e088d343000044808471ab3c00060803d0d001f188036080019920ebec80420c81b8003a08001a30116948084081f6eb00030c80080325fc00100808477005814808a8774e800a80800af304ada881bc0805363003d2080f00b01c0015c024af801c208030a300177c82942256240006a9d3100086080014b01d66c800608122b3000fe8802ad9c57401305e7f94003c035e1400443408c4000a01ca1000020801feb00b314803c129acc00040800b470b9e44803e081d6f30007d080180801a0303eb40800604f4d400ae0813429000278803cc2c26000a8022f900088d74f00001e02b6d4006ed035e8002a0801f99008e948066080085306c988801c150bd00002d651cc00ac0a3efc00ae100f0800b050970802ca39588400ae0800647025688842a,
  0x800a39082f50803e348824002a0bdb20004e163ccc0052082b0f1000060800e080394d00821c8028083c473000054805408017bf0023c4801e7fc95000ba08a2c4900009c800c0801a4d0cc7a48080089520d0000ec80ac080004920b1c48032080560b018b78830c01cd9001b608e1e4041a91817000600801549003e50805e0dd75400061473180006080008909405c801808016b5224de48050080ab5b003e2480120800fd13f3c68800a3c3144000c080d77b000594800601d010003e02c1c4001c081c3430000b4800e080062b07a0c0805a084bcef0000ac801e0802add01891080181e4fa0000c08031ff0007a880700803bd10590b8811a080110500c2ac8206021418056a01c10c00280809b6f002124803808019b5074a44801008012cd042c84802a08003d1a2cc6080240e2038003e08005db00655480340800c6100fbdc80320801727013f90800a08013f300abe480200807e47001a0c8004,
  0x42ff8001208004d506764c80c608c254b000058803401d4c0000208086a7000364800c08c5ae500002c8036207778000408001c1195f90805a0803c35002d5480fc08006d9002754813411a80c05fa0804bf100339881ce08000c705a2148004c33e4c00020800119403d008070ae7020001e03cbac000c4b390c001a28fe8800040811cf5000450800e080509f0002ec802a06b8a0004605094c001eb7a368003e085b86d000044801e05b2a000300800269035840802832e47000a409bb58006008004cd2fce48805808007ed03055880900a1958001208043e7001d4c801e02f6e800320805f4702577481a8295d1c003c0800065080009d02519500d20802065000738805a044b2c00b00801343000c9481fc0701c402d218e6d800de080402b00063480a00800ceb003114802045df04002e0f3de0002608080db0008e480229625b00030,
  0x846da10003cc807808027c103bebc8078080018d08003cb01509d00360804e85005250806e02825c004207a9b000963be03c068808002516e8764800c080ba7900060c80062f73900020078eb000d005b2f000181000095083e808006a542840024080385f000594800608002bd02e8608020080881b0016a0801c08085630074b8802c0609d0007203e024002a08043c7007508802a085a9c0066083f07d000068804008006f7002bc8806810953800420800fbb00127c80180809f8f00136c803c0802c2f00055c80300e86ac00760801bf71599f088400814227002670805c080b6b100218880604dd818002e0806f0d01c6bc80180d635c00020800b110175e8800c607e50001208028d900b7d4807c08008dd0081fc80443c1b4c002405644c001608007c901f158800c485fa0000805f5f0001c1f816800780983217000018803202d90400040aa8f5300000c8032,
  0x2210340326080399504c97883001aa6c80088055548002610b4b400160800fbb04d9d0809002cdf0005026207000ac08001391515a8801e0800c2f021354805cb4d9fc00060278980034080004f1c13d0804a081612100038c80101109f4002a7aaca8001409bde0004e0a01b21000014801c08471b500045c800208033fd02af588046080002b0f7fbc801208005515a3018803e086bb4000c01b79400fc0800ad908818c838208000b31981c885b4080b40b009da0801203320c004808001bb0800905008a4d002a0b6d57300000880040803f3703cf90805c0800aab002b4880120812157000134801e144238000c0800265027a60800a0800b7b02763c8020080015d0322b480343928a400062000005cbb8a8806e022d44001c08065a10017f4802c371df4006408001eb05fe44810a04d5700016087c92100003c80021e0520008808097510027f0804a0800577131f848010,
  0x80146f138c6c82900dfc84001c5f77a4000c41081400741ae76c0034080181d0c822c80921e8a50011208054e90015fc80269b3f2000b20b9fac00b40803d7900c7bc806e0e7d48000a080446f047e2c801a08000e3bf8af0801c083ff8b000048803208001af02281480162196a800380801391001388802a080384b0005bc809c2a7834008801e8dc004e11de400030459a2002de080100300290c84fe0800eb100af48801624c054006c075fcc002a0800095080013903837100061c02b40062080010f00f08080180ba01000640800f4302b5a8801a03817c000c07948c0040080302900075c80084b8a1c011850874c003c1b135c0008080090717f674800a0801145004560803c080139f1ebbf8804a0a3744003a05fe2000800800059080015d02f9e1001e080040700ddcc80b403d2340016080018d00ad10805a07053c00fc,
  0xf198c000c1c31ac003c06f1740014080156b000e3c80b4126e3c00640800fd301833c818e03f548045453eef0006610001370251ac800e0ad556f00000880101b6048001405ec40005a0801bef000c1c801627aaa000301006800030882120000608485150001748032091ccd50000108018108980000c51ede800180f710800060800329285dac80189c7c340036080044f390d10807e0dcb640018324b74003408010f12c748c819a05ec18041e01f26c00bc1b7cac01a203a6b00018040260003c080009708f47880e0080090500350880400527580150092c8800240800d030042008012080022300a8b480020801fbb003cf8800608098e300e45c804ed71290003c080035b7625a8801e21887c0034080009706ed84808008001990120ec806008116590044cc803a08020a106d0e0816a037804034c,
  0x65a48009c0801bbf0029d080ec2ca3c80012187024000c15649c00581094340080081b1450000dc80180802e0701f934806408bdbb700002480180804ac300444c802c04eddc0006080453100d10080fa94034400361000013a6dfa08012080062bbd720c8008080001d0b6ccc80ae0940f0004c3a2d380036080ded7000d2c8002080089b63a1d880060800c951d4034802a080064103abe880340801a3f01c8c0803c08000bf01e04880140800f43001f60800608009a9111cdc803608002c500e0a880188b4ba800f6085a4d500004482526e09a8008408085d50060e0848c0800907002f1880c608001df0d9114801c0800dc702df3c80504f0a2400c01bf1cc007e03128800280807591000df8809c08000b5080026502ade1002408003fd008c2880305c0928001e080015d09507c8048080815300d2b4800e08069a30002b0800a08000ad0369b480120800acf029c8880120841e730000b4804e192e5800de,
  0x80da5f00254c804208680d50001608118080017b0800233032e51001e080416500108c803c0804c2d004f8c800205223800466fca5c000e0c77f0007c080049d0060488078080547100904880720802a83007f5c8002080020908005b3016881001008089fb0001e0806eb3f77c001808023dd008974801e27fd1800e4080280d00a670825ea6e89c000a154380001e08038c9002cdc80c2035e4003ca08098f9000174813e0800e6b018ab080a808000830800101245e21007208006f149dc9480420800a75036eb88048041f28004a081e76f0000d4805e080869900028880740307300012066524003010462c001605c2800080290180005a0a6b440034273aec00c6038478008a0800175094f2c801a080160f00e3b08022424d1c00320a5a88002e0802531001b54800e0602f0000c957b080084041c50005808011a7018ba081440860e804fa080614b0054ac814e,
  0x804d6500152480a208000c1043860801e0800049080007134dd55000830a574003c197e24007008006fd003f2480260860dbd0002908100080017501701080c00478b0004a06cde4001e0819993000c2080060804df90081c4802808010af0a11e4802c8671ac003a0800647036af8826031035803c0080dfb70011a8832408a850002808000ad08001af0b8b61000642faa400620c6170007c0800419080067f004249002a0800edb034b9c80120805b19000360805008001df080026b00b601001c08000a3031d58802c080bb970033708060089f300030085844d000170803c08005d5027bf88034040a10002a080007102811c801208016070028c88062092984000a08010e70015608018080092f6c2790801e08006d900965480f61227d8001449b16000e2d534d400240802d4d0228e4800c02d1440002031f1800ee0b973c00fc085947300005482de080d20d0010e880c4080085dddbc20820c081154f0001288072,
  0x35bc04003c094fdb500001480181ed814010e3999e0003c2b1168004e080080f20caa4801c080004fce052c81f40868f1d00010480160bc640000208001670d5e54800608022250c1570808208000a7047d9c8020028bac0024080195b00a23480d2174500000408008290816a88096d8308400841000bc001a080206900163080522fc6c4002a0802d1f0007c8806c08031a9000840805a080db2500186c800c0be3140038080f23b00184c803c080158312940480043dba74003208086170006a080183349d00084080085f0050788096036e8400b4080358d000a64828808397b100040480c419400401e608001258cc2b082ac080018d00d78880240e7090006e08012370072c48018080f7e70008a480a6080038f0354a8802c080001d08001d3295e210010080001f14a00080c80800223c41e90806607b79c00302823dc0016031398001e080172708919c801a080050b90fcf88022,
  0x6062180022080314504b35480300805ebb000e4c8054acda240024055b5403f202bd90022608001d3337c1480ead5537000080800c8331058080780662f0000a092e7cd00000c800208089f5000298801e02c824002e0801655001c2080266c5114000c080028301311480120803d7b000b0880dca9656000923401bc00c4071f34004ea126f8005a080078b452c1c805a080094900bdf0800e080c9b5003acc802e112ae80036031fd40038026504011a0ca8c8008e0a275c001a345ef8004c2764800132088a04012e1006c00016808cec00ea08004b106abc0811c08051df0009c8800c918d1000060800c730017d4808e0800e3500211880b60805d050004f480220800851055038801e080109d016b54802008030bf01ff7c80160b47b0018208000590493b4823207ce4801f8080037321bce880060800dd3004c2c8014,
  0x82455d0010d0814a0800869007e8c80360801bd11467d08078080041900ef0080067f414c0016080043f0048a8803008020770177a880245cc22000088c75b000645e2bb800120802d3b00a884804a080015b08001fd00a5b1005a0895a8f000094807e080003d077560801e0800223080026500b89d00480c12ec0012081f2cb0009b080044e0258006c08004497daf308012105fcc01b6080004f0fd380803808736ff00011080105d84f00014082112d000208803009bf01300000880368d277c02f808005fb0974c480960800b2902a4208138080326f0062d084401ac410001c08048b9000e888032a28e9c0012080266f0a52f0802a08006cd122d5c8018833d1400d80801aad00841c80166fe9d0002a08093430008c4800e0800b8d1ac1a0800a6bcd0c008608009fd004b40809c01fda800180801c3309efa880063055c40016080009dcba660800c08065f3000a98803ccae0f000260802665001e8c804e,
  0x8001a308001a5015b150010b4930c0042080122309b640803c1731a8003e06367c01aa0805f1100041880460801271156cb4804208001010248b88014080007f333140804e08001af00caac801c39ed9c0002146038002808533b10000a8807a0803f3d01f2bc80045d27cc006005bf44005608000a72a0cb0807208005d511e51482ca082e20d0008c88304080321501ea5080ae080089fcd39a4801e0247c800083c01d8002e0800295005ff480420809f95000378803c080159706d9b0804e0800883001df48026b37fb8004608067130171248066584130008c15ee18004208009710976c4806408018d700ff6c80020814d710002a8800c0803e570007f080102211f000566822c4001c0c6b04000808001d300bedc803003a3dc002208043330041e8801e08173f300024c81e81f6c9c046004679401b608000e9010980800e0801471001514801e28fe6800300767c8006c,
  0x1558e0035c023ae8009c080023b080044f01bb510054081d4e9000328800c08010790048d080d00801b4f032c7080de08140e900038480367ec498002c18be7000ba08354a70001ac801816c2740078082fb1900038c802a66d25800b223810400720fb0a0006c2cc568002010aa08000a08008cb45606c801a62dec0002e08bb199000084802c7aef8400164345e0003e0327ac08da080157f0120f080380801e170025c080600800d211a9780801819e05000060815ce5001f5480180474ec00a008098c90053f480c241a790002a284a4c001c04b96c00200800959d89064800a01b3f0000808004930800511006b61001608001612e78a4800e0ab33d50000088022080e63f0061d480480a91dc000c083214d000894800808006d300402480700801fe700a98c80c00800a81021fb4808a0805273018d68811601e9c4048a08003cbc8479880e408000e31a81a0809e,
  0x3a3a04001201ba50000e3099140028080cd5b00200480140801d7500f694803013cf0400780804c73000e748064027eac0068aea29400c4080035536180c80320805455029f1880460801e6d14bf2c80ea0800ddb61ea9880a403dfc000b81d6490001a03ddd400100800bf518c99c801a08649800040555c0000804045000a20f91e401cc080015d2db22c826c11e0fc00040800821027924802a08003d1003de080f00c06c0014405989801864d9064010212b868008c080b8eb000170800c1846a800606443080058080092b1198c8800e056e4c001e1c699000e403e198001e49177c000c2e5efc001208003131d443080340996435000018800613821c0018093c501000024803c10635c00443a58cc005e081990000833e30000be080035f08006f700939d00200862ea50000948112,
  0x8032f30020ac80260800fef03e69881a40801eef02b340807c083992300040880244fa880003608001eb21450c80bc5ac43c0010080fdc90001d4801406743c000a37a3400038618c10001c080043fc9ec28800c08039af000d808240080000d100001d875a01028e69fbdc00a805642401c807761c0014080545302d83c80720449d8002a082de3b000094801e4592d8009a0802b4b002664802c08000e3223ccc802805b52400140216d40024521d8c00640260dc0074246e9c006a08007f702c17880a45fa110003c0a682800c60802ee7000854801c44c76c00082cac740042468580017a0804aef00726480a608007550c4740802406b1a8003808008f9163258803c0801279003610812a8b5ef4030602c310000202a7dc00f608122710024408018020b3000120800e2f025f0481b008013df19df74802208000c708006230169f9002a,
  0x78744001408036cd0009c48016080b15b0005b880b0080010f01167880100801f0f016578801a0804b59002044809a080006708001df036a210092627f1401c05b530c030619aa90004e08eecc00860809f430001e880581a884800748d4f30005401e8f8019688c35c01140801fa50008f4800e169b28001808002f900a868802a051b3c002443961c0082080006d080016f035959000204bf740024081fdb30000d48006080267b012cd0801e08003fb0064f480180d4d9400ca080023317ceb08020135af0001c0800419104e3880200c671800422807a4002a11daa0013006c900004a03321400460800d7910f560801a0ae23c0042088e451000118800c08001990228b08238080a3c70014a08008080079f018a3080523be854001408000b307d17c80402af78c01321bf8a000d40800943002c7880e4196090006c08002cf080044f0075690022,
  0x9a2c0038008008590a46c0816ca95018001408fdb07000040808408016c3000a8880102a08280032d0ce4c00ac08002f900582c80620809851000398800a02d3840002080704f00058080100688e0008408005c90ad59880320843b1f0000dc801c0807bef0160ec800e01f6a0001c080001f909b8880ea08003471d57c4801a08011c50059608070080084133678080080d313000d008075a10009f0808c0806b9f00e31880640803ca70076b0801808000f116fec0801a01ed9c00de080004f0800083089031007c08009f707fa28816e0800b3f00209484742cc34c00980bf3bd7000004810e08040a30172488028080ba6100058880920a63fc0022080a475001230801e09177c005a01b7e000d2044d6c003c0800a3101eb348044080d8290002e4801208001cd53eef8802a08001fd0c3fdc803c086ca4001c080046902e80c80200800d3f0021d48090080cb9900254c801208006f70170b080240511880016,
  0x8001cf0b9874800e965ae800124a617c005208000250b4cc08020036e00004242a2ac003a08054a900ac68806008191150000a8805008023f3037bf880ba08000530800089036615053408006f10c1a2c80160991e0004e082e52f000954803808080a5000f448016319908004e0a4173900000c800608157190000c08012080059f247b84802a080177b00fc4880360801cb50014ac807e08089570007e0802c0801e89000e088384039680004cab3c4800360d998c00020801159006568804008baba5000018808c080015b2457a082a601b02c002e08002c5030fa8800c080007f0aeba080260805f270005748096a53ec800be0803d3f000ccc802a06169800120aad59d00000c800e080e2c9005698808408b0f0000a0802f1100084c804208231d900007880b40800c1151f45080c85b1800002808006470cb6108008080215f03b3e0801008000a306ca80808a0458c4003073cbfc002c121d74003a,
  0x145f5c0044275c2c00d0441b04029a0803c6b000468831e0800955052eb48026080e681001310801c0800905027e58801a0801e6d02631480460800d0110f668808c080134901aa2080100e7900009e080a1400040a293c00200800373b9912c803005263c00b403db340028084c643000144801a08003cb0f85d080065816540040087c69700005480720804429047ac0808a3ed654023c74c56c01ec0805f0900223c80ba0800e350550288018081456300176880ae0803835001444806602279000840800337006c8880f608002c561cb9481aa0811827001d688010081ff0d000f7880720809a9d000abc805a12d710003008002692a1350802a129fcc001e06c5a0004208003d10093e4806c081be99000234803c09300ed000024819e15d2300066370ca4004498a574000c6c3efc004c08000bf078c6c829658e860006a080103d00285c802c08748910001b48088,
  0x103bc40016080102100241880209e8a4800288796a800020800acf03158c803a01f3200006207dd4002c02b66c003c081758d0005548048064a6c0058080184300144c802608004ff00f938806c04bee00088084a3b1000030801414d5f800ea0800e5d09c904805208007c900519082600800dc70045708070ca88700018080052f01bba080180813091002a90801e0803e1d00723c800208133cd000230801c254e68001a0cc4ee1000004804e0b37dab00000880060976f7b00002c802808011c31ecb7c81a49b9cdc0308367c6400460800419080085f003709013208001af0ba50480ea04dd3000aa0837c400a819849c00a806c7dc008a836e880004080018508004c100afe100840806253004ba8804e028f44006e080d4c5000b20801e1d58a40030080599f00033481245d4ac40014a7ca9400120804dcf016030801c038508001e51ebec0054,
  0x8022f7001470803808000890800259035d41003a024e0400140830b210004ac80400aa317f00000c8056080086902ad18800603a21c012a080073700928881a007b1a800107935780054080128f01b27080ae17d5ac03c0212304009c08003df08005bf0055bd00380859240090080118100cc048036393880004802983000462cecd400320802ec30007008028081c883000210802caff768005a080b11d002264801608000b3080031d035869002c0516a0003c083603100009880a60800b2d31985481ac2ae8f4008e080094f005208806e0802e2500bf2c80360309a0002e4c65e40030081434b001a4c8020080013700cb5c80040800a3dd0b0fc800608005ad01a13080080800d55066980805432f9f8011e0800aed01167c83263a0210003603e63c006a080023b6674d0807e0800287010914806c412eb400320238a80016083114d000384805403473401a411a5040374,
  0x596b8009208052270002e4809008122270002b4804c08025e105105485be080872f0005a080080882b0003c0e4ad80034b9ded0003008944bd000030800e10047400a64ed9f800068ef5b4003ccdb99c006c1a6b14001e542910000808000ef080011900f6410046080019900f6cc8078081a73b0022ec8036080235901ac2880440819733001690804eb64f2c000408006474afe4480303ed66c003e0800af34876d0800608071050106e4801e0800bb935081880be080006508002b30387fd009e0802eeb09af908078080a4230015a08046080010d01a40c8006080009508000e5b872090032080092f0069bc8186021bf804de08033b900173480020ef2e8004e3f0c6401c602a570002437cf0800080800a6f0bd428801e24588400600801a050063dc80040a481fb00000c800e080d181000158800c1da8e000240e2c4800760802ac50007ec805008006f701240480240801dc500079c800a,
  0xa9c2400820efb80000607ccec00121621b00002080032901bbb48054043f54000c63928c0666586ac000de388394003a1274d0002408a628b000018801e08000a7037d4c801e0805fcf012f308030302a30003c0a09c8002008040f70247d8805ab84e64000a30807000540825fe5001098802a08064a300030c80200800a7b075ab480240801229028c34803c4203bc00a00800dff04569c806608006fb007ff880620800fd90e27ec80062972d800060803d3702966c80760256e002280801e89000c30802c2114d8011208006b900cf248138cbe38c015808018770010c48216a8e668007e08003a90b7b8c80220762d8008606dc34002a08003972d3788808805c41800f80806f610072c880040802a25000de0805008005110824c0802808012af033b708048080001d345a2080244ca8380030080139f000df8802c67de600034,
  0x802ec106f4bc810a08008155b922081a2080042501c77c800c0bde940008080187d00235c801c08029830bb31481fe080143b0a8c008002088083d000094801c0800e6b23e8e4801208043570004208104040b3800ca03314400ea3588900194076d48004681410400327dfcc8000a087ddeb0000fc800c0bb4f40012081c427000e28804a0470fc007e083dbe30000f880283d7d480014644d400046080d1c3000e34802c09bccc002a08ccf4300008880640818b990024c0812609975c000208009e300db10801cbb37b800666ecf94030e0807ce50069d081b428fc38023c080035f2e013080c00800b030344f080dc32e548012e0809f2f00559c804e080b051000ac080240800581158fc88040080009708000df070579003c080064700d500804e21ac14001202844000180806d4f0032108014080083301f688801c3903f0001804cc800062498f34009c,
  0x838b4300058c800c080add10001b4805832913c001808017330084848008080247f006f14803c080020b01f03c81aa0816073000760815a42c0e400b402967c0042080008b08001250250810156080df1f00036c832008026ef020c54804c0caf5c002a1600f8000e08b8dbd000074801002d474003208048310039588018082e99700024880240800529002cb0805a080055d3e4af480be080112d00a320803c0599e8007a2d0eb4001c0802231033b1c8050080399101048c80040803b59000cfc80240805a9d000c6c80140800ab50039bc8054082fb730000f48006080020b09db70817e097e54014613f7a80004080035936b9a0808408005999995b8800605ae4c017c08000c108000e366d605002209bc1000440a59c8d000008804cbc1630005a085519300035480d4080a51100017c812c08028310035d482103c9064016815cd1c00361ba0a000826f582c008c080035508005090045d500100336fc0078,
  0x800d8d00171480b4080554f00367c803c06cacc0034069e04004e08085fd008b8080120800c770e10b4802005b444022c1f263c000ed5972800480803a51024178801c0801d750326a080020bc0cc003016201c001c0801a51010a04803c02978400fe0c757001f208032cf003ab4800a080402b000b8880f00800301009a08801a2ec31c002405240c00240fb054003408008bd01ee7c80021078e8002e080c277000564802a0959a8b000018800808028130021e880228aef4c0018080594b0008f4800c08042b5030e94806e0801795000e608294080047fcc28d8824c043a6001e6054d640072080050905b610800c080002b08001eb105f690030659f38008e080085d0290048030081f80d00008480542b87a4005a08031f707cc20800c685de8003c0800a9f231f30807808033ad06696081041ac798007c0802ccb00a2608072080047f02007c8008080b69b00143c803c,
  0x8009070049f08010080008901bb70801e07de74010208001bb025f5081dc080ee6700095880240801ee30057d080180800b6f001c0080360815db100073480e2099a5000149185f80018038a88000c0805b79000460800408122c900100880060800c8300db9c803c03d02c001408cf7250000148046080055d025620808c020f0800a0725ad8003c080010131e570817c471c8800640802149022bf08050026a70003408e7b800a8080cbff00043882d89998980214080332b0005a0802a080375d00228c808008007edbcf174806c224d94000608010a50406e8810013d5f8001208006a30c4014800e0807b4f0008d8802a08059f301ac24806a025440005a08172e5000384803c08002e70060cc803008939400380830dff0000f481300430d40050087397f00004c80ba080d7db0001d0806a1898f4003008002a1145e6c805608002f500b41082680479a00210081f6b5000a80800e,
  0x810229002224810c028074012208043f9002b40801e07e934004c8cf8ec00800ba154002e9924900020087054f000050801608007f72d89f48038082c61b000b4480425eff9000d6080052702cc4c8038080398b005a74802808dc7ef000024801e12c85800380781b8001201ad7c0048109a1400225e2660009c080135d0165a882ac8ab7f0016e0801ea104d01c81380804e0b03fe7c801a08001af0c877080040803037006558802601ccb4001e08043e7000500800a08324590004ec802c01ea0c0046310b1801be6c6b8c00360a1560018c03d83800a208024af00089c800acbec50003208001b7071474801e0801da5000fb0801e080d0990011a4806a08000470b4600801e03036c000c081a34b00102c8008b04afc00360800989bfabb086c4080009708002a508c8f90012037c5c0030080181d03ab9c8012026100000c028b18002c,
  0x40b18801de7716fc02ee160a10003802c980002eaf7a840062080413500fe20801c08003c70a68d8806208024c500451c801e08001f31548c8801639c18c00029bb4680088031608003c080115f086730802a1000083076d7c80c2080181d08feb8807e0800cf10ca59480300800557004cfc81080801a690036f4806a0dfd58005c0846f250000a08016080129704568480200800dfd11f204868a03356000fc08005a7272b58801808002dd0299f8801808255a900021880280d68d8000c08003d7160260800c440358007e0800abd0b754c80a20802173001518800c080204701ffb080120808f99000b048012084853b000108807408002d7157c40803c080097775f568803a08018c106429c800c0abe4c00380800e5703325c80406bd1bc001e080387d000e7080c802f900006c5cb4d800340803ae10144c080749825880066081302b00057481a245733801ec0805c89020c7083aa,
  0x81400b0000fc834a0befa0013e05b864006a1bf450031408001df0833f880164234140026086e30000a0800eb701b18c80300800e876a4eec801e0802a2f062e80802c07a318005e080063d0ed27c801a10365800120801db7029d1c801c68310c0030057d2c0032cde0b800107d332800c201ddd401300800ae702b20c8084907fec000e088fb8b0000d08106080a9df000b04802c24e8dc03ee08593a70002d0800c081a7f50000a88002080191500b974801e084be75000088801c080103d0208e0804808000b3053a308008032f80006424dba8001e05bfd400620bd80802d010eb18001203f7c4007e083bf11000428805808006552576e880560801ecb00f79c8016080067f59bf50801824dbc0003008113590022e080964aaf0c004808e2e1f000054800608173a7000ac8803c06bee0001408013c3016dc8819004e3180068,
  0x4ff29000123bcd6c00860806475002140801008331cd000060809808008830745908022084a0530001ec80b42a1fec00320942f4f0000208010080151f04344080c62b065c002001a824002a080975d0002e08034080051b02b338800eaa533c00404776cc00f614be30001e163554003c0800a67038d0c80960800a7f002970801895c52000085d7e10006c267878005e0801b730165b482243b432c0198080402b04d61480d81961d400faa292a0004e0801475004a1c802608000c12d3958802a645f940082aa59e0000213c6c402c408029830061ac814815ab6c00c8080422900079480163e1738000c26cf1000122d081c000c05988c001e080017b00bf58801a1ca3cc001c080483100062480480811e91001284804a081e7b5000328801c01b57000f80802f51041780804005fd00006ed2d83400b8,
  0x180000b593a488032080578902df5c801e32a508017a5187f4016215a3d002580800b2d2e0880848c0848e5d000328805208016f913fd1c807a0802911083a10807e07d33c0010080addb00179480360800059080017b2208190056132f8c004e08025010251008016085313b000054807e08063670037c880480801ee3025cc8800c0800f5b0040508012080118101c0a480080806037000334808a43a3f8001009b808004e03d53c005a045c7800120803ae50214bc80542fc2bc00321513d8008808043ed0181c8804e080014b080021d0fa76500c008005bf2a5724801e40dee0000e55595c00a611bea80050035db80078080010d0e9b88801e2273ec001c080c3950005f4801e0800c611105c880ae08018eb01af94806c0801aad0b3b148104074b94018a1d578800ce082792b00044c801c02f55c000208016e100b590802a0c7c0c004c0800151080023b0984e5023608046df001dc882a4,
  0xbdeb800380836c050003988036810c8c0024025454002808019990a7d3c80260800097080036d02123900040b1a20001e0447e40060080073706c984804808540b9000294803e080605f00c3688024d94570007809b7e00016080017f00e6dc803e08011d7000fb880460351cc004e024f9000080801ec10050808106080d7a1000dd4801eb61a9801f20200ac003c08003d129b8e486ea08002e701e8b88056081caff0001248022182d78000e0271cc00a20800827002848801866e8b80048088d7d500002880364187d4001c0800be95bbaec80480218dc004a06a0d000160800cfb00c9cc8002082e735000100800cd6f418002e080004306a73480080ff12400100844140056080c6a9000190801c08013f30576188056080025103350c801e479510000608000494cddbc804e060b68002e08c22c00d2082a3850009a880140804aef0014c0801c,
  0x11f07000360800eb9004134802008ccb4005437abc40072080f88100288880f6080038f005194804c08000d35a3d14803604ea38001825fb7800140841e490000d0800a19f8cc00260802627079310801e0802f75006284805225c2f000a8883560005a0806e3b001e3c802008007c907cfcc81d808008bd00e3f48062080267b079868802e461ab4002a985b48000808006112ba7b880640678300078080127300240082f062d22001300800cb30a0440819e50b9ec00ae09aebc10000188044080006508000a7053661001e08951c001608005d508006df00388900aa39bc540012080b50100014080120800a6f004a14801608001bb03aa70811a3f4bb40044083d4c000a08151cd0001e080181b5bb0004a4ebf84007804309c004c06b0ac001e080f5cf000228818e60b99c01ea0803b1b006bb880aa080022300877c85160c3aa8002e13d4cc0072,
  0x80026b015a74802431d73c00a20802923000d2081f4b63c0800580800089086e6882e80e54b8026470ed5001d616152400120260e0000627ea7400548da30c002e08021c1003bd080500800233d5bd108034080357d000528803208001fd12f55c809008000df080028d06add5000a09b010003c081427f0001088080065258003008003c70046788076047fc400180802c390494ac801403fc4401983ade3c02500801cf300401481fa0236b0002202a45c00441df024006488a69400320800515023ac8809a0804787011304803624cbb8024608007cf0a8ffc80ae0313b0001803dda0002a0249b400260800239008b008066080374900071c802263d47000440cb308003408001a30d3500804a0803a79002e4c8028080015100f7d48074086c9d300005c801208fab000c6080364f00c364812608064c100ed68848c1396a00118,
  0x8011c301a1e4806e225740006c0801ac90056a8855c080062f02d2d08110080078d55d410811a38a31400120956f8004c66c1e0002a0924ec500003c801408007b501a7ac8046232a58000c080013313ef008020825a40001c93efe8005608c4435000034805e80c8e00078081d843000990806608000c1094ddc8030023004000c578e5c000e080295d0678b0808405a758001c0800257600e10814c08e4e2700002880cc0880dc10000e081a408002ab014af885880805e130038688064aca94000140801a03000a28800a084f5d700003c803208000df29da60800a08063e9000d5c803e77a730001e080c4f70015d480526ab570003242d444001004851c004e0811b0000c043d280044081f93d0000d0800a171474003608039ef00579080ce5de20c005401aa14000a081e287000138806c0800fa34d27408008c25d90000aa96af40018,
  0xb8be7900000480fa080373f0024788200080cc19000568801e080006715b50480062f053000160be0bc0026080cf5f000de8801275dd9c000406bd84002a08051a101a0e880565c0b0c005860b6f4007e08008bf00840080302c2da00012080008b04617c808a72e80800140805c470004408048d84e10001e0967e4002a088120f0000e0802a1af68c000605bcc00046080067f00279c801213eff002cc149318041e0263c4012608085db004e3080620800251009a4c804e08000ef0800649011571003c086efed00003880060bdb6c000602260000160802c2f01ea5c80a82c202c00080df414002a86b82000049271f8003808001a500e4e880e80807e7d00466880445e15f0000a080c3cb00111c803206b878000a0800a39025bfc804a0805b19000310803a491b2c00322a075800e208000953f245480f208002d7083b30800a,
  0x80019902390480380809df10017fc807c08b839100009c80360800083372930802c146098000c02e28000300805e39019c60807008002bd0348c0800801b0b0001e09d534001001f10400420800a610566108014042ae800240800b1b001ea0803c08001b108002f9011dc9008a1f6c840004080035b051a7480140803dc1006d1c80469e57580020080348b011d3880dc08042e30019208072080025f5baf1c827804bc1c017e4fe63004d4080274d05932880e0081106b00012880ca04722c000828b14c0006080f563000148800a08004250a05e4803e080062b032168800a1000029c4cdf480500214e40012080327b069d9080108a555000800813c5d003f1080420800aed09d8c48052115878002022f598005808001bb5e5858804e038214000c08002bd00864c806e31ee080012adb55c00700804603001f2c80660802681005f58812e08085d500077c83ac862bcc00bc,
  0x30d4c400300845d3900003c802c0d2bb4012608a668000a0801d4b0125dc803208035b70019308010080007f08003d7032e51001a080175d0114f480b2080115946ad78801808008590c454880302578f800d4080081500448082a0080037300734080280fff900018081540001e0802203146814801a0809311002330803a2f7f5402360821455000a70844414a988000a0e973c0026735d18004c08000c5050bb0803008067c1000570803c08000ad2eb5888030a3da1800120800e2f3ded8c8002080110b00997080720805e0d001a5c801806b36c002204c18800020802a5f00227c800a0834c930002a0806008007bbcb5b60803008012b30027008078080166f15f69080d208051890059dc80a20802f7d041a78810408000350ffaa0805208f6d31000024802068965c004e080139d000da080760802c350024cc806c53de1c0180032cac008c0800059028814817201ae2000320828e430009dc855c,
  0x80f1d50016b880065d4c0c003c0800d03002f3c80963c53c8028008b9a89000018825e080011908001d301a16d004a0804c57003f88800408099af0004e080180802ba3089370804e3bfde4002c080015100d6548060080010d01f57c80480d0fc4018408000670745a4806e4c63780018241f88003c080ea4d005ea081c802bed0003a080582d00a22480780f651c0018080006107b12c802008e46c0006133a3000ca57a5cc0188082344d00007c816c10a8440002450470006608004bd080060d005675002a03ec500054026ba8003408001cf076200803008000f104fc20801a0c3a5750000048040620ea4008658342000840805fc5000dd88004080031d0800427011131000c0826585000348802a080023b47ac6c806c69927c011c10f1ec04ba080137b0047a08074286a180018074458000a08000e502b7ac8024080183505bb6c8026082044d0005e080160809373000b7c8084,
  0x897a530000248018080184d005f0482d072d4dc007e080082700c540823c080187d001e28802827e688002008018eb004e288024080014b00c3d0802a08007c93b4b2480040802c2300c5f480a4a9ff9400245b8df4000a0206d000260823fb1000074802a080076d0162708022080271700b3648032103ca8016e097b30700001c80300803463003bfc80580801625014244812c0800d138bc98c810e0787f80026110204007c0821d010002f4829003c784038e08047990042a8801a0800f6b30344c80960960380004193aa000660803b11006414800e08005950b5e08806c080031d01fee0802e01e93c000208000b56205c0803a0802db5000cb4800e080496d000a908010080006b07c2308060080058f002d3080cc0805455036f1880c208086170007f481c208001b1080062b00fa91008208199930002c48002081c0550006e8804c082f5070002d0801e8948c4002089230c0064080016701049480480552cc004a,
  0x80468d00120c8096041af0000e08023b10013fc804c1546a40018080004f08001c913670500cc0807735006f2480920818ba1002750803c0802f4b0060588054080109d000f7080dc438918000603b82c00180803373019d1c800603d41000180f7380007e0551ac004e083b1e30006488012080001d9ad094805a08008e11e9ab0803608422db0000e4800601ab0800140282d0000411cf580014080892300aac08010024ea005ac05a198001e62ef5c0012080e1ad0019c8801e08000ad6b72f4803608007c900f0c0803267e31c001208019b50130b880480809b950004b880240801a210533e0807603083400980801a890e25f480120800805010fa0801e08046d3003bb4821c3e8a6c00602b576c00100800b9301082480140800de701624c80400807895008d6c8272087291300014080be112074001e121218000c06aa1000440800a67017278805e0eab1c0090,
  0x800095080011906ff3d00d40c67dc017e0801e4d00097881e80800c250023c88078035b880072080007108000c709ad3d0060080037700436c809408004930031a480326fd868000608165b5000784802e080025f08004070077110018177660008aa0e444000222fa78000a1c75bc001a08008e97024c0801878dbd0021008009c7283bd080ac296fe8007490d8500028080099b01536081105812c000240801d350cfc98802808004b10382088038081670500036880220809e530007748038382334006498265c004e08001b700b0a080800805f33000460801c385f98001a14f66c004e08c608001c14e560006c08001eb047e088024bebfc00050257b600184080260501ac5880508dc538060c080001f0d67e081b008038dd000d00800a081e4db0010bc801408013df16654c800c0818c350001b4801e0814d55002f90801c08001cf080023b007ae900060804d33000aec8024080c019002bec8024,
  0x8003a1006fe0801808020e30233f080462280cc0006080009703f408800c08000b508b140803008002391a5fe080f001ef00003e0583c40016dadd68000601f98c008408019cf010854803e0800c310cf1a884420801085004f148374a578c400100803e0f000a74800e080005308c560808408013873428f8800a0806f1f00f99c80680800f0b4866bc805a08001bb080028300f681002808211370001b080a8856b600042025e84002008088910070e4803608091450027d080100800829003ed080cc038958002408007cf0035708050080014b3b39908052080201d00096c806003abfc005c0806cf500be6480221e78900038080055d091b40800a0cb6c4001829a36c00b0026e1c005a332818003c080066501d290805408ee0801e4080004308003730e070101920803d85041c1c8144080ae9b00a91480320802f0b0015d0801c0800047327888806e092d04001e08006ad045260800a5722140060,
  0x8014bd006764801008004cf5ff7fc83560663800028080043f014df0800208008e90025cc80ae025d30002201b6e400320804847002de8826e0801999000f84800e01baf00018062000001208002e34ccc3c80220800455058f38802c0814cfb0012408138080243d12c910804808225050007c0808808000b5080011b0e379100360502d4003c15bf7c00de080103d0011108074197e18004608006a123b20c802c0266a400c408000295e8d148116b471f002d42525b800aa0800a1300226c8094080058f0035348002021e98001008007130047888014081189d0020e080061441e400a608010870017e8805008076c3014de882ca7d25a40024058f840082043a580054080ca690022e0807e38124c007230b1c00030080024b01d520803e080f3050002ec801e083802f00006880060800aa913450c801e0800fe902116080d6157d1c00140d84e400462b9c8000b0,
  0x3ec4f4013e4ed150000c0fc3880006082ba6f0001cc800a1442b800664c6e3c00240802a650c50c480242c2c7400420ccdf80048147e280012080043f00729c803608026ef001b48800608343430006cc8008080bc8f003424802210a178005608011593cd504802a036f8800ac080ab89000300807a080026b3fe1bc841808296d100023480a20801c33015b8880b4080028701323080360803067004a7c8072c8be60006e08a23fb00001c805a08000fb42d0d08028080236b082800804848ba300054080029301ed68807808000c508001cf01dfb901a00800e4b4ba71880060801a0501ac8481b6080713300a6a0800c082102b0000c880160967071000024800c084c3990000e4800e080085d095d288024080159701aaa082700801ad508e480816008000d3080022301f2c10210148fe0009c0800449028308805489b44000a220e464002a5dc138001a6501dc000608bfa8002401c520002a,
  0x96e745000010804208017ff0101bc801c12aac4001a0807853009fa0805808040f90042f0801e0801b3b000c9c80020802263001a3080640ecd7801701b26380334080a7fb00ace080060803acd06540c803c0802f0b023214801e0800fd1038160803c56af780036049104002408001b115267c805c540ca4000a1a44380018080980500f738802c08013eb00976080061bafdc00240a8674001e0800f170129d0804006d7100024c4e168017668d494037e17c56001380802d070041f0801c17dca8002a0808aa3001a7c80320427c0001c0806c550033788020080465d002648803602fa7c003c080011501433c8082080ae71000ba0801808003ad01b450800202015c002296535800425e149c015804330c00d608000b501f03880cc347e5000325445a40250081933f0007a480862dade001b00800269063b00823a2162cc0090,
  0xba42dc0028534d740026080027710f630810e0801f8505099c801608011a50053b8804801f8a8001e080055d005acc80082248b4001e0803d8504ff70802485bc0800240ca820001008008bd030fc080c202d2a4009a330be80138080081504e4f880320f143c002a080285b002b60803c0804fdb01aa38808a08001b100eefc80480f5ddc017402216c00d6148b300090085ffc9000030801e37ac6403f80801d23026e3c802e0801169007128806208009590140bc80ca337d10001213899c007a739e08001808009a3002ab8801608001bb00ede4806c0800a9f0074c481f43432c400f6c0b9500022767f94000e090e22700001080160882a3b000054801e08012b3312ca880360804c6701dacc802c080725500217480a6080004708000bfaea06900f0199938007a21468400a008001fd0885cc83c824541c000408005570cb3ac8002084e77b0001e8803c,
  0x8215ad0014e8804a080028d01841c805208002f5012b40809608001fd0e661c80060408a8002c08035810004708072255d6c004608000bf08002e301a34100ae08d24c00b00800e95001c7c800a080119b142e3080b4144cd8008408001af0366008158080080f041450801824d2a000cc01a918029a02cf3c0064042a14025208583fd0000d880b60800b891bcdf4800629ca7000300802659000b30800c1c3298002a08e054001c4dc5ec002008345c002a5d03380076080032903d7dc803c0802c09008e8c807e08226b700046880420805abb008874804a08028490147e08040081aad3000120802a9a212c00084b3784000c08066d1002be4802e08004a36a876880ae1e4224002c03832c004808b1fbb00001480540801ee30c00f4886e081f7ad0000c0803007dfa0000803661000221b80040012033e28000e0809f91001b04801004d97c0020,
  0x800ae71be5bc8054080340f00057c80360841a71000360800616a8d4006602f32800148954e000220a6e0c00441bb86400a60240d8003c08018ad012ff0801a5a1ec400040b388c0024080373f0010bc801e9afc5000440c3d28001c080001f08002e726fd9101c4080048b0124b8804e08166a30023b48016080193109b9408038080006708000f102dd91006607cb14005808e25bf000054801e0800d8500bcb8801a0802ed30614bc808801dc04012c0800e1706840c821208000df0546c881da08006b900e0448046080c133000be88006080008b08000c102961d003008004a305d45c807a08043eb000488801208023ef009cac802e043638007e09ea0c001408009d90161fc802a080062f006340805a080d3a500077c832a0406a8009c192980001004d9a000960801345003c9c80120818f370003f080ec02a458008205f0ac00020dc19003ac0801d890026e88014080024b740090801c,
  0x1ae44003608011a110fad0801e246534004844eb0c00080203ec0018080035b117fd48058194844000e0803b45001f48803c0898600040127fe0000c0800d1f0129a88030080280d00b9e88018084e431000138801208006fd0035ac80200805eb700649c806c0f6644003a08002f907e2b8801e0d331401ce080058f0b883084dc0b45a37000008805e08004ff9ddb8c8014080eec100069480220be170001208006b9006324804e0811539000330825a0a1194001608007eb097c50801a0b6dc40082080049dc27408c00e08008298b2df4804e18e200002a0824e9500028480069032e0007c19e8e8002408380110004e0806e0a92740010080d9570004d4807e080dae9006e2880024db7a4001c0800ad9002274809e0800a31006cb0804c08130af0031c880540804771000b70802c0807e43000c88806408005295e86908290bd68b003c0080078d013b108114080326f000628800a,
  0x8007cf03dbe880060817e4300031c803c34c06c0054258f7c0004080025900e0dc8014c61afc0006033bf00024309d48000602cf74000c0800e8f1395a48052098b8000d2084129100008480ec278c9c007608017f304ba98803808007bb00204880be08041bd00cffc821c080350901f4c48092081f963000190802a081b0dd0002cc805abb2b680064080038b3b2b00801e4da11400240800b470019448074082b88300028c80d008002f908004a900665500620c0fd001240805a13009258815208008db0120ac800408004c10178ec802602aa9000160801aab00b9f480143e0d1c014a1f3c280004080018d00930080387a60f000ba1a089c01ec08016f7001214802e39e1d8001e0c249c0066213ea0004e08005179d8bc480248d64140026080030100f650803c1198e8018632cc4403e40816fc9000b6c808429e0dc000a344b080036,
  0x3cbe000d25ed3140046080a27900393080480849de70002a080140807d45002f68804c082507900012080320800e6b015d6c8018080198100244c801c080013300fbf4803608029830361988062091113700001c80ca1830f0006001a13000140800641004e98801808005db149f68800a0a8fea700000c80260801af3004ca880580797e80054080033d007a4080380801867004e70810e080325d000cbc8124080041b006d1486c82316740018046a2c0006264160001608022db052224800e024998005e08012fd002b74800208003a1057788800cd0268000060800f43002704808809bc7c002c08001fd0ec33c8064093ccf900000c801809e634003e116fa8000a0824e0b0000fc800e839278002e0801f0f00f4a48240804594008c08007c3009344802a051160022e0801139008aac85320809f370088e08030080041919c500808405e038002a082a7ff000174803208e44070000408024,
  0x2f2f000486578c0000608e42c001608001f700e86880304f9278000808007c3011228801608024f7014dfc801208003fdcb4768801e08016ed0011c4806002031c00aa2bc858003acf96cc006c080291100fd5c802a080089f014328805a10000c72789c480d20800fe9005700805c087b641000058803c7a8850011e09f36c00de0873a7b0001c880561edc0405820804f1900419880ac0800097084b70818e08028130010c480720805623002290801c05bab8000c083019f000180804e080a9d900146480129354c000902309a0001a0cdd540036025600005a08010a501f1848010056934005c08008712f2114804005ae7c001a0805527015040800a0808e7f0004ec801402d44c007612058800060904ec007e156f3001220800043080006b32594d008208049df00061880620800ef9087c5c86d6354f1800240e8590001e086f935000054801a,
  0x800e2f029628810e93372c001a0e2f88000403dec0001a08003d1025ffc80467a9e80002608d415900001c80469f9ac800c001b3d800260808b57002da4803002984c0036080305500373081480800971012180802608202390007e4871408139db00160c8052476f88001811d108001a2d0a7c005e4cb678009008007373b1df880240837bf50000608018053eb000ce08003a9080051500d1cd000a026400004a0c778e3000004804c54624c0060053b14000e116c1800700805d67000348801808008c3281cb880560841077000104803008003b9022cdc804c6c2ea400060fc8280020080b2490002188052080150500c5c4802c080c7750031b48016080006b08000f1063ab10096080359b04a84480483b1aa40006d23b58001a08038570013e480100800be900632480e00804a8f00379c8388069e34038606f6f8007001f5780008080006d0f8728800c,
  0x2d548006a080166d004434805c0800c5b0396a4803c09b24c001c08116170028148008080059f004f3c809a0223980008080170f031718803c08034af00a280804e06c74c00160e45e8017c0f9ec00160080028d01d400804e08008a50f26ac802a080224f0160508062133274005812567c06685be0a4000a0800b03026e988006bbef0c000802f794004607a8b000320800f470f53e4802a470008004e061aa4000c1ededc00100c7d94003e025e5800b4080015108001f7095d21008e81033c00068fbd58002006d6e8001e05c81c004e080005908001a515982100700801ecb00288080f0080bb4b002220807a081ef1f0001fc84de08245890000f080c8080002907b520809656a00401264d6018003c0800aed04909080100800b1b043e9080260802a9702245480100800137018624801a5087f0002a39be04001060711c00d2,
  0x306b90000a0229ec0002094948008808002412f97488014579f4000ca08001f3080052f00e67d011a080119b007578813a04cf94006608040f9011d2881c21aeb0401a40802f7d02d064803a080079f0036788056080217301a83480ba08009ad2514f88138596678006a0262440018080a0fd0002f4805a08002512a1590800c0c4008004402b8d00174a8e7f8001c57dbf0009c08161690002e8803608013810049ec8032735148010c0ea5100008080011b123ec080280805e8b000c908024080023b00a5d8806c08099e50002108012952be4002a06d368002a09999df00000c80120802077003120823a0804fc00200b9f04f000004801c1aba04006c080055113536c803c0800cbb005334805098f60c001c03225c01c8a8318c02de08004fd0b0080803608e5d0b00007480300e98540096041938002238f60400ae08000c574eab880b0,
  0x8000f1012f24804a0804f2d005af8800c583850004014acf00068080032b054220801e0801ead00082480120805ddd003980801c080631d022c38801408a15f7000020809a0807af500027c8230081f59d0006c482500a962c00260818f3b000260803c029e88006a031dac003e94671800a81a1f98027c0800071275f50801c068b38001208101110010a480a408055ed00366480100800853096a14805a08001b702d8e8800808000ad08002a10168b9005a073cdc002801a33400020800107021700802205a53400603f465c003c97a61c00900803469004764801a1bdff0002a1564e402a01793540028ae959400600800a9300164480fe02d790010806bc800052080534100998480900803c4001e0800de55ec0808060080063d48b340820a08002e7048b94805633c800003442fe28010808008bf038f88805a08010fd00273c803c0800c413d11548026,
  0x80236b019864803a0801951006c48823c084d3290000b080fc60267801980810f7b00026883c608b1a7300001c8042041f380010085c76d00007880540ac6b0001208030e5004d648096080033d00876080c6080234501a8ec8002081e60d000470808284ab9c007e080026908a450801a0801fe10038e4801808052eb000bb48028080015103468c801e1b9d20006601ed5c00080851f7f00005c80100802aeb08a48c801e080008311d4c88012b70f3c0012080004708001fd09bfa10068082292d000650802442afb8002208001250117b480180802fdd020e74800208002f905e330801c282ac8000207696c00cc0800d3d01c04c8058484a94004808000c106ae54803c181a1c006c0800fa700f114820a04aec804560ed4ec029a08003cb00985880c60803fad00e73c801408001a5012ae4804005663400140aca9c00060801ca30054d080220602f4003806d904009c0a6bec0004,
  0x8001c100b07c801803f3fc0018080048b028ddc80240802773083c4c807208005c9ccc8b880600801ebb0017b880c60800be9001314803e0e1710003066fe50001608006fb0424a481ca6fa03000ee0810259000834800e0850777000038809608001fd039dcc803a082dd91000198803804a7e8018608002dd00703c809c0a306c02f809ebf1500000c82a25b4390007003a2f00014809a08000408022a3002220801a58b25400220801c55023cb8809201a3ec00160650e8003e0817053001e94802208048070022f8809c080003d0800049044221001e084afb900015c800801b25400060821b810012b8806617e774002202107800cc625920001e024a8c003c078eac000c081880b000ec4804a0805381000340800a08063f500063c80180800c9100ca14801406bfd4005206bdf0003601bfb4000808923ed0000ac80a808065fb00125c8028080094392bbfc805c,
  0x803c53017dc880820d2bc4001a60b080001e084d6a10003348034080f49900411c8002165988081009cf88002e0800043080004f0836f5003c080051703e6f480420802543000d208020080020b1b1e20812c10188800120e6adc0004376d7c000608160090000f0803c080000d08001af7723390020af39280046080181d000a74803008002c508008330065f5002015001c000c08013df0e6f44800414952c001a0a75b8000a080511102868c80261a1158004c171c60000c4b16f8004a080098f00262c809a64db80000c080009d029bf88030c77e68007208010f10cc7ec812e5958b8015c08098b900223081fe15281c01aac1f3c004bc08030c7002918800a10fa04001208007c34e1110803262a1e4001e08223d9000070802e05a0fc0024807fb400300279e400180828f61000ccc803802657c000402f75400140d4024001c,
  0xbb85280054080a88f006d8080680965fbf000010805408166a50000b880ee08006850133bc800c080095904215c846804a5ec00020800683046cc08012cfc39400780800eb712659c81020801b3b004fe88036033e0c00a608003972baf10800c0800119652cc88020ca8238001c08000a708001b721606100e4080a2bb0057d8804208001c100bea480d8080017b31db5c80bc38f80400040800b7b1f60a48044080357b03cdfc800411601c001a080006b059060805e08044fb0019a48152080010732bac0801008006b9b57760800c080015108001bb055849034a08013c300a10c8012442ff0000a08011f5008c64800208047710006088034080166d003db0817a08055070017f4833e080392f003fa0804c6b1d380006080060d01473c80080802d6500115480660800409003fe0805e1a68a4001e080016f390768800235b844006c080e2d900199c8066080046901acc08022080a18d0012cc80123849a8008408001150588f0803208021b30014d4805a,
  0x8066f500254480b601e860000c08013370023f8800a03ec94003c0800c610044dc824801d23c000c080014b02fc7480183ba3c400d6080028109070881502cefc801140800c5b4285b084740800e351579f880120248f4000e04b478003c4ae490002a08008f900b30c803c081cbfd0009ac801e1f0268005802797800781eed18005c076030001008019990cbd9080260809031006bb48042481d00014a080922f0002148036045e00005a0c2211d0000048088082487b0000fc801a080c88f0025a8801c027b100002080a9a300a6cc803032d07c00240d29f4003062a904010022221c009008018fd002d9c819208000f103be8082c0080028300d900802803e9100078080002508000e9260c41007a0926e40036039ce0005a0955d4f00002c8012360a480030080023b0219f8803a086ff8500009c807a505b40005a1852f40172,
  0x80aa17000440814e03606c00020572200036a2c02c000a0800f590059a080240800ce303046880f052f2180032d03d5c00a002780401a001c2dc020a026f8001860800419003e74803a37410000500537a0002a029534003a0804c570065b8803e166874007e0800d8b08f360802a0800a1f083edc802808001c9020f1c802a0801cb70067c8800639801c002a0800e950019c8801e3d1c4c000c08a5e5f000024804e0831edd00007880140219d0002a01c70c0058ca57740080989d2c016c080029508f18480a808cf82f00003c806c0a2bd8d00000c82343d2744009e08011fb0efa8883a2998a7c0046080030501c3688054102f3000b40e8218007e080017500f03c80200800d130f8c44801e08020ab06bcf0801c08291d90007f880360d20fc000e08000a701f25080180b96c0001e0a29640012522560000a,
  0x1c0cb4002808167690001a4807a1bcbd8006c080077908a890800c08009e3d364d8809c03604000400800347006e40806e041efc00120800a6f027c4080543f521800b80801d1b0439f88174080038b08005ab00c6c101a602291c009c08486f5000034800409755af00002480063a057800140cce8000220aa989f00000c80ce08004196e6ce0802e0800089062784824214d7c002080801d4101a73080ec0811593000658807e08003d70c1e34806cc6cfc4007608006070811c8805001e1b800120801807000b3c80b80818a4900027c801405c82400c40800bdd0049a4802a1a5860001e086583700003c803608011a7000fd880241b43b000f008007d31bc8d0812c08037f70038b88030080075108cd788024080050b00f210801a08036b900157c801c0811ca50002c4803e1a43e8001e080032901480c80be0801b4f060db081020800b5730ac2c80922f5ee80042082e6910001cc801208046df046e2080f0,
  0x46550001204e9d40028080079f035d6c800c7e282c002a080134f00123080320be7089000004802e08114c5003330802a08538e10001a480440b7e11f00000481903bc2a40248080d6d9000c34800a1577d00008082f28b0000a0805a0800c831c8e8c800448b814001201dd0000088908f0000a08007bb00335480321b43d800281038a80066081b80300054c80080800985002d64800a064578005008010510013d8800a08016af0247d480aa0800a6716ba708040be52700120026f10038408004190e1648805001e9b8006a12605400060fba48000808059db0060e8806c080005907f300803c0804be300b6a8800c08001a308005930087d100246cad3800220801e2b0015b48008057e54000c5cbde4007008003f103a704829a080003b043698828808afad1000048801aba823c0012087b4d9000040800607fa54003c080329f00262c80462e77300002,
  0x526a8003c08002c50249708016080025714696480120a5f60000e098284000602661800345f84d0000e0802b4f033814809408d674d00005480660800377013bc0801a0800359006af4801e247d9000223d3734001202c568003c080eee1000330811408007f70277f8802a0843f790001a481d4080064d0029dc8318080267b05ccc4833c02c9dc000209e2a0009608001b709408480125d82900034086538001e08451c700003c805c01f5d4009c083ab7700016480720801ddb025a38800a08007275d5e2c80143b62dc007e37ee60002a05927c001c052fa4004802d4ec002c0e3b4c002e05a2d0000808073f30040408022cc64d4010a0801fe1002de8811e080028700caec80f60b874000bc10cca80054080033b008f608016080229100e28c80500c889c00d6080030502b7b881820279440294080040900972481e6,
  0x800ac10afe60800c0811b81002988803040e9a800da0c92dc1000004806409dac5300000c805a564c18000e089ce7b00002c801008f5aa9000054804a08000530f9cf8802a080023b02eeec800a0d00800140062500004604038c0230080032b0141d483783011bc01b0081f0e70016f4803a0927bfd000030805a0aafa1300000c8014080040716a654802e01a178002001b5f8006603c4cc0058081f8ad0006cc804e70d340001e8032bc007a0ad750005e08000c123d5c4801a080064103a16080161287540012082f4050004b0800e0b0bcc00123788500034080009d020ad8808a0803571019b24801a08368630003a080220800a9300abb480d815d2e40066080009708004d5045ba1005008016f700140080763305c400fe081136b00215880788383d804ea08004810800565008afd00300d1f1c00722d34b0006210d59c006408002090c849c805c21853c0312,
  0x22cf80018091cdd100001880a2080102b0544d4803c0800ddb07e84c802c0800a93002b54801c08000b301e084800c0a065c00900620c400020800a7b0382c080120803a5b066f8c81900d54d402e41fca1404c0081c14b0003b480720800061431910804aaa77cc004e0801223017b60802208007f707d634804a040918005408349d3000160807813dfb0003a12b7cc00180800a3100204c801276ba080002d152bc001c022c74001e08001f308004cf013f51000608331c002a0595b00048178b0000380e6890003c0800175080032b00f239001602a7ec00681fc9ac004008004d500402c8066310830004408003f5131b78817295b0d4020c08007cf115b1c80ac08001f7885c9c84460800fb50b39688106080076d01d04c806c080089fb713d4809203e5a00036080154315cbfc801e080f1e7004cd8802a0859869000064802808005770742d480260802f7d000b088034,
  0xa26e0002e22b65400d4080838f0050248016080521b0005708072099414001e3700b0004288b714003208017330064888004080028301ab20889c08000e901602880780240580088193c980024080019902fbe080120800907d5f6fc801a023458002a144fec001c081f27700093c800c5957f4001808045f5040644801e080403101c008802408001f7080075700951100a8080026ba9ed20805008023c9001e4080180800c41053b70800c81c728002208000830ae0fc802408018f500144c804e080cef5000ab0800808009e34e3f40804832f6b00102821f2c005891158c0048083ce2700029480145698fc080a0dfe1001140801655001f48801009b5c8003c085ff390000f080140801169001e28801c041f1000060ef4b4007814f184000e0801a230eb8888016080009508000e301b3b50020081a13100140c801eab3590003a0800053080018d1e47f5000e08003a901d6c08064,
  0x84dd8000ba08006797f36cc8012082c5d5000128800add8e24000cb406cc00020801273000e1880281bfc4800b40800b510b3700802a0804e050004bc801e0800595dae290801e0a5f9c003808134290001cc804e093c580024206960001c0802507041598805c0e2690002808466f30001208012082598d0000fc8006444ab0006608003f101d0c4801204cc8000fc08033250009d8801226b71c00b41c74cc00b40800d8707437c801e0821b7b000378803608020110017f4801a082600f000838804808054a901b008805808bbef5000048807e08021dd0013d483500826af100083c83ee029a00000208109d5000bcc805a18c158007c494370004a0800d1f00272c802851c63c0092080300100413880880801b590a7c88803c5597400030080013d4638608054080080501c7888042021e7c001a68e90000240800f4f0696b88054250c70004e02afc4002a,
  0x813b95000ce48014080036d0080fc800467a424000e2c02a0002e13386c000e08028f700faa880a29723f4001208005ab027200802228fd94005008005d506927480160805aa10139b08062080e23d0006ac81560aa08000a603ddc40248080008302137481a2080071f03f12083f80800fa100af90800402ad3800420805f630148bc8050080ac3700083c80040800ae50f96cc8008080ac150002bc80120800d0108811880100800cb904ca288024080031d08aa208018080b885000d50804e4389b400bc0e07a4006c02e10c000a0801c19000cf080500a5018d000010800c5c21c8000a1960a40014080153d10014480460555f000b4080006d08002a50742990002080501b001154801608009f50055388050080091d0539c8807c080cb29009840814604662404ba0803a51015e4080a4415d3800160801c2b013fec802016d65c0088d223c4000c080a9fd0023dc80c208003df444f2080f0,
  0x8bf57900004880320800b5d012a648046503e6800147059800048080051b003430800c03b728005a08012af00130480940804f67000564801e0800097039e40800c0c6708002603beac0030080016116416480a20807211009c6880ea08006f1040e2c813002520c000e0800e951e6b98802808004ff1088e8807e730b9c00a2080003b0800071245b0901ce6bb614041a01da1800025f64440004081825f000dec800e8eda20001e08616b700002c8012074180005e3037440120080223105be54803c892d0400020b900800420800a49411f0480b26e1120003c080564b000798808c080254302165080d2080c9e30001b4802e080377500b01080380ac3a0000c5b0898000c084b83f0002f0805e0875ac000e0800407103d68805a08040f900bee48268c30e0400ce053d9801aa26dff400ca0800a67011430816e0389f4000208000df025f308082,
  0x8014b70056dc803808002a5694054801803cf94005208003df2d865880180800e5719aa488032035dac004808008e90058ac80906f8654005a328f4000124dfa4c014a080545300081881fe1511ec036c0800115080017f02b325022817875c00a851e504000a0857aeb000300801e084edbb0001bc80420800119014ac080120801e01002f64801e5696a000300800c1132c580800e01e0c400a608016a900f258802c0800445016840802e01fa0400a81af55c0018ab5a6c00200818afd000f5c804e514648003a08efdb500003c80300ee9d4001a081c8e900040080180802700070080022d08002cf02c791050a05328c006808219050002cc8060080ace1000adc80187b9a84002e0811b130003c080ae0a80b4004e0803fad01ee5882e497cf0000ac1951980014019e80004e080e68f002a04804208007f7642b60801020d6c00018024030003c,
  0x864a75000084802a08153e5000138806c0800e2f01aa30805c1215f800a013d2f80042261f9c004402ec1c00240812d870017e48018a7bc4c001008010e70022d4801a180000b080001f90a601008ebd2244005609fc71d0000088060560368077208023e30059c48008080015d080031d02ba8d005a080346d017d50807208a0c4b00002c802803f81c000657fb10000e0d5974003002132c00460855ae3000078803208005a709d8dc803c0801c81021304801c08001c9220aac80ea08000fb5759a0803c08930730000a8807a0808675006b7480c608009f506a9488010421188002a08001af0800265090aed000204c5b000460800c41005db4819816ce0c018e08005ad04bce880f40ad850036e0818aa300017c807610c6f8005a09d0d4003c100001dd01dfc80180805dc10007ec80c008b0a4004271d5b80008080c59f005b88801804b8680030080017f821248800c080079d02a7f0800a,
  0x8140650000c080aa0805cd1003af4802e02a7b00044080059f042f988048080b993005bb88078080069d0398c8804ecb4c640004380d6c0006080002906985880aa9ed7b400160800503007f08803c080dbad001c208032082f8a90000648090080650b002974803a07b348002a59562c003c0ac15dd00000c8014130f6c01545b77cc00121a4a6800305897880008086f46700012880160b17ec00726e023801080831d0f0001f881b808026c30039c8804208003df00ea5c802457090400340e71740008d175a4008a080085f00289080160800bdd018f9c815e080d4150016a880040808f5300522085121000029164c44801c08d20dd00003c8078080001d08000590994bd00121878f0004208049e100f71480300a83840096080217300ff6080a80800551004fb0800c0809e47007818801a080f7ff00091c80ac0805f4702306480020210f8007e1115a4006001d2fc0058,
  0x800da30cdec0803808008a500bab081f80342200006088ea4500002c80180801741252eec80542f8544000a080061f004098809808001f7cf4eb8802e08c5c0900003c804808002dd0303fc806e09e7e89000010800608023f308abbc80f00801acf01047480045d2d540012080dd39000d988036077eec00ae0803dc905b0b0807407bb78051c0cb9b000a008d2821000030802a080055135d6fc801e93e4600090080008903078080240806343006ac8808670936c00040802e390164c4800695fe6800020800cbb02deec8076dd2d880018080394d001d58802a0809413000e048024080099ba0779c800201e608001608006fb31161c801201b3180006094a0d900000c80840800a8121f53480fc080067f0e8aac800608000710800083203d91006818de200006080074f0598f4808e0801fe1102d68805a083bbfd0000b4805a080d94f0019508032080565d00058c80c6080092500c22082700800175057ec082c82ebbd00078,
  0x2339d8000a1d424c00120801c4b0131a08026081714f00030480ae0615280006407264005e0802ce9000570805c02f0480030083e371000058803414b4d0006c080098f00b7d8805608006df080079f0022050046021f6002fa080107b004ac482300843ebf0001f48364a5d344003e08005570587c8808225a544001e20b0980008080955700024880547b43d0004c380cb80078080b9030002888014080175d0011e08036462424001e08004fd0101d8801608054a900ec6480063bc04000020a5a6c001608001df0163b0800e3dbd04001808021c700fbb480480803b1100eecc802e46174800180800f17293f28805a08032c902af2480500587a40072d3ec1000360800209036454810620440800180485b8004a081e5b3000ed48012083da7500023081548694a80228080386f0020e8802a0ace2402c68b95b8005405d3500028,
  0x8018b901b978801a080049d090c04800a23c0d0002c540c98003a0801a11035ff483f0d8ccb4002c08016390372ac805808029e3035ed4803203620800281e5448000206aa5c002208051a300624080cc0800dab4da6788048203e6801e809246800a65b1b8c00020800e5704bf28805e04317c001408101ed003a24809608036bb017d38803c08003ad01055080040748c8002a08181a900021c802ab1c3c0010e08072d700561c8002080c20001e080023b080036d0152bd00302a091c001208021490013608078047ef0004e08020a100120480ba0803e810301a080b8a446f0037409590800240800c2f003640801001e12000240820f83000078801e1e819c005a08005abde019880d208013670040ec83c004e2dc0044089bfef00004c808808016550057fc80263d26e0000c083482500018880220800dbd00d11c80ae0963df5000018803808064750067a88090,
  0x5464c002e08002956b6e08800e080cec900028c8042a0dbd8004803ecf800d892681800401348c80002080062f0027048058080233301f3a4801e17f8c80650815528004008296a7000558802401c290000e083c58f00023c802a080215f007b40818c080149f001388805801d298004a0800137080044903337d004c087894900009c80184c911c005c14ac8c00720816e41001280800a080134f012234805a08001bb080025f0088990032080061700f124802e080909d000678801208002f9027c9c801a080b4490009208022080044f1a856c8074080019910696c80fa08000e90b3e8082cc2accf800120b0a1c00060800955446138801675c1140030026d0c004a0808ad70041d8822c080074f0104408006636abc008c09bb6c000a08141370001c8808c76e310002e3479ac0302084bcd1000050803608007bb1577fc80720802a6d005ec080480ce270002a082386d000a348052,
  0x8046df00049c8018082bd7d00013c8012149bc0006c08007bb8c4268805a08006a10e072c81f2350a1000a20821923000a3c80160800b2d03d320800c080017f015e588006080059900693c8048081b8db00171c8050081f3eb0001fc813e36ecf0000402ddc800cc08006a385afd0800608002956d54a4800809545d3000034802a0800d69009400802e0804d1b0149c4805a0800407198b108026cbbaa4002e085b0b50001c8800e080649f017504800c0812dcd00062c80d03bf5bc010408ff74001008075eb000c3c803855ebb40066080afd500637081ea08028bd027e4c808a0bc778059408000fb0f8100802a08097b7005a3c8020222f4c0024bbbc7400469f5838003e08002ef080036d008c3d0040081d21900018c8014a668bc00421800007483f50800c080475d00149880100802e7f000888800c0772e0000ec85c8400780800aab0e368c806a08007cf9f3e408048069b10005c080215b003fc8805a,
  0x800119056640803808002870800551009cb1000a026c7c000c21e97c001e0800f5b00b4788062080024b23c09c804808e2d2700001480cc02ee9401265c1910003c5acde8007c04e9c0004808000b518def080440ee46800be0800c6d1a048481500ae5040078080263f039b0480360808c7b00147080560892c2700001c8004080008b04c26c808087f35c00660275f003340800eb700325881a6d00c04002e03a0200002a67dc40048025f24005a148d38000a098d10b00000c804a020dd0006a02a78c003c10a79c00543450840282080930100061881b00659880006071ae400380b630c00300800ceb11a214800653f9b0001e08001a344feac804208136e5001cd080fa080015163f0e4808c159a5402260806bdb01fd2882b80a6ba8001206b2a400140802e93001de4805a0801e4d000c3880240801df5001ee08006,
  0x272c78001008000a32346a8802c080cfef0046d080100be890000c0804f2d002058801e4b44ac004801b5dc0030d6d4cc009801a38c009602a7d00058353d6001ac5f6708012c0800d5501e970818c082a19100042880540526300070080004307689082300808c39000af082980804d6b033000804a0801f9d001804804008038c5000804801e08001070aad908006214c8c0006080015d080023902b2a9004408003c7364130803404ebb800740808d79012d408016093ff7f00000c807e0800407006048802c0802a2f0181c080480815151000770804c080084153de2883500424b8000608eab400186715f4007e08092c30003408058d6b5d0001a081056b002d7c800a08004eb002d48805a18c60c003695a318028a784b4403dc0eaf9c0032031df800406e4d98000808001cd080028d008b590030123748003473f0200078c924f00078,
  0x8046a9017250800c6c3d980008073438008e80625c00060809575001bc0801a0800d0f01853c8022080013700bf88800e08004b12b1cfc806a08bf4a9000018807e0802c7706edcc8008087a1b900002c80520801d710018a880a4506420000c0882733000028806408000a309678080d40800a7b005eb8813608030370004a48134080227503064c825c8d4dc402720339c8000a082354f0000b4802a055200001e08031f700840c808c0800101016c3480660774e0008808001e76dfbf08002080521f00055c800c080064d02cb948012080f3c1000df0800a0c888c001a9a7be8000a080274d000d8c805008062d50005548016080017f82750880720c4a4c00b408bbfc03aa0800b15005a688024b94c8000c00800119015e00801e4ab47400d6081824d0015d88344065b30002808012d1001a408026080735b0002ec802485cafc01a294efd8001e0acb3c0026080010d139a20800c,
  0x8001617c2cc0803c69ac080018224808000e08051970037e480180818daf00014c801c088b6c0026080c7c10063b8800413b8400002052d6c00d0032d3c00320804bbf003118808a316ab40016080015d020cb8826c24722001f038e74000181f27b0002025dab000940800fef00703880441f6120037e08012b90010b4827a080007135de70801e09cbd6f00000c800e0801619000fe880160800623154ca480240803161008f3480025761a0001c8c17980014080430f002f80801e08000e9028fb480040801609000f9c801408a4d5900003480180ad45c00d608038b70393d8801298e464000204a2d0001c31a17800b408005c9003b10801857894000f8208f300262080024b08005a700cfb5018809c567300001c81080803aa9000b3c802408001b12663d482c408004c105209c81ecccfb5c005e06c0780066841fd400907713b40006,
  0x2b1cc001208003cb01016080340800959038bc88060104988001257efac001e0c8808000e91daa4000a5a03a80078c17658000608003d12e83b480141926dc001046dde40042080565f009f608020094cb91000020804267570c04140803923000454825e0806f8f0009688250073cf8006cdbfcc000c2080467f00043c801e0800fd31ef400800a080b8eb000edc80b008817fd00007480160a99200036aded3400300bcab4003c03b724000608009ad15a6508054076608001a020564000608081190108c8807e08099d700a514804805f52400462cf250000608023dd0591fc8024d5cfcc0086095030020e080044f00d56c8326080008b0800095aae2b90490080038f00ac68800e1e4694000c8b63f4001e08000a304f20880360315bc00281d6e2c003c08022db00fd2c8086080a7d70015388010080df55001a28800c,
  0x4fddc001e095be000480802e39006f30801a0802b4f029284801c081771100009c84d009b70cf00001480d0455d54029408090df0091748024081814f000114801a02968000900358a000041d4ca800d408006ad03d310802208016cf000c9c80444088240076c28d28002c08bbff70000208018082535700007080188f6b400082080011502aec4801208031910819488002080993b0041a48082c95970002a036ad4002c080357b0855dc802208004930550e080300800d13368940808404fbd800d20800bdd002154808a08002cf020d008068283990006008002f9481cf0800c080296f0009b88034081268b00141080440652d800240804f85022360805e080125f0021cc80d4083e75f00005c8196100003db9343081d69d0abc009a0801ff300939080b00801ec500965083048392c8003c0800d2d007290802609004c001878089c009a0805f110008a08056b0032c0078,
  0x2711c00720809af30002b082100800e170360b083c001e230004608010b1459e94800e0804ded0062d8800a08008bf0760748018080aaef0006fc8002080013907d6e0804018dc2000a808000e5080012503ff9102ccae53d8000a1cd1fc001e080120d4ace388006080eec1002b14801408004fd069ca48064080004903b37c8086079c60000621722c00642a8cc40060070fbc001208001cf0db138809c080078d0bf730829a08001cd00a2e482fc082ee6700010c801801a7a400480813e770002e4800c08010850229f48010080036d011bec80020801eef0009388012634f54002e080074b07c518808a08098a70009cc84100820c7d00038c803ab32c20005c0802eeb0011d88030080085f0058e8800a080092f0e76e4800e900068006408007cf2597d08042080564d014604800208002330f1138802e07f1f40002623338003c080043f9e7230804808002770267e0801608025190012248038072b3c0034,
  0x3d05e0005a01b6d400a0327ef400a40802065025204809c08002a100862483a0080184000c01b8dc00e608a62d100002880580801e13032e688066080d4e70003fc80c00800a610347ac803e08016f7012d10802e03116400023d1630002e080f89f000f8480200872c43000104804008005510a9fd4801a08012df0ce0e0817208006836a962c801e0800175056b8080440d14580006080044f181ef4800608021af00212080d21fecbc02ca15b368003a03ed24001408085db0020a4804c0801db3000f5480aa08101810053e080cc774ba8044a31dd64001601fcc8002402a78000140800f070029d8802e0abf3c0012080141b00238880081da7b80034080062b020220802a0c372c00680800ef9558a6c81187c101c000c08001912a40a480120866a09000030800c0800161284ad88008ce52380010352db80024080041b012840808408034970015d88092,
  0x80580d001888800a060b94001e026598002c33eb70002808002d7058c20804a085afe3000034804608aada90000c080c008036af00ec4082162a1974015c0472ec039808fd27100002c800a3c00a80020081d86d000c98801808117f7000cb88004080036d007f20805c64c9d80036080346300073480540808f45003a5480d22c459000b21df48400aa0800bcb5b50b8808e0805903029ebc800880b81c00460551400152080294700061c80700801bd90d6efc80a808000ad066ec4802a0800a9f12fe5880300801529011808801a39859c027432ae6401fa033088003c08228c50000d0800601c07c0078082bfa90000a4803c081abc3000454801e0821fe9000080805808017e10b721080fc080582b000d38804209f894000c01d454002408bdac005a08001a3069cc0814401ad4800ec8f09600066d70f8c000c080085f1063ac80480832f9f00032c8006,
  0x5d5dc003c8c244c0014ca5efc023e0801fe1001c5080c005cfd000080803b1103fc80806a08036590019ec800e08007730e3330805a0819e7d000094804c34a58c00540587ac03ce08429ef000200800c08011d111fc488054080432500cc40802a080051b049f34802208628e10001c8804eaf2aa4012008000f1018d44800e0c4750007e0bcb9c0070080dcb5000534800204e1f0009049f4f0000c080afab003d18803c080052f0bebe080280f2fd0006808000c10ead00801e08004cf08902c80400802ce305dbf480c208006d3003140834612521400480386c400489cc8ac004208016db007530802650cd7c003636ccb801e64c4264018012a1a4001608008a5100b60810a0805f5d0009c480fa081a8d9000bb8804e08220c300014480720227e8002a0801f0d005ae4800e055e68000608041e70004dc80040803341001f1480060800d8d6d2a988038,
  0x815ddf001d58819a2f5d44013001bffc013808004c7494e2c812c08004490059c4802c0ef23c004e081ebc9000d1880d0b7bf88029c089a1000180d7d4000520887815000054804a08001c908001cd028f59005a080052fd825b4804008013af000dbc803209c7100030028690000c039188005808002f50070f8801208059e90006b4807408fcd0700001c801e0804dcf01df00803a02c3ac023001ad040070265b6c004408021fb000a54800c08003052d30ec80460800151067320806e0819df30015348010254e14008c080128f004574802235f8f800783056e8003c080005308000975225a101e808019fd00b57083342c23980062350ffc00120804c4b02ac4080a012ea00002008000ef01c340800408000df08001e70767e90030062418001a0800e1707c1bc805208008f9062e80809821edb000d8055520009026308002560f6c84004e08034bb0004988006,
  0x84f525000090802c0af5d4700000880160801a2d0017f4800619a460002a080161900329480b008016d91ffad4810642a860018808007790096708030080089f001bd08372040804007801e9dc003453b11c005a080fc29002e8080120a0f1c100000c80120872d91000078801806e058009c081542b001590814a0807ba9000384809003111c00360800029080002f34ecf1009808000610800133ab568100780803c0d027470805204ac3400b60803c4306868080cc0845180048109708001e081b775000a3c8040080082700276c800e02d980005a24e45c006a08005c9849618801e111564003c0876e400121516e000260801c2d132acc80400816f370021b4807e56db28006608000710800469020a0d004807a2bc00181d796c004a04a8e800c4725a90001808002a5073980800802ff30009608012970021348004027d7400183ab06c00600802b970bae34805a,
  0x8015370831e8814a080010f08001c900e5cd0010080130d001974806e0805dfd00f998803c0800805007c30801c080477d0004c880840807c49000b70804208022b70254f481f81e25a40206080c4330013d0806a02a2f40048083d7e700003c804e0806e81008d30802a5fe074000e080079f75c680802208cf76700002480362697300038080351d002ae0807e08000c7040f6480220814c230013208024080027760bce88126039da400382982c4013e02356001fc08015b500a0c88036080a53500b28c801e080004708000951a160100381de610001e087f33d0000dc8016080748d00031880b608007f707c42c801820363c002e0800083027c3080322f78b401e6080003b17ed008450077320007e0827ba70008d48036080a1b7000548804c0801f97002b20800c0808131000dc88030083022700007880360828ed900051c80080802c9f001d5c802e08008cb263f10802008001990309d0805e0827ded0005ac8012080bd6b0005d0800608e427b00006c805a,
  0xec7e8009a0204b40012205a70002a08181990002ac801e0800fb500fba0816208001b73d4cdc830e080006d09e0c0808e0801241000eac808c0201ec0028080076108700c807e08024cd0039c0800e080063d39fb9c834e657b78002807edf8003e080582d0015f480344640ac004406331c0070022f8c008c08052ff00a5c480349f726c0042080010108002ab0367690008080c72d001508801e080be7f000fac802e080103932b440802c080fb17000628804824f608001ca2d260006e08336230002a4825c0801087017a548258080010108003fb012e7d0008080092f001b44807c0800a7b075b7c80141567e4002e080010d034e90803055bb70005c02cc6801ae080009d08000d39381cd003e080059f0682a08028237150002608050e3015e14801c089059b000024804213a1d801ee0807f87001e348066080227f026020807201b4e40012534ab8002e08014590edbdc802a78322800f8,
  0x84f07300017c82da1f9cf8002a0800dc9011c04800c080040f158bbc80240802ff9071c648072080016100c9c0800608002f52a3dd483b69126e800ac0800955acd7f0800c08eb4450000188026040acc0006049d80003608004c103df84801c1c45bc002cc7651c00361bdeb80010cf6e88003208097c3008a948006,
]

theorem S0 : RSFrame.seg 52999615000000 52999615997834 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400001051004400545551450011551455415451551551545451455555451451411451551451401551411515451455455441555551440054455415551455411415455451450451455151551555455455455551451451451454451555551450450551555451455451451555555455451451451551455154551451455451551551045455451155451551554451451451551455451455551541415455555551445555451415551545551455555151451555455551451555555555551555555555555551555551555555555555555555555555555555555555515555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999614991808 0x0 D0 7516 = true := by decide +kernel

theorem F : RSFrame.finOK 52999615000000 52999616000000 52999615997834 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400001051004400545551450011551455415451551551545451455555451451411451551451401551411515451455455441555551440054455415551455411415455451450451455151551555455455455551451451451454451555551450450551555451455451451555555455451451451551455154551451455451551551045455451155451551554451451451551455451455551541415455555551445555451415551545551455555151451555455551451555555555551555555555555551555551555555555555555555555555555555555555515555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999615 * 1000000 ≤ n → n < 52999616 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999615000000 52999614991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999615 <= b) (hhi : b < 52999616) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999615 52999616 RSData.cov b hb hlo hhi
