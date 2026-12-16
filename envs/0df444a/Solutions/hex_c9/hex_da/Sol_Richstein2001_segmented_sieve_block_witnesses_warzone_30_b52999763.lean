-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999763
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:51:55.597153+00:00
-- url     : https://prove2.me/submissions/5b99be14-5a72-494c-b84f-340a30ba823c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999763. Every even n in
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
  0x2bd7cc003c8e5414022a0800905089a708274024e28001e199fec001408d8ec009a04a4900038057f80001c08215530003d88024080009d063300801e0a4d8d300000c80080951ca500001c804c080528100d35c8078045bf4008c0d03e400100805dfd0129cc803808002950703dc800c02dfc400300800c9d005474804008003b3009b34800e08aef0010e0d9d5c000c05314c00520800029197fb8803e087495300002c82bc77d54c0038080280d0022c480823ff9300228040da00206086ce330001f480280800aab00506480909dd73c00180208bc007a01dec00012080094f003d9480600800305545fd4802e080050b29f400801802e5f0000e080010113aa5c80040b73e400500800f6707fc94801e0801fe1001490803c0803c89010f48803a0800199036eac800e080beb5000638804e0800029304744804c9798b400320806b230005b0955c,
  0x5d35c00840801f4b0cdfb4814a08001070505a081b05b744000ee0800dd30042cc80260810f690012688024109610002423bb08002248d16400180801c2d17b23c8018080563f00c84c803222b88000c008709f1000100807c080014b08006fd015499000c080b2a90011d0804a0800b230025ac818c080010d00ee8480be080112d009a388216080dc3f0003cc803c0841a0d0000e4806e66e91800762e59cc00560817ce7001370816e8632940178c252cc0084080010702265c80c60bc070000808001cf009140801e08325ab0000ec80a208016151084c0806401df88003e080793f000934801e080020b00bfc0802e0230340002861e60001c0809bdd00a9c8801e7c7b2c00b6064a00001e0800b15032e24804808004eb73ea5480ca3800003ade46081340fab98012a080b6b3002904800e080248505dd48800a08e7ac0032080011505e930807e0abd9c00a008604ab000294806c,
  0xff4f4005a08020c302f61880220806d2b00a4f4802cbcc0240052b39cb800c208001c901146480b40756dc02440800de7006834805a080099b546750807a08029a701a504802a08001850b7988802a493684003c08001cf0394348022080035900652880660800af105dda48066080010d299b808026d7bb9400120820e190000d080340800dab0036d8801801e6a800420801391020a6c8068084a7850001b4802808015250355bc80b001ee74002a0806439007be0802414b67802440816c9900057080c02384d000a402259803ca0b2d4c003624c2e80068080130d002408804c080008908202080900803703033c0080061831ec005408889a900006c806e41443000480cda60004c20041800140805a13014aa080b207431c000e021e20000c0a19380024b24e40004605247c003e754b88000a0812eed000594802008082f10006d48054,
  0x36e94002003e95c00064d4e0000820803b810007bc801808000f10388d48006479dc0004e0982d7d0000248032829fc0001608001c154584480300801105002214802a0804e8b0005a08054a62f7800308f350800020809d3d0017bc837e080006503542881440802033007070816e5638c400280473940144080980500048c803c1a9034002084e8cc0012080011925f240800a0800d69006f9c80665e6860003c524988005a080e6e90003548042032190000e08602f90000a480040801b9d00261c80180b55b40026889cd000349470e8001e0800241015f6c80061e0f6000788a7170000c049ae80008286d180040080370705ec9880140800c41006da080be02fb8c032a03e250007e080064726a66c8002080010d050870800a0800301015edc800e4c516000044534c8002a074cac006c68dbf400b0,
  0x8001c1144a7080300bc2100052080014b027d2c806003b13c02c4031404007e08082df001d58801e0829ac100008480320a3c88004e43d9bc000c51ec84007e0800e87006478801e04027c0090080adff004d84804c04d634001203f0000060245ac0000808004a30046d08030035a70008a7e21dc003c080074b21165480180d5dc4001008029d50192b4802027afc4004e06c84801a4032d1001180828261000060801463dd38004082bee800020807115000cec807808061e101ad348180c7fc4c000cb0d31c008208000a34a74c880140800047080035b0d4441000408038dd005868803c478d40005a08009ad33674480b008002ab6dff24822e08000c51cc0908022080050b07bbac80260803b890094c0800408013d900148880f0080469d00436881be08005a76c62a4819e080f5950007a0803a687f0c001e0bb7d000380805c4700f380809a,
  0xdcc800012044cac00060830a2b0002108030081f4150001b0805005db50008408778c90000f8801c088800d000030800609e274001e08bc39b0000a8800e0802c81000674801c085fdd70001a48012036db0002a0800a4903aee48032082736b000c588036ce539400ee04b57000f602b02c005a08542230000308068080457d021fe081a2080005904815c81ce1faa00014606631c011803f5c40038080078d09107c801008004d50454d4800e2a2de8001c0293a00032461e8400b20800e9b1f1e68802c080087100c8c0801c031c38008c080dcd5000710801c150a68001e08019990f3f0c806e0801505007120807c0b3d780080080076d049df880b402c5c0001c080127d32c148815e021674001804ea64002808001f327462c800e0830e89000470814a0817fad001c7c80a011256c0204bad20c015c0800b6f02913c80449321640072,
  0x8000950960fc80500800eef044b34800ca6e7e4003602a54800288323f800303a80a800b0d47548004808006470d9648803a0802c410015fc80ea080277f007e30838003c290004801f040003008001c1a4c42082d6080010701fe4481ae02e1880006080b53f000fb4800c08009230248348008253b04002208053ef011be0803203acc4006a01b6480018080175d091f98800e13e2a400dc42900c0006080062f5fd25880241e98d000a40802a5f0005a880062a5d8c006608007090070108012080649f002abc805e07b7b000800d0270006a08003a10046ec809808009f5006a048228117a9400b44ec13400ba087ed03000020837e0ee8d4008abf3e70000c0814ee5001d68801608005a713fee4802402187c006208001a50800599012ec10010bb22a00012080541300225c80b012aff4002808558ef00009c801e01d4900048,
  0x1776c00026080081500244c80e4080006d135c04807808b13c0048080036d02bdec8024400c3c0006625a7800247140d000541e3aa8005e095bbc002a14ea880020080166d0041f8803a08040a90017ac800c080135d001fbc801208000d3073de8804a0bdbc0700000480226f02d000d208884e3000024805c080c3ad00080c812008002e3442f548060133d9c001c08003ad018714802a08017d526d228801208005ab01d82c8098dadafc002203c450005a0800fd3054f54804801ad24000c10000c704d3c48020090d1dd00001c80963c1118009008011a702a42880ac3daa90017608015430c03bc818a06237000c808010af0100c0805e01af4c024006acbc00023f3400000a5f1324009608001b10092408002026a4c00520800fd9009d6880240d6650000e12589c00c4084129100003c80120dc248008c01cc30000a,
  0x8179fb001538804208008e1002f6c8090080894001c0800515d48d4c806c077664006c022b0c000608021c11366208054080003d337218801e0800f291d3f7c803808003ad004ff481ae021c30003008002bd006ab082dc080024107bdf8800603384c000c01b924003c080026b1ab1dc80aa1a652800100801d7d15487883860800d8b012764802a08002f953370880c40233a00006c3e004009e20b388000a08000bf04890c80020801471006700805a08007c3001d2c8004080008309435c800e9806080010076c08003802132800420856beb00026c800c0800e4b07087c8012080022d080045500de0900301e1738004c081571900012080b00800ce3002a808030080fc6d0003a0807c08003b9004098803c080037161eb7080300800065071d9080200312100058100003b064e6080980800a21009950807608183b30000b481da04569001680806187022d408392080aa7100542c8024112d5c000a,
  0x1285440026080b0bf0001b8804625bffc0020082141f00010c802e0800a570969908068080074f008cc080ee4dccf400802ef40c00a2080049302c56082202e9f200030100001d2d030080500800355010ee0804c08052db00040880540800685abcba080561e083c0330086492500010c81960345a8002c664910000685d66c0016314f88002408004e1ca6f50801a39a4ec001804897400042cc2a40006080810d001488801808187ed0002b88078080038f01d29880065d4fec0150090f540024300000395991c802a0800115024ff080140803127065a888060080044f05fcd8804c0881701000090823a34c044003601f23000aa64c50402820803aeb0443688078080c457000de88058081467b00121880aa606b8c009c028bd4004608002d7009e408008743750008208001af0a7d84800c08205ed0000e4801e0815d73000228802c3698000024,
  0x24c3c000e080164501e1588006964594004294af18002e0812fc100012c802c14c14400280902d9900002480261d4a58003044e378005401ed30003008000e3030730801c8ecd58002608319e10000748042079a48000a2bda3c00380800bcf014c6c804e15ec38004c628f5000720e6c64000e0801459009df080523998940090080070901b624804a6ab35800e801cd580108336ac8000208000c103b18c807003d2240050084b03b00028c82440800989012a8c80420801039009bb883180800029080017509ee090014080033b0730f080120800eed0033d48016080006508000c5024901000808436a900011080720801c99033f74800a0804c15029118804e03f2dc0080080458f000784800c08000df1ea47480ac0827f3b0000fc81dc0803821000754814208006230220b080500800b992369f0801c45bdd8004a0544b4001008012d1047e44807a4c98700016,
  0x803e5700275480082b055c000a576b880032221924003404535400120803cf1041b68802c0ff6200028080092b015b10802ccfbd08003c08027c5003b00800403b4a8006c0804531004920804492a148000a08021b5028ddc80143f8b9c00528f14980050080068344e55882f81000035080004f2a217901d4080025f08002bd00a98100fca843c80228a34a1801b6db93cc00c80800557445354803c9d3e4c00180800bf5021074800a33468000080953511000010802a080036d03211c800408001150ef82c8006097f38000e08023ef03008c80060f39a0004c2ea9280018049f380012080025700933c805c083e3d10000a480120d5748003c080357b00272080f624c6ac0036082411f000958801602bc44001a08025ab00efd880b4080028303688080e84fdd90023008016f91672108250080022d0410d081f4043a18004008070c7000948805a,
  0xa28ac012e13441001500803cbf018fb08130080552b009c30803014bbf00006080022d00ab0c801a02455000eab8317400280952cd500000c800208003fb04b488801c01c5f00006083bc3300027c809c1a034c00120801e890b53688014b001e00018aa845000a008049970070b0801408004d5011cf8800a08006411a0b2c815008008533c591c804802ca24004406148400105a6d2c0086260050000a17a8c40060080004f0a15148032025a9808100800a490021388028080008905257880204f0cb8000408002f90ef3a080123e859c000608000430800061151c5100180801a7d001200803208b60b1000094802e080937300054080020804e79000514800a74a2e8003202c09c00700801c3300197480061779180002082ccbf00094c80820962d0000208006074ed514801c021624001206bf100020037190001208200b30000748040,
  0x8003f515adc880100800493088c988044080010708001e713a3b1001e080b1f5000214804c080022d49c05c800e073ea000281acfd0007808000c7898260803c093bf7700001880aa1462540040072edc003201d7d000120e0e840046c65e800008212db0008440c9280016081012f000e34805c5f2174004608044bf0006788072561fb4011c08020ef07421c82560801871002df080a80f73e00056d9e76c001e082d6a7000088807e116b4c005208000e901e048808ac2130c00ae084b64d000048803008032c902c0e8803208011a500145481000800d21005934815e069d18005a0800cbb01148c8070b4684c001e08008270968e8803209239c0036595708000a0802ff900842480120c5a90003020e7700018080007f23c70080740800e710012e880b862da08021203660400600802831000dac810e0802d9d02dfc880480807a690004188226,
  0x800c413b2cec80600e600403f026f4fc00305e5f9c006c08036e902cc648002080018d049b1080d0080f4bd000c90800608001c93e23748042125ac00020399700000c4acdc80004080137b0698a080320fc2bc00060802f1102b6d080240800065080022303635900a0023f280026025064005454c6ec00781f31a400b2080098f71f160807a0802c41009ea4801e0814f950003d08006070844003c080f08f00541c84aa0b4ec800fa038afc000201a660002208054a9026a6c80b0d8451c007c0820ee700036c80a41d7b2c0052d18848000696dc140008148a44001808120df00038c80662a1900000a080004705223c801a08017bf00c2d8803002b828000a0817e7f0024b4800c0898a7300003c80620802333002e7880b80feb38010408cdb1700007084fc080763d0125b880020887f1100006480160802eb1006a98804e08005fb002b5c813a,
  0x80035b3acaa080360800059cb06348158c01b5c01f808014e707661c800a080002f0800101108781000238c9d4005e08153e50000c080ec085f54f0001e8818c02c6f00210091270002e08013df006fe480142869940004cd506c002408003f509486c804e080019900eac0806608015c10e42348078047754001410085c00280800bcb02148c8042080118d2abd18803c0800035080009d252511000e08013270081d48022080136900ab30808403ed78008c081c69d001bd080ac0ead680104074bf00034080058f02a948801408001b1011660800408012c1007ae8804216da0c003010eeac001a09e680000401b4380098151348000a08016192476d4809c0817375000e4c801e08001c100a140800c6974e800087d2418000a079af4005401e53400ba323ef802fc0ad45000640800a850478f880380803d03010b0880220fef6400440801b230483ec8010,
  0x800e710021a4800a0803b2300c69080920ad6d400060800265257560804803d850001237558c00180801afb03010c8012019e98001012fc18000e0801eef002bb48030437bb400b496394400400800dfd00186c805a0b68e00230080c665004b80806c08001a3060e08804809de5801260800059080033503d3e500840f09ec03160f70080020524ee800941c377000fc08154510022f8803816eff800642bbc000024098fb800321b653c0028080e4550002ac806808037a300079c800a0860a000366bf87400060c4728001808087a10001f8802608000f105846c801802d20c01e40e243400d4109dd4002808115eb003cb48072080d23b0082688044a0f510001c080035503ce888096080023b0209f480a802b464004a0ee268000c08025730b2c1080cc08032f30432c880700801cf300b29880322097ac00fa,
  0x39b7c009c0800d5507ed748176babaa00726c8b2740024d076cc002a0808d3700161880760223bc003202e47800040c0de000060823df50007448054080630d00afec807807f68c002c0800f4f05b65480220820221001560800840fd30001c0fe838000604ba44001e080002b08a0f08030057f90000601aa8400140863d40018080732b0007c4803022252c0022080051702536880ae080071f00276c803e084622500005080d208e5fdb000064813e100006b3beff0800c0d42d800fa081f8ad0000b480d203b880009027252004200801d6300366081620802ce3000dec802408021f5000d5c800e01dbb80004082d56b000bd0801a31165c001e080001d0800047183681002803be50000e08137510000ec804007574400661c4e98000822c9d800a6080cbb9001344801a080f0bf00042880c6080052f01c6dc801049d7240014,
  0xd68840020080021d050524809a166ab80126080186709b28c81ec08004fd003ce48488087c06900011c803606bb7800160804855000fb480260802beb0017b08018042520000a082e4170001748002080094d016a7880769600fc0050a98b3c001002ba4c002c1155c4006a080532300a17080924d7374001c112b9c00620865ab900005080288c49c0001408005c9274c288058053a18004206407400747f2574012a080153d00c9a880ec0664300118082ab3500006081200802f75003f6085c008011c3011e6080460881340024200000584aa04800808000ef0800125011af5001e0ea1400010080019102dde08008080486d00c5b080122e8ed4006444f7b4000c02d3cc000211c878001e26ae8400d208005e79ccb4880180e858800040890cb900009080600803cb50006f0801e72f30c009608001990db348802c080121d010cd08016,
  0x1a4ec000405496c0072028d88011a087caf500005480c2080015b02a7f080060819bc005a080110500ca10804e08057070044e4800c0eb54c0024080092518bf3c80b808292c3000324803608024050042d880026f99ec016008001b7037b84808c0299fc00c4080083f0043ec803813535c0198082ef402082ee4440120356a2401da651db0000608003050e048480aa08cbba5000050801c0800ab50585a88060080c5fb000f48800e080033b0255dc80280801fe1000a2c80147c3b8c002e0801253017f888038092978014808000590347b88020080015104b9388030080392302d7488006081040b000a3480dc04f19402ac0801ff303b814800629f4600008080013700f3d0802492a938003c0800029080013da38791004008004c7009b10803208004cf0b5424803a08002570778f8800e0800071045b84803c04a834005a08348e90008b0802408014cb011dc8803008009a306fa2880d6,
  0xc98d64004608e8bd1000048839c03da7000d808009eb5ecf80805405d5b800140ca1b0004e080038b010874800a04ec000014069fc800a8af031800ac080103d102ed08008080a31f000560800c08439c10001b880180800cb303254880940804ea1000b10801208000710800115084bad023408004cd32ce8c814008001fd21d7e4803608015910019a88018080069d016858803402af6000560807d9f000ab48034080cf400e62b4cc0006c093e7c70000288066080010f08001c902d83d002a2b6fa800040800bdd0252c080540804e4f0003d880203a5178001e0800e7d015cf4803608075d100bd70802229f304006c0814651000c6c800808000ef0400348138080077927487c826e080160f0e5728800cd81020004408024a1000ef880ac6a524000601b8a00015c11a0480216210924004e0800095080011901ba81002c08d35dd00003880300f04e800160801c99018abc800e1278800006,
  0x56004c001a416600001e5c765c006c88609c005208000a719cf3880920bb97c00dc02f79c018e080033703cc10800a0801d3f007af4801a16bfc801d465576001561713f4025c08042890064bc804a080050300c658802a082895d0006c4800a451200001208014990012e4803e0800fd1002aa0805808001f3c22c508020080be8d000dd0802203a9ec001e07e87000d4080015d01bd28807cac02f00060732b70037a080037706b224804608005272ecc5080800801d69002b30805443b0f8002808018d9002388800808006c5025738801c0b187000b6dbe3a4011a57a37000e40800c77008b8880460347c4008a080d5c700037880a402de800010080013d08006f7018721003608006ad32eb0c80120802ac5003750808a080348b006f3c800201db28000408041f30007b0804a08000b308000d30a5c8d008208008e98c29c880900806ddb00b98880ec02c7a00096,
  0xaa75b900000c80c2c8d7c000a60b5e0c00e00803109003b5c80420236b0006a12bb140504080dd5300411c82580801391004c7480a408009850f2b4c80160888a5d0000f0808c65736800700804f7b0054488002083c22f0000d48024080ae71002a1c801808006499e7ac4804e080021d0ec560803408009ef086e68806808312b9000068803c080b5ff00a750803c080360702f6d8802808000ad015768801a03358c000401d634000e0825ebf0004d0801e5d904c000a08000bf5af48080300801c270014a08032896ee40016080107b014df0807808037f70017a0804408054550015b8801e08044c900094c80706bcd9c0362031558008e08000ef02bc8c800e080df09005b00804c080030102488882820805db90002dc808c0800d8b004a8c804e0800c6d00aeb0808e0800f0701356c80c08e78a400080800f0d05a554800c08172d50001ac801e025010019808428db000080802808004450038108024111ca8005a,
  0x9af48b00000c80140802a55002c54804008031db02f34c8006080240b0379f88072908bbc002036a844001e0800af3033748803a08d9357000054819a081755d000ef080160804ab100030c8020080e46d0015ec80240802c0f005a4480c091a6a4002208045d900af088060080016fd1bc0880300806c05001578801a0800e5d3694fc805402507c000a2c9418004208006cd1a4cfc8062080006d27994083a00801d7d02fd0081c2085a4a30000b48156080bd61004890802408018ad00a00880020800bf500ae748066c91078001c08139690007808062080457d003b8c802adc679800523b8854006e080094321b738807e20d4b40034080006d08005650621250002083bc0b000080803c081a77d000148803492af600090080059f06d68080320894e730000a480060800a6103fd708036080072700c764800c0ee71400a008004bd0048e480020a19bbf000008804e080048b004c04807208029a1003b98800a0935505000024801a0809b8d000280805e,
  0x80ac930018b4801808023350d7bd4803c1b38f4007806a2240038b1374c0022846288003c080017b2e53c080d2080067f221b148014335ccc0052022b90001a08081b300242c801c08168ef0001bc807e084e49d00013880620ba6dbd000004825608002d76b19a8805c08064f70013c0804c08010e700df3881c401fea003600800d87026ea0800408001cd009fa8801848dcc8005682727c0010080103f0018cc801e15f4e000143605c800460986eed00000c8026080042500646080840da218007e03b8940004080ec290001d48026079b98003a08005ad05c634806c080563900798c8066080003d8e3230801e084edbb00003c8122019e1000120811cf900249480ac110cc400cc08cfc41000054809616407000062120dc01520801733029fc080b80803db50047d0825808006a3277f208312026454002408000e50800239039da5006e08003773a4d088024bf9c300022,
  0x80224f003610800c082bcfd000098802a080096b01aad4804e204418001242386c002801f7ac003c06d4ac000e08008f5004960807c081f18d001938805408018b91788c0803839f43000ac08013071713a88084119df000780801b2f000d80804e08134ef000b7c803608003a1ad0c58806008027d1002508805c0800df302500080840530f8005a08001cd07ae348672080170f053ba080ba08019b100123480282000005c22ee4800eacd6800004080685d00f0a88020032708003c080018508001c902a1c1006c962168001e22fbec001608004932e9c80809e21d6f400340814261000d5c8050652c3c00040800acf059034803cc6e75400860808ce300755080220800e7d01b7d4804246c818001801b258003c2a89400038731030000a080303700087c80360b7ff0001e0875bb300006c80c028296c001e0800ae7012fd88044023cf000460805a67002cdc8060,
  0x8018070011a8804808306cb0000b8808a0803ee704a3bc801e080836f0010b88036022d24005414fabc005e0a33c802ee080b14d00078c806c058ee4017c0801f0f0011e4801e081d72f00181081a8080a80500732082f4081831100025880a2080bacb00adc4800208002ef1bc950801e086aa690001b48042080001f1649f080125a53cc000a0801a05000fa880aa1d1b9c00286540cc001408009f534b29c807e083d57d0001d0800a08850190000fc80a4c348d4002a0802e0300050080a8021dd0005e1c559400320800a93a34b90801c0800755339708806c5f3580005c080023900c0f880b209ec040006080041917953880324ca74c008a0807fb5004ca0817846dd3000a4089046f000098844208018d10028d4806eb5fc88002a08042dd000a9480040808a8500168c806608013f907026080c8080815900f7308142080006708000e904595500984440d400100800f310160bc801808830ad00011480ce,
  0x91471500001c803a01f680005c085a6fb000058802e08105a1000ccc8074081dc510003048400723a7401d6088d50300003881ec080080502e9008036080061f99fcd4800671e198002a069e5c004e08210190007a88022080032957fe34800e080032bb3c9088052341124007808016eb0933b48020081c28f000094800a0800119040710805a08454490004148006105b70006604b5dc000207c340003c0800e712068d880124874fc00400800a610028a48006653f880018083ef8002408008f90196e0805a24552c0296061f40006a05f0c4015608001910201c08432080f17500018c801224fd6800020800fa31412bc807608010f30138d8805c08020e30274108006039134002a080189d001430806410f758004e27caa400140bff54004601d8f8000e0d577c002237753800060800cf1007f2c800e0d7ed000541722b80030,
  0x8008bd167204802a0803bad065bf0807008033ad003330803008d78bd000030800c0803cc7000e28801403637000060259f4008a08007eb1f53d0802201aafc0020391834027033040c00ae0d38700016080010f01d64c802c0800d81001204801608000e5080040900f96100440800cfb3e7548814206d77c03b6080243d019f2881020c26ec001868c0b4005a08003d1015d4080460492cc001a3a8880006a5c0f4c006c081c30d00009c8006080680300d84880600dfd58002424d740000210f604004610731000060df6bc004808002ef062f348048338694003208000fb01ade080341c97e8009008021f1012b5881140ba330007eb36b2c000808106af00032c800484a59c005c08005d500434c803008016d9000a34803008024dd0010548082080038b03d8608012b806a4002a08005c914a168802c0800745004c308006080099b1458d48048,
  0x8009050fd8d880028b67e4008206216000368dc2f401b208000ad0791b0809a0800e590ce5ec80ba3aa44800600800c73003df8801a0bd40c00841b140c00a6760fe000f00800e0900174080b009752001ae03a5b4014402a69c0032078f8800360801d531199e4814a8bef680012080111500206c810ea3b448005208014b7001bb480484606bc000e1577180028081e097001a28801e0235ec006608004ff007ad080325635c40022077208003c08000b30353d080260582bc00e81d16b400fe2fbd0801f00801aff013e18806034fc380066268e5400560801597004760800c0826749000118801c08000a3062310823a080bb5b0009cc833e753d60003408001af02767880022fd79c002808001b1009f5480140800d0300cb6c805208004a31548d880540f2910001a029a8c001c3d93440080,
  0x143778000866c478004808024df001b58802a066ff40052369d200060080011908003d1012a21039208236e1000fa481de08da800002182e9401080800a970202dc80286b6544000e1880000058080abb90002d080083344c001265e83040012720fb00072125984003a03e3b800120800bcf009a74807208103390017d0801208019ab1f64648012081ef1300007880a80800cf700337880840821f3b000c3080200866767000110801603585c014a16f1d0002408000bf0556688044080024b802400816e0a3f3c02620817e4f002a60823035d80000d208301c700073480043a851c001806225c0006076c98002a080f5fb0003fc8002080035f03154080280801d4103ef7080560809a1300282480340d8fcc0032080079d31b848807003d9f800060949c1500002480420800ab5018d38801a080ebb7000f8c8064a95a74000c54222c0006,
  0x802597000ad480a4080279b000b1480462f019004e2076024008408000ad080042502993d000408b255b000024809e081f627000380801c08079cd0003488014157520007014d3c0000608005a70340a4801e083e9a70000a8802a08001b789900481400df8a400be080018506f97881040800841118d2080300870400018081f8b9000470800c080035524a438801008006f71f4208801885ac5800440b80a000100800a3d002700805a080008bd273ec801a055e0800b20800fd3002a3c80aa0816a51000ee080ac08000ef1bc04883d20807ded0054cc81880800e2101336480401362fc003e080001d08000a3262439002a03619400de0aee7800d608006adb1cc24813a080227f09c998802408008bd2637a0800610295c001c0fd47c00380981dc004608000ad06dfe0801e3c5c34001a02d6d0000408000d301af28800ccf459000900800b6f002a908032080e23d0023ec800418258c0066,
  0x800a61006234803e02e340000c08016b5001f78801cbb04d000d405e8680274080329f00642080023d951c001e0800ffb006ee08030084178b0000408006081bc370000d480640836ccd0002dc8042190188000e078fa40024500d740082d8cf0000380849537000230806408008bd0c5f58802a0890c5b00006c804e2f1318000808005ad00beb880643dc800000e08009710021ec801227b8c000940801ce1021ca88032082984014a01c8a0025e0801d23013d5c8210080fa07000a54805808002e7028f14802a0888a210000c08012081e76900120c801808004c710086c80240893f4d0000b480020781a000420816949000184802e0801ae30009c080263ed21400580821fc100056480300beb6c003608515d70000d8802a080285b0571ec804208000a708008a501c7a1005415e0b8000e080175d000e148066080011b020350807008017e90162908014080d16b000218802809b148002a,
  0x1b99000207f0c30003c0cee18006a0804ce100bc4c803c099887b00000c808c0cdf3400f6082dbc90009088088a6312800440825b000d80801e8f0cfe20805a3adec4001c08308ad0002c480420801d9f03cd5082de080e2ff000ddc8132080048b038ab082ca081f4ef00007c80160800af10d2f90801e4a3154001e08039a101a20880722f7ad4007253fc7000063927b4002003514c002808036bb005dfc801e080002b0e6b68803c6c8400005c046eb80076420edc002a080252701c0c8805608182c5000f5c80180ca509300000480426f6f98002a94ad7c00a808004d5022b94808e090fd800720812cf100234c801e4929a80054080016f00b460800c082ed59000438801208037f300a584806808be457000044808e080146f1a02f8805a1bc21c0050080a55300919c81ae05236802f606dea400a608000e3122430801408a41e50000688016,
  0xcb148c000663d1e805ae0801e1306d924800408004c7007824800eb8c3b8000a110e8c001e080abaf004ed880080478d800460802f27050ba4803e0826081000df0804cc6949801560806dcd002e2c811a0fb68800260801367007f6c805408021b500190c801c0612fc000c02073c005679df380012080158f001024800a0802cff0018f0800202e39c0066693860006c0c73a800040800355005ac0801a67a764000a0a3db8000c62b3e000c8797c30001202330c001608002650eaf00806c08010fd01f42880080803b890005a8845a1908b4042608009a9006bb8800e0803b5f000cdc80480930c7f000014801c080e791000b4c800e06e158001c08008c30457e08098080079d9e76b0803c5a81c80028084ac4d000138801a0622c4001608001b7064398806c0802e8502ddb08018036a8000080801979091eb08054716db8004c,
  0x89c6470000ec800a08009eb001d58801a08043bd003e6c803a6136b0000e4ba2ac00160b3478005008030c7000bd8800a0800d1f0024b4801808006f11bc48c804a0bc8d0001608f34c00900800419042a8c801a08211250013f0803c0240f8031e080040f004b748030080a40f00c6348048545a0404a424ae14003a08059030028b0800c080229d065ce880020ba92c000acf2760006c0800f7f3333a8806c0804e170037b0800ea3661c0094080015101101c80660807b2b00ca208012339e4c00a20240a800120808acb002bd4801802d024001e2c9f58002c08001cd2c92d080480b1f80003a01cca4000c0800119080017f01d665000808018c7001fdc80703a4e2c005a0bc7f001b2086208f00004481da0b41d80034024090000803d6400004081c87100022880244ca85000720804513035334802603d540003a09eaa2700000c8024,
  0x20468002204c5e4003c0804553004224800e083cfc50000d08036035ce4001e19d338003a020bd4007a08004fd029e40817808005e70051f084ee080947b0010f480c6283d3800a60443ac00a808005dbabe5d48020768c1400220801ead00e2f8802008010a300de08800a080057729fff4802c0800b990018448054081231f000dc4804c0a9e3bd00000c8014080692901bdac80182c03cc005a01f610002a0a30be7000014809a082830d000ee8803008000c508001253827b9000208195850000f4802e0802dc7000618802008230b10006c88010071ec800020801da500625c806c04273c00044e9e94003202f360003c2b9dd800f022637802740800ed5016620800e08004273831ac8136082138500010881f20b4aa4011a080a12f005e80807e0921e40242357100010608325c00540567b4000e080528100077080280806f61008220800e0c3704000c,
  0xedda000720734a4000aac9038000808004a9031d7880340c375000360800ddb00243c8002086e3030001408052080085f010c2c80561282f00024c4ceb8005408052150003808028084d789000330801a08016f7001a3c804c4219a4000201eda0001c04855800140800c0b00140080040801a8701b9a88006080778100a17c800808001fd0800355008f2d00ac08005a70c0684819208001df0a6da0811a080321501fbb4807e080004f0e79f0804e0808249000f9c821604429804d01074680036b9029c00423f6ec800301bfb78000c8c6f60000608016070bb8dc801e064ca8001e08814ab000064800a03568800080ac448002a9565dc00640804cf10040ec8014080015d16fae480361cc5080010042108001408002c508ee4080640822589000078800e080329f020efc806a05df4800fc080047fcf4ad080ba92b41c005408758e900006c8026,
  0x808f1d00216c800606d4d00018038fa0001435e80800940800463005370803252b6740082552198005405b800004e06045c003e40be9800400824e33000408801a08005b306e8dc8076050f88003223b864003c5096a4000604a26000520800fa1253f8c802a0dcd580042080025f15bc04802c080460300a9b480fa0840b9d0001f886d20802a5500c624800e01d09800300801387000cf880460802fc300f654803208c0dc900002880480803eb9000c988024876cb000180801d0901b680800a144fe4001a0804679002f18805e080158f004d4c804408004d5038b1c80400801c09005364800e2e3148002822ca5800740804d29004360800a3165fc00260a55c000067c96e4001e08f1f3300003880361b2014001021b6040014c070ac00ae0a459590000088190080f1d5005fe884ca05df9401ec256e44001e,
  0x804159024264804408107e70012d4800a0801ec500a398803e0815d6300174480160801733005b2080240800251047a18804e09714c001e050700023c100006b12f09881b615d304022c0800b932b7c4c82d8068aa4009c0800737036d0480a6080dac9000150802608297190003c48034080052f00669c801a3f1498001802a7a800220cf0b4007806a944000c268734004e4f8ab00014035ed80028085e393000048803c080b54b002220805008000c508001a51ee8010024080c5d70067b8813c08009e30ca44080e608001eb01354c8022024f30009e08001e7022fac80764936f800200824b650001e880120835e870002bc800a24b850001e080241901e384802a08000e3021000801e0800e5709176480020800db70046408198258bf005c4083f6370001488004080073701e300801e08000b3080010d0c792d007e057d68001801b2e800620a0c9401806a87dc00100805e1b000654800c,
  0x3a82c0012080114700224880042c1ae00050080006d8eccc0802e0aa176b00000c8024080063d08006cd0034d5004208005db003b8882a208328e10000bc80061f8e48000c04c79001a4080047f0056488276080029300708482801b20ac0006080094300759080061527cc001204e6c0001accc57400280804ea1010b0c801408000b3080011508024d0046085242100004880201efa28003c080d1710082f08016080037301695c802650e858003a081605700015c802c08068bd009634800a08017b3000f18806e080135d000d9c802e08021c70066c0802408003f5396fa8800808162d90001a880520807d090008c4801a0802e3901c070812c08209cf0000c880ae0819169000f74818a0800b290f18a8836008461c500004882060a0f6400120ee0a80052080609d00a7948036080465d0015d880b008001f707f9b8800c0809d9700de10801e055a740048343bd4000a86f9d0006c0805003000318805608076c30166dc8004,
  0x80122b0f9b40801a0655cc003c0844e6d0001f4804873582c003407f01400685f683c00220800425005538801e080060d1cf4ac805002530c00a2059af801c61ac49c03ba06868800aacf001402920815529000690802c080d4e3000e6880467f6dac004e08021fb0c4110800221713c004e0800335080055d00535100460803079000624804202b740000269242c00b208043bd0015a880061ba11c004a2310080072080c7a5005b3c802408005990602e480060806b1101778080720828b7d00055c80ae0a61c000d8b11150004c080207700529880062fa774001e080013900cf3080c8080552b00122080eec5060404ec3a539c00962c49c000020800373011774802815c69c003208016130016a8803c0219d00016080029500f0fc803e02bf780010080002b057cd880680807591004fe8806a0800829003f0c804432c3440048,
  0x805f3b000330800806cec00034080fa430011b8804208004e1008afc804a03e74000045eb5b800140810e8b0002f080700e7630003e0d59ac000a08000a718fa2080141e8a88004c0801d710013e0806809f6061000010801c08013670df8188036080766f0086dc801a0800061080009d05fc0900400a5498004208000b5024b94803c080420501377c803008001df00c69c800e0808bd5002a408070133aa0003609290c700000c8054080495500f81c80060804207000cc0801e083c79100009c80f611d7c80008171d88006018bcc8004c109770086c080335b04e638802a0dacec000a080139f0024f0803c080028d4c6c08802a088f74002405fd0c00140803871071a34803004a404002e03601800da0840b7700055c801c08004b16deda480260c1c40000a079e54000e08029ed000d308052084f51d00009c80260800709003aa0802a1ac1d400220800611cc2c288024,
  0x8006bb167920800a0371f4001202086800060801bd102a6cc801a344e780054035f00001803d390003608000c528fed480300807a69000adc802a08012470019108024cca228003c08058d5001a30802408998ed00006880220809fe50028448032030a0000961df494002a0800cb500b180808a0bbeec027008a95ef00002c820e082dbcb0003908054080048b004d8880140818f9d000fe0807608129e30007bc800808000c7080021d046edd001631b348000e080114506b8fc807e0b5720004ea628ec02e80800df3342cdc804e08078e5000ed880183476d8000a082c0d50004bc80120800a6f0f17108032083b45b0005cc801e0800407038bf080465e99a4001a0a5bb0007009f8d0003008039af0022508054080045d0b33b88014080313900cb80801008017270118e0801808001a508001e709ba3100240c4db800f040e0d8006e03fd6c01920801b9100129885ee080010f17a1ac802e,
  0x8003b90594fc806e08120d7002f8080580806751000330802c0509a8006403159000b008006df099970800a08838fd0000e480689b812c0012446768001c2ba4f000a246c56c00fe08019b10117d0801267be4400ac080010f08004cd017e2d004a080033588a140804c4704480062ce2ce4056e9c5a78002a0801a1712c624805a75708000c2050e0400ca08005cb01b828802608035090007dc801608005cf183b70801e080a03300021c802c03b774003a08012233df3c8808008004fd0032c88018080166f00512880060803be30099d48052ad6298000845e8b80004080e969001350805408009fd017628804a034d0c005208000c707a0708006c975fc00da080ae2b003b30803608025d900166482b00800c310726b480a80800115024fe480a4031f6c040c61581c00723fa71000f008247000600889b51000030804202787c004e080009d0257708008,
  0x80443b02c6f480d208004cf4f67a080fc08001e70f5a78814c0801feb002e1080a2080151101c93c85c80802fd10103a4800e028760002e0814d550002648074080013762bf4c8028085bde300003c80322e06a800220805ebb001b0c803c0802e85000ffc80440c7abc004807d33c003a0800c0b012d20801a024d94000a0804505001d5880860276740058080430700102c802a08eece5000018802608034a50881e481423fe6b8001a2153d4018622ccb8003402c5b0000c083fccb00004880020d38a40004080c32500093c80540706bc003c0801a7d069144818c066444003e02f008001c080006530a68080360800a3942522c80062182c8001a0800c611ecbe4808802fe2c00720800f59021420803608002ab01c1dc806e933538006603d3c403460818581000540823c0809cbf00e0d8807203fa6400760820491000af88014dd5570002808000e520e0808012,
  0x805347000c40801001f6e00062de0ff400580800a8b0099848014080091d002e048036080032b08004cf00ed69001c080033508f8208056116284001e3995c800280824173000d68804808002930065b8800c080017f00cd80800608003291990bc800608002595bdc2880327119c4006a08425e10000f080bc080040f005d2880460800755002784810a0803b7100f568804e0299840760080023323b8248048081909300033c801a02c91800181d9ba8004c0de270003c40153800020235dc00160803f8b000be880a81154b800082e00a8004c0800d3f0c4ad0801a0802f0b036c7c801e080283d002120806401d538001e131d0c00080634dc002a90dfa8001c080067f3136808014184f7800cc084140d000040801220fb340070080474b000ad4802007598c00300804c0f01cc6c8096084a3410001d0808805a4e00090082df130000c0800c536a780072,
  0x2fe16c00d608006f113417883ba81c12c0492237b40001a083a98b00012480040801ec504bb1c802ac27db0000e01bc64002805fafc004480932c000a082de11000468805008063e900104880523a1454005a0805fb300b0708014080060d52152880120802bbd032d14800a08004430145b080020800de70016dc808a6e7d1800121c5584002a0806f9d0002c0809c0a8cf37000008802a0800049111034803608004eb27d588800a080014b0104ac80143b5bd400060803ebd00fc8080300801393016d20801e080092590454480420801db302b5e08058080017b11a330808c57edc800600827a870006f881081c8d18006c01d2900058081a95d000540854c2cd61800564777b4008a12a058004606a65c000c080a529003d2c80080876c7f0000ec80e808001bb05f2bc801e1343b8005401c38000060632f4006c084032d0005c4800e08011690206808060,
  0x32c2c4001c0800b6590a8fc801e2fe9b0006e080042700367c86a8091191f00001c800c167da4007c0801181139a648092082835d0001108010080017f08004930101d10018080026901f02080540802987004a28804ab4c19400460dc548005c25d4a0001c0b5848003812a6780004037590006008000111831b0808c6be8680060081551b0002188022080ee4f00450c800c0815faf000744800e0800d850043a080780800e17004ed080100672f0000c0800089022878802a089ba3b00002480060817e31000ac8804a27a954000403c66c00060800fd121e6d080780801ba70d5cc08030080085f00f7208024044058002424fe10002608001010bd16c800c2a9ee400281e3114003001a2ec002008004fd5720cc806a0805623002aa8801803184800140801297037130801e08024410012bc800a7e2a00003032e02000620875bd700006480b23e4048007a,
  0x22a3400e60802e030121b881ba100001f4d6db481bc0801f910040d4832c0814f57000974810c222a74004808001a300ac4481b29ba128001008000bf0800647028de9002a08003d10725dc805c71a88c0006080004908000830a0dc1006c051128000408c6a00008082fab500005080403924f0000808002770091c080580802d8900717080080806fcb001780801e60fdb400360b59ddd000008801c08006f70032a080540f5b380024080023321921080305badf00050080026918e81080183c3b80046208039e500271c8178502bfc0176080016703d520804e080ed2f001154801c0800301019e24800c0802db300654c80023cea700042222cac002a080023303da08801608d692d000024805a082ca250000d88008082d48b000088800a1fe4d40012080004905ae108026022774004215f56000100804061000f00802c0803455001648807c080181d201510802c382d08006a0805d190137648020,
  0x8002e70b3718801e01bf6c004808005ab0242048032080011b029f088058080a5dd0025f880a2b154b400620800071033c20805a3767d400540803f5f0003f480be450528005a0ad00400565240180018080850d004c5880ae02d0940066080021d016990819e081b8bf000fac811e08008f91a32688012080059501284c803c08031ff009c6c805008005db17ffec80220719e8005c0a90a0000408107770003a880f602e3bc017c089b1fb00001c82da0800e57186c0080c2be9814000a084219d00013880020aee84008208000b3070da080028c419c0016080ebb7000270802c93cb3800880801169002da880140e12e00028aa5a70001826b620005408076c300262880020a2bcc00cc067874002818a6ec002a08041110084a8803008009c701a17880860536fc002844c30400241689fc0048071124002c0801f4b00a234801c,
  0xa3d86000a8080138b002770824608016f9002c74825208003d1bab420809a815ebc004a08300230005a880120800d13003e6c8022082af010009908008086620005808006f10568b0803e08012c100f124802808aa0f90000248006080fa970024a88092aa2f3400460800eb10a38d88036080013703b73c803e08036b90028008016080029331fbe48006080c0d700550880540dcb60001a0a51b402466780e0050e080d4dd0012548038080ede3000514800a08002cf00b7c08068199210000abdddf4001e792420000e08061550002cc8046075b8800140800f6700a5b080887fe2400054082b8ad00010880ce153d34005841b1ac003cacfaac0092080013700f7708010876ed00062047354006437310400d20800cb932bda080200800abd003ee0803c080af75007888800ab6b61400bc08005f36cef2480be08000df080012501f7a101040f6268031c100001f4d1120800c,
  0x265ce000660808df5001974808601f55800400800119667ab88038024488002208067df00311480320c5fb000160804faf02ccc480c60777a80066351dec00a408016bd0b85f48066d76018007008001b1008718808008001cd18b8488016080088306809480d4081c17b00068c806a19e330011a080065b032ff4810e0789c003ea256c5c002c05cc5c00361dd63800121f1e54002808001eb0326f480020810a0f0005b0800608018f503bf2c8028035544002c08044bd00838c804c27c4440180081c80b0000cc826a055d70005c0b4ba8001008000e90177d880480a8408000e080154902cad480101b015c000808206c001e0345a00052b63e7400260df31000a21406a4005a08035d5001dd8802a03911c003c080153700bce4803a081fd6b0004388002a048ac002423e3c40022071b680044,
  0x89f8f9000018805a2f1b1c002a01d1c0003c080585b0222a8801a026c14000c08010af00434c8046080161518f390811a081a02300045c8012028f08012e47cc84026a032af80276080263f00106c811a02eda800ee08003b3080062b007915004808000bf01bf0c801808076b70040bc800608000a701812080180800ffd00b91080c2080123700140c8016082bef10002408024080107305e218808c08000610438a0801207b11c00720c4fe800ca04d394001e0809ef50019988006026994004e1917600096beee940014080d033000e0c800c08011ab009cf480580800d030042b4800c0800595002d3c8078036ccc037a08039af000cf8804057df3800b02f195802621000049080007f0e4f85001408001670a8cdc80ac06aadc00060803275001ff8800293b6ec008a082f6230000808034080016f1234c8806201b844004808058150024a4801e03fcc8001c18d4d00018,
  0x96cf8c0030023294000c091754000601a75000a20800a63002864801608009c701ff8080800804c7f002080802208080ad000354823608001cf00a55080a00801387035f7085cc0816343000788801c080028708003f50084c10056320f2c0066080241902fc38801e08022f7004c7c8016080040f059fa0801e08019c720a654801208000ad0e5380803e0800af3002b2480240840e3b000044807e0800a7546db40802417c618007669b214001808ef5c00380800b1b0022e4800a08656ed000048803e01eb54002a0835ab50002988070082a113000c18803c2a987001c8080006502346080149fbcf800beac8744023008015670bc804839023a4dc009401a7840062025d9000248b7fd80010080134f025c38804e5d792c00380800ef913853c801c2fce1400020804c610058a080360a403c00220229b0007e080f8ff0002dc80140825a2d00040480047cb2dc001e,
  0x8031ed043058800a4b57e4003c080663b002f1c804a08000530ec9088010080010d020f58800e08006d3016d8480105e9aac005a0818f3b0008e88012028d4c002ca2a27c002a60e7e8001c282c300026080011983de84800c08074dd0044b480162294a0005402f4780372080094d0526d480620800cc70186d0808e0ad03400a22a8f10005a08035e70018e4815033f69c016208ddcab00001880920801d7100650c80720801b250b9450806c08003fd999b988004080003b073a108006904d040020bb1344009c0800f0701099c8024067cac00729fd640010e08395110004f4802e5cb8480026028874002a0812bbd0022e8801e6ca8c4000a640248004a4a9dec0042080032b06c2c0802e01a9dc001408001b104bb2c8136080986f0002d080980596600012083343900008c80280802b6d04bf3c802c09c0c6f00001c801c0801e070054fc8014,
  0x2fb5e4003e08000c7215de08004b299980068082d2db00005880be0800b2d0a989c8038112e4c00060340d0000c080a05b0005d88060080014b0168888196082d59900071483e4080017508002f901755d02640800fa3002e44801e0606000038080933d006f10800c0802359034d78800a8c535c001e0800bc300d90880020800a49010f94801208001eb009100805a090e3fb000014801c0728dc000e0aad6800060800c411e0194806419842c00140f11b400060803a5100f29080887eefa0004a0811b6f0002b4804601bfc0005002b360000408007551fd7d880020238fc002208020c5002bb0801403afb8000401dbe000840800a7b07eb5880442f9f30007808202750013a0804808157b700203081b611a8ec01a82459f4002653b9e802b209275c02e21ce1600010d98540007e68c07c003608088a500028880120800fb51ea47c8026,
  0xc51fcc00b00814ffb000ca4800c08000e908003b9030c8d0036024af006be080177708e8b4800e02d298004e0804be5002f248096030770003c0dbbf8001208003a1a0369c800a080003b080007f909481000208003adad37a4800a08416800145c9140009c683ac800360803e0f0614d4800608007d3001d908042c95efc0012264ea8003408713f5000180805406e058001a080092f0b823480280803055012984800e0861ad7000088803608000b3019814805208090c500c408803060b958001a3bb5c400962067b80046ad8f8c006e081135100200080700ec220002a08133390002ac82e208001d3b998f881083b7258004408016330170308064066d98021e08009353dbfdc8042211448000432f8e0001208026290ad274801e1c698000448583880022080063d01035c802608008231b88b8801609a71c003808005cf10c46c803a2bd238001e,
  0x8020ed130fa48024438cb40032080013700e89080400ce6100014080dc930019e880420d859c0054080045db6aaf4800408ba7c004814af0c00180853fd100009c802a080406d0005a080020454640052080189b0cc828801e080e4eb003d8c801808672b50000548066100001fd0d7c0812ec44d64002408041e700335c80160800095080017539db91000e08024bb007ccc809c131a14000a0b407802160216840170108c5c04ea08000d3027c18800c08009ef165150803c70ff3800480800e4b00844880185fd3d800200800301006068808a0205cc00222ef5c000c808001bb039e30801c0803ec303ef58800e080317300055c801e0801ec1043060803c08030fd0075c88004d9b4e0004808007db002670800204d32c002a0c0368002e5df8f400082444cc00040800cb50045b4802608000b337c5f880047de5300044080025717cdb880d2552ab40028,
  0x4c798004008043f100a3688036080152900f75c803e1b64d000a20801ab90043ac80240a078c000a0800095080022d1e6751001e08006a300f354801a186ca000ee09bd54001a08000a33364f080700800029080003569be51013e0a01640158080013932a3ec804e080040f65a8d880d0083c5bd00037882a8080ee7b0009f8818001a1e800ee080009508001151537a5002c08042f100868c802208001510365408018082a8fb00015080b605e62400b43dc3e400540cf70400400802a4f018b0480149ebb340016080051100ef40801203213c0002080332b00b2d8801008049030003488050461338000a1dbf14001804fc8c001e08002590800373007de900440803cb500e03080a608b9e6300005480b6080004908000e9053bd9003a080d3150003b4804a080003b0a4530802808361d9000240804203c84c00ba0472380042080625301edd480de0800f2500d60882cc01efb000420850dc700002c823a08066d1004e58805e,
  0x9eba1900000c801a0802615018de8802243737c001a08020e304c06080340800503009a38800c23b920014a080587b003e648012080152b026a48802c08032b7008830801c02527800020661f400120800161057b308118cbf10000fc0820335000a6881a04b7fa801a80800eb7008bf880e608004d5165bbc804007730400388b0dcc0060080d9ff0004c48034080412100561c800208000892158f08010080a9fd009150807808041bf001680802c08359890000e8839601fe4c003494cc2c0042dc3890001e1c587c0002080e75500263080246e02e80040028f68000603ae2400182b5e34001a13a018009a22391400061f10880074030eb0006c0db388003401dbb0015e47be4c004208013f904f5b0817a0800fa101334c82d40828363000e7c800c13583401e00821d6700140480300800b1500327c805c05ef1c0006,
  0xcb83b00116cd8cf4022667579803d40800b23040070802408165b30000e8800406078000185519d0003e08014a103043c804608049550066d8801a0800071cd6d24805e0803f0b0031f88030445f0800200804e2b0061b8802808000d3092208801a0804ffd0344a4800c08b1ccd00001c8046080002f2305b080c00800c770043b080e608036ad0024c4800a08003f100a3b080360800133080041b00daf5005c130c04006c1ccb1c0096b0ea18008e080125300182481940800503050be485b8084116700034c805208069170011d0800c080a855001458800c08001990cd980807223fa24000e10000136ed680807e3ba62c0004080090702fbec80381c126c005e5e0b30000c0275e8001e0ff42c00440803995000694801c080018505ee84801e08001e70800443027601000e12448c004cda541c00360800fad6184e0801808027370504f0800e080020900cf7c801e08e22b50000588034048b100012,
  0x80205f001af8808808006b9110448802c7d3450022008001e72b94d080240fe898002a08559c70000b4812008720c50001d4838a760da00036b4e58c000e056638003c176ea0008808000e508001071aefb1012e080883d0132f480283cc774005c0800c7701245480760ed30000c208011ab288a24804603dbf0000e08346810001ac801e0c8158006a1675a4004403b4dc004c4c2dec00aa84a2500016083273b0006cc803208000df08002830544c10040080008b0270c080c81dbd5002f4026728006c02b490000a60fda4002a9733f8008023b4d8008e0819ee50001a4808c0801541002b34803008000c503444480d229f530009017ee70000a0807859000a5c804e080135d02aa808030088111b0000608018080064d21f5d080125a67d4011603e02000be080a7bf007cd480560811147000ea8800439e070004899ab600078,
  0x2cf6a0001408003df19d368803c787940000401c2d80018047da800140836e710005208042080222500359c80a82584cc02c847bf2c026a2eae68007e08012b5017c0480f0bee2ac0020128a7c00540802573027b4480182fb16c008203f5d0002a056e14005008ef940036080652f0031908012089c43d00002c803a080006508001f70e080900685a83a8001e01f814004c08005db0b025c80502f0abc00820e8350008a0b5b9c0128081560700028c8046875100001e0c87b4001a0812faf0014f0806c2c357800840800e09096550816203e2cc022c75aa94003c17e2240026080012508005a7010d910054c9525802882c6b18005a09158c00044e8f4c0042121f3800660800949206db480440319ac002208002770117c0800808db5000280c00600012080e807000bf48062,
  0x80012500de08801c03330000184f785000a8080cb3b000780808c6899080112788cc400860e55c803940800607b193908014084b9e90001788010071778004e0803b81003fe4803c0955f6f00000c8014083ea4300005c801628000037239e0c04808002bd02bd70802408dcd8001867f3f8004408002a52ea59080180f76a0009435cce8009208005e700731c801610006800320802d71008ee4801e187c48003c080013d08004c70104f10036080e44900082c80180bfc86300000480460800f670454f88074054d0000fa486774009c082f6dd00021c86245025cc004e0800ae7086f10800e0802afb08e9ac806c07742c0030375e24004e080cc2300110080540802a970076a880841cc750004018b8b0000e2b4a5c0006791498005408005db009800801011c3a0001e02f04c0006081c4fb00040880380869d2d00002880540c03800010,
  0xc07d2c000a0800bb71542c08024082b289000168802608f1b1d00002c80040851da90002dc8084080096b0022a4804402a0dc003a02bb60001e0802327009f24801e080009506df38804809a36800bcb078e0000a081466b00021c802a0802ec10005888008080076d067d6881f8356428002208016af000aa4821803b284020e22693801525650dc0082080085f015300815e08005db0031e4801001e9cc000652528800500800071037d9880220f2f340092028cd0000408005b300739880240800c8907f4408002884b8400a00805e4500026480440800b8d7c919c801608005cf4f54c8807e08006ad0021e480320c3ae802289ce938000a080026901296c80200804d1b00559c8102081595b000140817411d62800340640b000d80800049345e408086a8f964008a0322a0024a70d3c400860826f5100010080a01815c0003204523c0012,
  0x84eb63000088801608003050063b4804221aea801c208002b300a9ec80080817a1d000c8c80be080a099006438801805761800380807f610006e8803c080033d03b20080be081c8d90000fc8036080048b712b48828208036cd0005f4800850b4fc00a2080ba0d001e4080122ab2cc006a0696a800385647280010034a58017c030ac000b408001fd0a32288022061a7c004218000053e24d080e0059c50002208001250a5bc4801a0a6f137000008809c08018670759e0800c0801efd000d1880760800dfd011ea480080801349001b5c80280e4d74003c0801d871581cc8084080a6cd00030c80300299f400060801e250052508056080aee5004394805a08008cb002e908018080045d0040c081b608005034aefc48642c5ff5000403173d000020415dc006c08066b9000acc80700800b29030d2c8018080103f0034ec804a0afdb0005208039bf0053ac8014081a0990012ac80040817b930010448014,
  0x80b2c7003ac480d627f270003008e71000500912d0004e880a74007008174230008ac805407f6ec000884b434017a25a738009008005f3008338801808019ab000a48804c08001cd1553a0808608002dd89a0a4802aa855c0002a08011c300f89c8048080a2c500a86481b601cf10013e0801d390044fc81201a752400b8080029500c0fc80320864897000160801c08000df08002650359590062080aa17002e84800a0a0e30006602574c00442f505400f60800115044210802208266210001748006bbfd4000260802777001114800a4889a00042080010d08004eb016fed01e201f0b8033c0a11e0000c08000c108000ef028e390016080204d00c39c800c03d59c001e69b5f8000608011d706b814806c08058ab01842c801e17ae2800ba2d5a9c00740802513001dec800a08005fb0621d8806c080082700f4e0800edca644000a08052ab001a708024080105108d7c88068,
  0xd44f800588111f10008a0f43dc00520867579000048802408211930008708098080d7b30019408094080cbb9000ac8802a3229bc002a08537bb00003080d2380fc4000802bc84007e328040000408001eb56b7b88002080d2610008ec80100800679006dec802a08001a5964d408002082f3570004f4801e10d000000a08111e9000c24809e036a3000420861f090001dc8046080087121b9a0806603546c00680807faf0002cc8022020c40002a24a644000c080050b38c25c800c1ba4dc008c0800f4d0777dc804008da42f000024802408000530326348018b9deac002002164c003408023510019bc809e080e2cd00011882320bd0b4011a7c81b0021c08000890297d8827e0802851009e3c801c08056170017ac803e080118101bd88802e08001f700bd3c801a053ee8001c080002f34fe00802687d08400120800133080025100c551000a08022bd002cac802a0800167080055700a5790026,
  0x8013ff00693880180812d0d0044f880c0a74f2800d808004e149973880ac080003d05d000806008016c32ae1c080500800175025e20815608172f1000f8c811a0800e57022540826a53670400360de280034e080021d0308cc802a024830002e0813f0300231c800608020fb0265088006080035f22d2ec80300d83fc001808000430725f4801e0806f85006c3080481b3240001e833244005434d37c000c0876afb00003c80260854587000038806682678400220800b47230358818e966dac025e34aa5000ba427d7400ba0800f25004fd88072a3eb74006c08009fd001dfc80280238ec00140806d2501de64801c030354008a04e7680096081b72d00018c8006080019902a0f080561276cc00b210f320007e0533dc001a0800959001db08028368b2000180c63f000240800f59341a4880a80802d43003678800c080058f07d28080123d80cc006e,
  0x8005510b209881ac0eadc0005208001c101d7cc802c080e94b002b7c8036080804b00023880040801c9901593080aa0800e350cd9b48142080980b000318803602b20c001e05e4d000380802363006a6080ea088504500002c8006a4ef0000d810af90003a060e4c00145fd724001808005cb01774480e20249c0030601c31401020917d00012b72ed4000e03d370004808000ef1fffa0807c082364d000e2880560803a63000e84804c0800aed01a16c803e5f03a800161522d4004a080676f002e2880600b163870000088036bfe1fc0004080058f022ecc816a088945f00002082260ee7ac007808006df004f2c800e08073930016b880240800e4b088fc080420805c4b00422c8138a93fdc01480805f5d014154805008001a5154d0c806c0801145000d9c8016082d74f0000788048128cb8000c0800335207630800606a3ec0018080083f00720c804e08003c704993880b0,
  0x802d610051e4802a08000830800185273bb9010e080089b00543c830201b3e80012021a1c0006174e08009005f60800160c08c4001208016e10014b88026085688700008c8072088007b0000588040122d18001408001e70800301019df100ea03b3ec0006084590004608059d1014fc480360800c89001278801208002f901d9ac8012036030002029f27001bc08538550003688162080082900605c80660800edb0ad13880163a5f9c000808007c309f75480fc080107b00124c828244d230023803c2a000480dd670003c099884100001880060800cb32f98748050080058f0ab43c80900804fd900317c80040801a170518f4800c080021d0289ec800c0872df10000248038239d04004c0273fc0042080072713a0888080082351300042880e251b2440284026434002e06a620000e0800b9b07b4f4802457e83c005a080130701391880580c0d68003838a66800e8,
  0x8005bf196a9c801c080483d0064bc80301738ec003010001eb6422948002080240b0318f8801c080df550002a080200800089081920804e0801b47002edc8022080021d080077900a381007808004c102613080d812ff6001580907c5d000010803a086a28f0001a4800ebd0ee000040800481175ff8802cc3fec0002e080076d0564e4809c0816df3000e7c804414e4cc000a080283f0044d0808c080091d4b8338822208034ff00291480de0d932800a803bb880174215fc0005a03014c004e080813b00121080220809931000264803803976400a0a5b1fc00180800f310029dc80380800e1d002a7c803408003f10af6a4808a7304a0003c0800419022a2880420800fef58f77c8018080011b08001393451ed00200801c4501d7f480581779e4000e08097930021f8800a0b0ebc005a473760004e07a88c003005754c006821cd540070080060700296481aa03ab60003e0800b7b03829c8244,
  0x80062f02fd3c809e04e148009a04353c021208250810002c0805828f7d000444f6d78000478e70000a203059400aa0a9618000a08020e705c034807208004a30646b0820c0800097d225b8816e08de0e3000034800a4ea698004806bb98006c050100006003294000081c1450000c0815e350002788064da8290006015135000869f163c00540893a400d20801ec104b45880720811b550006ac82ec50303400180800ac1001524800e080975d00095080180800641027200805206f4d400120802eeb001308803c0800a3d01e6c08006081bc7700089480f20800935001c70823e080049d005c34805008001b11c92d4827017d974002a0805897002a8080160e8374007e08043570204a8803208001510189bc800c0800f1742025c8028214314000e041930000427f6d8003208030c702d3bc800a08035dd03c810805c03f0980432,
  0x80227f001a6c801c067ee400502a027400040289a40008080aa5d000194804e080191b013a60804008001b703cf60827e6a6d2c01f2ba5900015c01e30800a208006df0046dc8046080006d10321880180961f800360800acf23b92c80c891cb7c007e096590000a919df4007e08002c500b7c080260a7b54001e6e1688002217fc1c003808516a7000044801e080222102ddb88004091d40008003bec000305e052001900801349089f40807e080022d4ec18c816e0800107017958801408017bf001540801c4498f8003c0802f0b00e130803e0818253000ba481549e111402ca09829800da080133700d9c4803008024b500a24480404df8d4001807a82c002059f68c001e414e480036023fa400040a0627b00000c808c0de9140036080618701ee2080a2080207d0008ec80060801da501a3b0803c05c6980082,
  0x801c19084e44801608001a51df568801e0a9b19500000c80320461f8001c08052eb00f420800615adf4002a08001b1014dc0801208013572950ec80140a5b6c00400800251008c4c8078080013303042c8042100002b309000c03c0801069013758800208003a1008c148004080041b03e46c80180800853021ccc8096022aa001080802c9f0018f08026081d81f00017c804e080035505de6882f20800427007c2c80ec083501d00055c8048080c9e300017c800a0800397004c68800e08004c1017114803c080100300191c802821909c00c6022a580060080062300574880661723d4008c15f7ac00a8158d74015602447800040e44b0001e22bc24004e0806c730010c881e2031bd4006a080003508000c769b041003c0803a63008d18800208048ef00268c808e08007577b7b4881b8d29478001c08036bb03f3008042080016f080034701fa1d017459de7c005a08001f30e89e080200803a27004ca0801208012730d366c8048,
  0x803991014d388004080092b03c6c0802075080000181f18700022080503500540c807208007ed01bc1880b4b0cf4000320ca36e9000004803408041bf0214a48044080063d0267bc80520ea1f800501acab80030ba6db80016638e44005a0808d01010cc8808661de9401a867bd8c01d60807e2b011ae0801008141830000c080360800a7f108abc80aa08001af03ba8080240860da9000058803408017b30011d0800c0837f0d00049880de0801ac9000bdc803c07ff140026080510b000458811a0800eb9006fac80220800125018cc081380800abd001ef080e609d8c0f000014810c08002f5058ecc80540800ab56aafdc801a08596d500017080240741c8003c08058730004d0804601f314011408e1ac005008004271c3874839c89aba40018301e2c002a08049b50224c0800a0801949049d04808a0800f31009ca8805a080010f0402fc800e1846b8004e09c2fc00a808000a70800125023a1d039c,
  0x81cc790002a0800208182a500049c805e01f3200030042e4000484156500006037b54003c0473c4001e080006b77835080300800bb778093080504b7bb0003c3586d8000a08003f50b8764800c136e24003208009a30030e8804608000c50800133037c4500320e04e8002a0b0134001608087dd00073880143e3bf0002e0a4d6c00662443f8007e01b0cc00200de6d400b4065c840294080341b000b2c80480296fc00525be3d800420800737044cdc80f20800755003440801c0fb8380062080605f010bac800a473fd0002a0803f0b000834802a08000fb0274088006086aa75000114800e080a60d0001a0806a0800e87002a54806808124450000ec8052080009d6051d8807208002dd08003b900a13500a2080050b19dd908230080157f2df23081cc08008bd01b1988002080005316df2c80460800ce51ddb58800c0855a5300009080323738dc00a80f5584002a,
  0x83332b000740806a0c1aac0036458e80003046bc60003826e13000240801a890828f880720352340024887f5400d008018a70013bc80307d42f400480830d57000174800c18e15400120800251009990801a0806859021e24802a06416800a0084942900025881340802e9d01c6c08268081d7eb000ab08128084edd30000a080ac06ae480408083e45f000138801a637acc000a02e590006215215c00366655c0000cc724d8005806f318003c083700000608f64d5000024803805b30400120803c5300c6a08064028b7800480827b510002b8808630aed400541eba4c0030034cc4002808002510085d4800c0806a8d0071dc802a0802a5f01d928802608006df00e4c4802403cfac005e0800d8506fd9880aa08038350055e4821c080d085006214821c15454c045c0806989004c3c800a080025f012ee8801e0a4ae2900000c801e,
  0x68640000c080468b010f98833c0263d000484e26a000ec692a080022568adc0026081c3af00030880763651b40014084afb100044c80280800503288174808c01d3440052c4eb28001a08000a3080015102800d00d23748c00126080e9ef005fbc803ab99880003e24554c001c08011c300263480080229540006088f4b5000110805a0ac0c4014817c69400420a6f9800142d2ec0000c038798004e080091d01abdc807807b554002a08006652078f880e4080b8a500020080d8080013d04ae9081cc0800cc7014a18800601aa54000808005e75fc56480060800a7b2966b0804c0800d0f027ee880360807d8f00027c801837334402d0080141b029d8483d81fb5640050080df090027bc801c7c7f7c0002b1f9b000660804a8700616480540800c8303f04480180839a1500016c803408000538976cc801408012cd04f2348012445988000c,
  0xacfe4000a08239270000f08008310360002a080a10500259480160c9420003e080008313a06c8004080025f78f2dc80aa0b611ab00000880460800b9b0104ac80020832057000668801ca8d98000e008495d300004080b20800de740e9e483c2080a2d100d05882860801b7f11223c80141d661400480800dff0018ec802ace7ec0006c0c0e1800580718f800320803f3d00112c80464bf558005001aa88003c342e30003c65bb68000a080062f0144848042224be000060f15cc0054080c917000174804402e8bc00103ef964000c020184001e1003b000080823a8f000160807008000f1017e8080e40effb802cc08001af1c3160802e08000e904d1fc804405653c000c084175b0001cc806cb81c5c001008306c1000054800608001e70e5560803c3ad928003c0800b2901b7b080140aa438002a0cdd8c003c080c6eb00142480be,
  0x80877f000c9c801a0804ffd00049080100803cd10445b0800e0865fc300002c80040815fd30009e4803242c8a8000a07cf440042091771f0000308048080094f013ec0806e232e2c00301bed8c00343357fc001e08000351a4d208080080010705a8e080e80805135000e10801408007094b4c18803c0800cc73980f0806c08028210014488016058c8c005a3969a800c80800be12e493880d008012230f3a3881263c7bb400f80804ce700a154800a79c4580072081cbf700009c80446fa01c003c08004fd09a2bc80b225233001fe28125c0008047eac0096080bbf7003aa880540826c930000b08088085e3730001808036080065300377482420800d2d002710801e080d40f000334803427837c000229978800ae08d82950000748004182634001412e80c004c1c986c0072080028301722080d203cc3c00060d095000321ad124000c0a279c0078,
  0x80044397c1d4801e08004a9069f20800c02e5b80018080263f008b18800408003f5008010800661c944001808002397e0fe48014635fd400343ab27c005a45ed90000c09c4ce10000188056080006711359480ca0234d8000c0803631003ea080260801693015694801c08000b3080020b0ab60d000c10b594007a080108501b0b082a008001bb009530856a08025b1026b9c80e424f39400100791c4001a086758b0000a0800a080025908004eb009bdd0036080017b01fce08014080121d00441880d808001253b7428803408000f11e07e0801208001512ed2a480180800bf50188dc8024041514000c2fb464001208125b900025880200a4596b00000880240f9980000a345564001e1ebc10003e02d76c0048085dc010000a480a00288540060080055d080060d004ced005a080076d00d1d0804a08b866f00005c83160800fb35f6f10817cc5b468044408005db0256f0802e080dcc000c53d924003c,
  0x800b110050e0805e28200c00445273bc004608000a3026250803c08000a708003550242e9002a083abbb000084801a1642f00078080151122f36080241437e8004008a9be50000188002080018d0099ac805202a270003c5244a800380c7a48002808078d900184880744c777000ea080013d1750b4805e080004908008270402c1004e03cb7c00180431f40012048ab0001a01cbac00367c83d00052cd2e640164080a18d002ecc82a00412840016080857b003af8805a080012504e18c80d87fc3bc00b608021c1000aa882a67b5f5c008e08029f30bad2080140810edd000158806a01ddfc00020800971032aa0801c080d2fb002bc8809008000611ca9b8803e555d6c0078bfb654000408003fb02148c80480ae27c0072080073733936080240805d79001428808a08bcec002005c86401800803f3b002dc482020801237015240801a0800eb100acb48018,
  0x80230b00acf080580801c810696c0802a740e44003c0801eef0022148018022ee4000c03609c003c0800e8736d29c8014036fc4005e085e90013a3929e400220803cbf0007c8802403cab0001e0800139011e74805408011150027b480840800a8b0177e48104479fbc01bc284b6c01740800ef901d89481da080014b00d378802456770000580801b47010fb080de08041cb0014dc80d4443adc004608000b30466208026080019908001a303b0ed00340800745084054800c09bd9c001a080417b003ca080040800fbb07036880180800ffb10927880600800059080020b0ebe1900425c259c012e0db05800de0c440550000048010080003d45c7d48048080484700446480600804a0f000bac80420800949126dc8802c1b1b8000be089c1c00380801915001814802e90bf28000c1de32000620833d9f00006480821a47f8008a08002f500c09c83e003c58c01ce04a4b80024,
  0x800757019cac80100803c6b024a8c803608006df05c68880de08160550003fc8002080005308001b7041f09003a08072d9000294803208001df00a460833c044bb8016212fb1400dc3e679c00320ad7e800300802beb0a46c8803a047ebc009c1000185082d9480420832723000258805a565734001e080009d01aa1880b40529e00002cdc87c0012080735b0002a8803c08006cd25e7c0801e3ff7b400ac290f1c005008086990154e480167d66a000ea543024001808000df06042c803c1edeb4006c07263c006208077a7000ad88034080041b941a60800801b91000fc0ba9c80030a7673800b80800905065d78841662a434022201c808002e08008cb01953c800c0e91e40080072434000c0800d4f00205c804808024cb0059cc803a08004c10042d88026080722f00049c803008016d3004a148042080017f08001850230a9003a3453840012080001d09e3408068,
  0x942d5900002480482c26bc003c080089fdccecc80366351c000424cef3c009e18ec80000c0800de7529d388016080125f016d9480c0080da2900554480440800c2f4ecc5c80a0080309503638480120800137d4823080800804b6d000dd080100801b73001b9080ec1311b801a8027af8001e0800565009f84805608024bb014aa082acb6a4780292bde1e4002a04be70004e321f8400240216fc00320ba71800b408065930003e080660807a7d00085c80dc086d16b0000b48008080b3c500029c8022080a4590010c88008080010dc7ac18809a080071fa086e4804e08008bd014e08801e1d6f4c001e08000a7015d50801428db780024080044f05f38080c408060e90037f88042080006508000b506a555000208185530000b0803a02ad8c005a080abf50063d8802c08034a50031d0812031b6b0000a37497c001208001850abd38800c0800cc701542080781404300048034fe0000e,
  0xc46d9400240736740012080685900f4e080567add1c001008001bb4c9bb480600810dcb000c6c80121560f0001e0801e2b0240fc801e08082b10002b880500805bf10007e8802a0f6c340016080eae5000198808408a2619000090805408135070005b8801e09e4b8b00000c81a0080038f0063dc81b60800c9d026bc082140802581061518807e088e07900012c802c08105cd001034804008009c700824480929db4600090080006b06f880802a081001b0044d4803005072c0036080009712a360806c080008302366880822030dc0014080007108000a30212150004b2e84c0090071e14001808073ab000ffc801e8e9578001208045a3002ae4801208022f7003180801a094ccc00d20361d800b408045bb0004c087260800355008eac803a080051b021780804210af1c0032080007f080011b098219000a08000f11fed4480844537ec003c089801500003c800204700000120801025071584808a08000fb24cb98800a,
  0xc5c0e8000c31a58000140801e4d00c248805408020ef01b37080160e3d3c00180811617003d5c80aa50000028fc324c0e2080009560203480780803f590008ac809808023a7099c5c802e111540001408018d9004af8807e3af06c014a0721e8002808af90f000048815e61a8ac00060800083080019102f211002a0378c401240d959c040a0800d1328a7408036084738f000074808204e1500032080363500f55c800a0a77a800060281c400d8083e6a1000624800608014e7018c90804808032b300c600808408000b30d5ca8800e500aec00241bb314005408012bf29a524816208012d10161d8803a0801e71167e5c8002084c68b0002f0801c08001390a507880a80b9178006e0812f2b0000d4816e08003f10cc5f0818c08008e100390881980ca9e8017408003a9007e4080cc0809167001148802873e1f8006e140c5c001c0813e1f000d2c8012080010f00df208084292b480006,
  0x8000ef080021d15ae0100e0080f7790028c080060804903008ad4803008016db171794822608001b70931f880480df18800020802209025064802824eb8c001a0537b0000a08740e9000024804a080189d009028803a0267b400320800e756b23d081420dd79c016e19c95000200800dd537933081380804783002de0801c080033b7c2f18803e080059300903480e407a8b400fc084e8b900007c82b0080089b24c804804e08019ab000b70800e080b39300376c801008003a101e00c802c0811d3b0003f4806a080051b0b4a08800e023fe4000608041f900a760804802c0b0005e100003d4f46dc809c08025d9082e248036888bd0001201dd3c003201c438009c08006650a2b9081f608020890119f4800e28f74800281e33d8002c3baf8000b49a34d800d6080023308002d7006bf50080080018550fc6c84da080033708005a700611900e808024af025308803208014bd00300480040800d2d1239fc804808009eb3e05bc802a,
  0x80d1170015a8802a0800727c49b6c803c08007ed004404806008007cd7531a4800e080029300caf0807e040ed4003a08006fb00a0e0801a080475d00af4c80400801583000b1c8014808d6c0052080030103be2080d2024cfc01a608078a100047081c07c2090017408dfbf7000018807418da20002a0f448401fed05250019048b9d0002603673c009a08178c300021080740804c0103276880640800ddb0168c080320471f4006408088a5002214804a08000590a24008016048384001e11638800560800191066c74809a08000bf03c2b8805a036d5c005008001510f1c6480b8080215900333c81280803daf001f94802e03e9b801e204a31400be080871d001c6880d4078f20033408b87cf000018805a08075e5002484800811a94c006a028860003e13296400160da928003e26158c0012058708006a08092cb0015e4806e080184d003bf88034,
  0x8017090313f080ae26caa4005a01fee00696917c3c006447cea40006080a4b90050a0802a5eb0240024449c1c000c08000b3017ebc800c08ac8ad0000248050084aafd0003f4802e0800449027378803207fcdc006a0802d43000720804e080b387001ecc804469c09400700800a9703c7148096109170009e1a587400162ed7d8001e7258a4006e0805689005d1080100800fb50ae6908020031b500030080e7d7006a10800c0815d250014c8801239ae4c004208007cfa1b9f080a008020a102df908024080009d0f29b880c60804a8700573c811a08000531f5888825a285ea4039404d96401260504c00012085d040030082fbb700017480141122c400b4080d1870006c48018080405d000b8c80160804bbb0057f080bc08037010010788006080142f000df480248f16f4000607dca8005409d25f5000010804c138648006e13c3c40052,
  0x1f34f800ac08225910001e08008138af000822773a4000c062bec0072080300d0286b080a40d62e8002e08b260d00006c808008035d500115c806a0801241012708805a08017330064d4808c02320c007008054e900146480980806011000cac813e107200021c08008bf01e3e880fc080314b00905081b6080169f00b9b481984ae1a4009a080013302b8008024080385304a6e8802a080008303e9f4804a0eee10001808bce1b000020802e03525c0038af2cec003a08023270043e0804a0801369001534803a080295d0a6c98804807d718009e080008908000b5027bb50034235dc4000c07d694000e08d29000220ce484003c080005311f40c800c08021dd06fd5c80242ef37400840801a931748ac80600800107035d6c80420816ecd0000d881aa081270d000fb4801e0806c83002418805408006530052b080140802359004d78809a03f2c4002a08061b5029220803e08001b70855c4811a,
  0x802485125d20805a4f7aac00060cf620006c0802b3f0069e8806aa348d4001a080010d080011b010b810028080335f010b308032080022d08006cd00e09d009608052c30173e08046047acc006cb984dc01ce08019cf0277e0810208019c70681fc801a10bbc8005a364c54003605876800a62c1c24005608002412c82108030080017b0104308006092d8c005e08000e908005bf01018900020410b4002a65cd70002a0800c4157e174804c07fb8401e008de0e500003c80021e18e0018c0800199075ec880f6080253102ccec800a350358000602414400080802ddf003b84800a08000c508003d7018349011408004eb01b4508006080f86500056480140b1ecc004605e4700020080024b00f3b0809647d52c0094080008919c404817c0243ec00b408000a7041f1480a2600d480136080614b000594806e08046b101bef0802a0544cc002e080009d016bc0800c08055c90174188038,
  0x820dbb000eb882a0081d0750000d882160aaf36500000c814c13202c00120800773001fa080100801c2d00b88080a80a64d00024c513d800aa08005db047704800408003e5016af480ba185e38010e080acd900044480e008044db0005cc801209203f100002880b40ae47000540802fdb0068988010baf6a800781d0da8000808340d900006880520801499000d5c803208013bb00a9608072080075101627c81020801945001628812c444f20010206890c022e01ba40004808002d707d050803a184404008c0802831000d1c802e08731d50000d88006084851d00003c800c080017f0300cc80120b8380008a0c056400cc08007730bf9c481200800f7f003a5c81581ba414002e09da58004e0824a99000c3c80141a704c000c0801e25003b9c80a8080024100d21c80ac08d2ed700003c803608000fb43fd88804a4a3054022081873c015685516801688ae3e80014,
  0x80006168752c800a081210f000708806c0312f000020b028400340801aa702fed480380232f4002a0800a8b041e60800a080020908002dd02d925002008000bf04e244808a884488008e0800f5913deec800608065f30021f08024080033b01d3e880ea1469040072081683b001dd08078080243d000ae0805a08005db7e01ec803e08053fb00155080540801d6900080880d8079558028605f8d403a43fc11c0012080083f33f4a0806c709fd800340800fd9002ee0802c0804393000dd88022041214002a02bc5000f008007bb3376b08008080fd0d0001008022080274d05f694800c5df6b40042083f2830005a0807808015430020d0800c0801a6b00e86880c808031730035a8802403ba40004008004ff0033c08038080f1150007f080460803ae50003cc80fe0801c3300ad6880d80a4d98000424a530000c01de68001a080040f0b24bc80a22ef28000c005330000106a8ba0000c,
  0x82fd9d0006f0800e05875400127c5a10003602f92400121b50e000060cdb65500000480780805e49000314804208007c3002060801e08039af007ba4802e0b6e68002009bd8cd0000088012dc12840036083e3f3000418803a0807bef002a54802608003a9066e68801208003770f8f5480420a70257000010803c0803d750075e8807e3179140034080b0690013d48006080184900490880020804d2902f92c80a8741f14002a08125d10044c082800800bb90af8c081700c5020000c0502a8009608023c50204a4803c64963c00281031dc008405064c005a08715b50000488080080010d22472882f205ee54004e0cc64800129889ec0026084478005a028d2c00100800b2d00174c8054b173ec00ec04e1cc00c60f91d801607561f8004a0c6614015a08051d3001d408024080831b000ca8800e081213f00022480760800d3d00819080da,
  0x8000fb01bee8805408698990001508006128c7c00180804cf300edb480120802ecd004470800808007bb28f0c08052080014b11493c807802619c003e08054fd00dbd080240c6b480024777b600006dbddb4003608176710023d8806a08012b901665c80142b5df4004012c33c0036081c9c90000c0814620903c00d20801b41004f3082f414a1b802e808001190800287029769025e0800d2d0191cc800a0805e2b001c9880500804c67001838801e7da8d40028573384000e083a49b000340800407f128002a04473c00085991140004080025f01341c800c0717240012178a700042053a3c002495eb6c001808000470b0f4c80b074fb54003a088f4e50000c08092080e64001002ae4c013e08000ef133980825e080771d00141c819e08004cd0238f8805a0817ca100180c80da02c060005e12867c02ee7e1a2800960ad0640036,
  0x617b8012e0cb7ec5000004808808a5c2f0000b480485b0c2c004232b2a80006082afa90005c4806208080470130a880342845e0000e0801b4f09cd54802439a964004608030fd013950809c080035f72b4d8822a05246c0018080019131024480663bc15801d408000e902a400822808032f901f8b0812c03c0280058080010f08001990cfe8900d23fda3400060808d5f000a3880060800065035a84802008c65b900005c80b402d73c003c28124c007056f0ac006042de84002a02f298006608009550047c4806c080565f0209ac803808d4cd7000034800a0800cc72a339080020808db5007c24807c0812b3b0005ac80e612a0b8002209f3b40066080020b25bf48801eac1994004401a87c002a08004456ca840805ea862dc00180801c55150b34804a1634c0021a0800f170038f4807a208a48017e080428500053484a40aaf9400561fd5480028,
  0x3880800840809f610021f0809208002ef01502c840e39ddb0002408043e10082d8801c0800043080017f10b931002008001151dff908010080064d40a5b08078080038b08008bf00456100020801aff02983c804c5aa91400060c07f800240800af113f650803c0804bf7000528803c84fe40004806321000440801bd90da458801e39d384003a18aea8002408342890005d0800e080051b014a1c800608006f70afee8805a080e9e7000c14803008142b100121c806402093401020813b29000ca8847408000b3080030508dcc1002062fc80004e23f9ec00360ba008007c08001250800209017281028402cb48001e080269b011834801c08012290021848012936060000e080007f080033b02927d0010071d84001a052af0006c0228e80066034a24000a080896300040880a80396d800080800a67097a68801c454320004208041110017dc802c4f1f5400e80fe934018805e06c0046,
  0x40e68001c89f760009606d43401020801f9d00cff080720800cbb00f75c8006212ac000420803491000b6480ba08000a3c78be880080800377043ce88136080446f0035dc808c1627c401d80800679585c3c802608004a3603c98801e19174400343cb9dc00a2080006519a31080c008018b900111080060800bc300198c80200809deb000f4480120800035046d20805e02262c008c08011d1001c248100066a44018603cf00024c080258d0249d8800e07d23c00480800e1d2e7ddc801e533980001e080a0db0002748028080909d004df4804e0a9338012e080eabb000184805e0800de500444081760803a51004714811408000bf182f74802409fbfc00120810505004cc080840800de7002e48801ea2ba1c0040439a340024080683b006024803608057ef00466880200801e3d002968802a083ba590006c4803a086c40002a13dcdc01280acc3402d408003b300a824801e,
  0x80230b0c281880280803199000858803219d8ac003a080009d0d33b08030086defb0001b08054223f98000807a918003a01e1bc003208007ed3204e0802a08016c3001144800a08006f7008598805a090024002008075890025ac80a6080016f0115988098080030506d4488028080396b000e8882e808011c5010e48829008007bb487628805805cd180018081090d001c08808c080385300121080c404c6c8009005b578001e879c840008209c84004e0804c570007c080880802ba5039ff080180b538000020561bc004e0c4960001608001392792dc803e0800c2f008218802408002a50130f080c0080d98b000370805e17313c00da54e00000d201dddc01ea863208002a080016100fef48018d4e404003c21d43400682140dc007e0475c00162080025f01b6a480c4055ca4005008003d7099524806608c359f000028812c07b7f0000c,
  0x8746800f046e7080024080040750a0f080080396800018080a5d9000f70803457a8d80072035574001a03b930001c2b14a800140800b9b002890801c0810bd70007f8801e0279fc0008267ecc006036e5240082080359900f40880240f9ba0002602744c0052081531d0002d0803e6fd8a4002414f7c400600801183000e0c806c0400fc002808013eb00fe64807a022bb000043348780032080562f000304842608a638009604c1bc0012c2f188000a041e5c006661f3c8002a026f04001217c730004a080030104076c80dc05a96c00ba08005b300ba90825219d4cc002c0800b1500493c800a12a6e0009c1a5b78000e044594007e082bde900047080120680d400a6080058f09fae0804208000c71c886480386799cc010202412800240847fa50000e081d4,
  0x80739f010870802401ec3800460801e2500f2dc810a84aeb800cc3ea1d0004e08104290006bc80520b475000780801d99000ba0808a1eb934003c19926c001e08000b50800137209d49000c080035b1fcec08006081443500012c803c037e9c00260801529022c70833a0802cb30009e480d2080890b0046f884f205beb4001e0801393003e58800e0806a3700047c8010081a7590000b48026082b4c3000250802457975800060800acf14d584800c01c3b40024100c1c000a080006703e0e8804a04fa44003a08001c9080020900ae61000c08007730072a88026080089b00350c8012079f8800ae17bd3c005a08024d9002f9880460800139014994817a519ac8000217020c00f6124d380084db493000526f927c0362081b4f70006c88226093e66700000c8006080388f000ab080420802f81001374802602c0c00004080658f0016388008466a18007208006a11c59ac8046,
  0x4d5194005a080d7a100010880181497a800a8285618000208039fb00046c80c608049190058e8826a04a3a400de080028d0238e8803a08004c10046748264080125f2499248036081f7e90007e0805408664030000a8801a08023090b9a94804037c32c0110080006b69184c80ca3fba3001f209eb74000e7ed810001e080045d0266cc805408067bd0010848022082a94d0004f880320800a61176314801c03a23c002c082a9eb00005c8010046adc001e080006d336be8803e0801b4106b7a4800c02b654002e03e8c800264b1ebc001608000df018c90803e08131e3000a7c80461b6a6801040757a000880225f0014c3c23c8009608019cf00673480163bcfa00080080003d34c06083720803f650014cc801008128390010ec800608003370092708012080193311052c80020803995007a98801c470f10001a082ca3700016c805468971c0030080166d0041b48012,
  0x402d44003c080514700d374802a0800065080014b06ae01002a01a12400663c8d60021808003a9037a50812c08001150111988028080976f0018d88054100002f136ce0802c1e0608000a0253ec00360800cb567d2c88050304a78002478a420006040cc60026a080615701a62c81681cc99401e6296ff0003408001b11a605880140807075007120803a16578c000c080022302ddd480304625ac001e0409f8006608001b708001eb02f36500540316bc03aa2591b00012080040f005e9c80640af5b40012080081504cce0804204641c0018459e04003c081f6c002c07aac4001e080463d0009208058080009502463080120829fe90000fc80180802089000c9c801e081320b00012080080255d000780559600030638780000c0801763000ed88054043c40000a0801c2b002d9c8018080e8330004a48020080128f00759480900808ed3009cec8040,
  0x3ec5380144080033d2b83308030080706300033080080800653aabea080040304c800080e6eb800de1240340006d38c4000520800427040c8c80b62000007301630803c0808f5900a0e880be080007103c9e480c608085db002b5080840819cc30001088026080336b00059c80100fca5c002a08004cd0dbc18802c0498100018809320000c02055800c00800a930ef97880160891223000024802c0802bfd0008bc807e0806a4b0005a880ee0bd66c008c082f92d0004dc80ac08012410a296c8176032210019c01cf98003e0252dc00be0804c7f01bd2080c808019ab00e21080460823f770004d4801a08000a708001750962510214b6e428003c08000670818d08078080353b03a9808008080236302587080843723c8004613250400029c39680042080023300cb6c806608001990edd28808e4200e400423e5e780090080015d08005030197e900080803fbf0203788054080366b001e708022,
  0x8004cf0b80d4803e4b5380007808004490afd30805408006a1003b188046030cfc00600593c400c605df90008c0802da90260f8803408001671121108038081d9b700046081068f2eb400800800935001fcc82ce08003fb0cc6d8801808004ff003798804808000250800745091ba900060800097058fd480864a9fe002ca08072170007fc802a08002e302d0c88036080023b009e3c8024086cd85000154802a1f4590009403310800b4141ae000440c0ba8028e0c62bdd00000480a2080127302b148802e05b4dc002a080013306ba18804808002a5024828804e0831dc90000548006082dd0001808000d325a820801e09e13c003e046748009408602db0000c080980fddb000b808074b7000a2080480801537000e1081f80803fcd00fae08284081add7000548800c0800f25084800804e1e3a1c003c080010f04819c800402d00c0024080011503369c809208001c100a7d880a00bd6180150,
  0x8001c10227d0801a08001cf2a9064805e0804fbb004440809808035dd037e50805808020270688e0823a0805d0b005cc4815e19aa10002e9a1c4c002c082d5c5000484804e050320001e04f664000a52323000900800347ca7a90800e081565b0027448018080f8d10006c4801201b58000700800abd04f3e080380801163006890800a0801c190024e48188080332500472c801608021c7003ea080c60206ac001456ce94003042d2bc01800805cc3000cac801214b108001c080089b00405081100800419011f3082140694f8004e080f8dd000b7c80664355400014134c98004c1e4800000c0800ac126f3b8801e5d1bb4008678fda0004e08028df003bb4823a08005290204b0802a492e840088081f1dd0000b4810e08019810089d0801e08095050088a4802c089e0bd00002c801c080733d000354806c080137b23ebb4806608020c3038a60804e08cf64002a6100b0005a,
  0x802069000f6c80c818b6fc03de0803d85000508811a08001910447dc80e405ae0c0006080128f0456b08036081f09d0003ec8016209b08001408281330009b0801c085d1e50000d8802a01b7ec002ac1d91000320801da70b99cc8292d453c8001e06e67c00361ad9600006080b98300038480669e1e280044ad32c000046abca8004410af5000a00803023027030802aa5570c004406a364000a7e3f00000206aec40004080074504289480540922f0b000024804e5bd970007a39d64c021a08021970569288258080081516c038808008063c500030880040816e410008d0802608e6db30000148018080bd590001c4805a08002410431e0801e3e483c003c0800ac11d928480181a009c0108177614006c0804bdf0003d4800417f3dc033808009d9122944802e080d9eb000300803008004cd4ecf60802a040a64003605a7200018,
  0x80017b036918826401dc1001da04854c000c955344000208000a708000c50763c100a6b7ae24000615fe5800960801d870217d4801409d9c400060802a730386f880b808001eb009798800e080185500ce9c8052219af8002c47ff000010080103f0c8820800809d450000602441c000a08012970eb170807e0800463080089b00486d00120800871512b50802c080b213000e688034724650000e08003f5083e9c803c0372ac001e0f9200007002e4a0002629c20c02460801ea1095ee88310097593d000018804e04e1140320080319100272c801c08001eb49479c80146b3f3c0022080582d0005b8800608005cb080079d00378d000205394800821a805c00480802a9702724c80260800bb9003f3880c64d083c000c08004bd432314801c080163902b944803e15dca0002a025e4c00240800137017354809a08332d50003f0804a08006bb00d48c802401b5fc00b8,
  0x8003a10055e0806e0806421000ae48072080443f0004a080a008091670015608092033dfc0160080010701098c80440b4cf4006a63fa20001208013910012cc802608003f5014f50800c0801db712eb1880be2f67e4000808144ad0000dc8012087159700014880602603f8003c08014b110355080720800dd376ad8c80420802ff500f9f8807c172b300018080068300be208020080048b12d46080306800002a89b8cc396082da0900008c812c1106840018082e73f00007c801e0803d79000a908054858b38001009a5a350000188042085788d00012c80187156a40030022284006e2c9e48001008005e7017b08800c080010d03ab6080083ff290004008ea10004e080215b06bdb480aa080016702f4e082a008118fd0000e08006080d5c70002cc8052941b50004e1027d4004802432400020801c1918e7808028994a70003c080465d0098b8803890e78800340800007ad08e08084,
  0x802f290005d080240800167390b88802a08006f1002f948098080232700149c8024080021d2b359480240800f4301c83480a816425400842e853c021a4da5b8003008002f500e628801e08026cb023ba480200e08fc002e044fd000365cc9c4000633d0f8009c136f2000860a82bc0222080162502801080580800665235620800602a72c003e08005576a02e8819e0f361c0102080636d0003f88184069c30002a08081b300b46c8014081506100061c802404d11c005a0800e172c0b48800a03e67c0060a77ef4003638000036028d8c04259bc8c01b8082e5cd0000bc8060080012508003a101304d0034a76b14004e080b43d000d2081da060eac01fa1a10f8000a0828efd0008ac801223f88000c293befc00060800883003ad08022080823f00237c804208076210012188020080b9ad009628803408005ad01488080b0080095f0134e0800a080bef300924c8096,
  0x958c64005a08012970bc888800a0800ffd005cac805a08000c1249120800c08002dd0348788108020ef800f0ab7578017c0b7820003a0368040378158e5c004e3e23e0004a080042504873c80120800061d44d8880042fb1a000080a385000100804b490129f080ec080103f00bc388028080be0700121880240800029506f40808a082c0a700051c802008020b902f3b4808208000bf015978800e0a6fe4003c0732a400060800c83007fa88012038f1400063e8108008a160bdc014208003e543b78081b208038c501e38c82327672f800f808024af01b75880720803be1033c4c805a03bd50002a081281100347c802e052f8000aa08025f909cc5c803a76c8a8016a0354bc001e1ffce800220800f4705d0248012091ec0009c029268002408002e31d6f40804e0a3eb40012100000d0800025564001000c3e3ec8001249d07c002a,
  0x8013f300803c833a080063d41208080b608000c708000e3025ff5000608004fd1dd3388052080002f083b44801208001af08001d300c841003c3b5938002408019ab00408080240cd1b8002c0ecda0006c082f4bf0000688288081ab550007a8812a3d241400183da3dc001408180a30000f4806c08017e90cc0ec800408001250134648008084c2c00820a3b7800500800f1715b16880460800115754a648026173860003062a580008e0803841012444808620b118005808012bf032bf8807a05aff40010081f0f10001a4825a01c7e001b0082141900008080be2cba34004a08006dfcf0d10808e08022b704284c804e1a00e8017641fb0c0016081236500012083500800359008800801e0800985209bf4801208002930060e0804e2937ec004201a780001c266b38003c07a130000808027b300eec080f40806f530002b880aa9a2f4c001208002870c14608006080134f03137c821c,
  0x8001cf08002bd007d95007808008f90375fc80c601d628007a080037300f79c813e9f5128001208038530735a48034080017b195a8c800c08001a500f9cc8012080002908002331a04f100360800eb7004f44801e08032c902533880a80755880122a68224030a08004c1554c408078325b90004808019450453c0803e0800e9502215c8004390414003c08000ad08002b301b56500b408007cf00426c801402ff14004c5db79c000802062c008e0800d0300aad08008143ce0012c08030710072988052080027703765c800608000df08000ef0b2f99003c08001997ca2e080724e8a6c0024080008386fde48032a7021000b408030fb00714880780802bf3006bf8804008004bd009ca880a4080006708603080100801edd0077d0802408002a5005b6880a40c8a80000a3d8324003608004ff080a00811a1eb6940062080247f04d15881e40800641149ac0800808004b10ad5708028081a5970001e0804e080017b080043f037efd0078021a4400b0,
  0x8148130000dc804003150c0012081dfd1000750802a10ca94003808007cd0076fc80221f4688004e099330f00000c803e080634100c110829201f7c4002433744c005030ac84002407d75c0012091298002a0800a852283f4806a08003f1163b90807808054d10010e0802a0802bcd001d94807a08013930d8d18802e08049550094d483d408299710000dc801c08021e50910a4806e50e28000520800071080025703fa5d00080c82dc00404308240002080580f0008d88022080327501df9480600851c7d000114801e8f49d80078080534100e0b8806c0800133117fc0806e04a5e4008a0800d1f02b9308016b08914006201c8e00070081bd45000180801a39cb2c01aa1c934801f81d40c80010031d28007218c06c00182b3b24005a0800d8d03efa08062158bdc021c0e3ddc002a8bda5000301ddcb0000c083e48000a,
  0x3157400280800b1b3e054480260800a3d037f90804c08f1d41000018800808007b510ce288058149bc8000808007551e6db8806a02b6d400b4080029310521c800608007790de1208002080022d010c6c80060801bd70036d0800a080252703daac80020805b1f0066088046086a9c0032080023308005d1009449001e080051b002d8c81720353b800620dfcfc00fa1211d000ba0801d35005afc800802c93c0160080fc01000144814a080321d00acc8828a08084f7009be4819e5df308002a02173c0016080012502e5a880440823f6f000280800c0800c610b1568800608a6d4003407902c00181757040012080319f00426080086c9e90000a087400b0000b480140e2cfc005a99a660001e29a4b400a2bb2da00010051c00001a5999cc007608001070638a080440571480426055c0c0028029d0c001e0805c0f006480800c0b1108001a,
  0x22198000408003130370b084a6093cbf700001c801c9336cc00c00754d4003c0800a75019a7c80620803701003f70801812d34000180a26b0004c0239b8003008000c710b4f88024c9d3500086046d24006c19904c0078873ee400400ba69c001a08000e90213b8800a256d04004808000670783cc80565daf58000a9e63f4001e02143800020802ab908ee04808e0e9c8800300824697001158802013e838000ad6d43c00240803f41000ffc804826c3ac004e0800b5d006660805a0800f5305ac3c805c08000471e053c80fa080074f080085d002d01001208001df10545c800e0a3c4000a608248ff0000fc800c4ad0e4006e0801eef00898084366f563402c008120d70001348010694f8c00aa08000e50324e08036025fdc00420811813000710800c08002511bc1788004080057702cdf08042080034702d5dc804803c9b40008,
  0x8039fb0059c880245114e000160891075000054802608004c1005bb8805e0bfa9c001808079570037ec8048080045501cc1480fe17909000b40803df300077880280800a3d23a2b8805408071f5000570802c1d1718000c11e7e0001e15f584000a080008b0800419023d91000608005fb08007cf004165004a0803dbb0091908018b49a00002e063c3c007e14d8b800a403cca0000409d90800020803f370156bc8052c08490017c06aaf803000c23080138080046300e42882222eb17c00880800ce5007494800801e61c000c0a717c002e18489000440800907083cd880c008002e79199e880484317e80034080073700a4d08030b61e10004e0800cf7012da4801208007f702b47080200800fa7248a10800408009c70e8158804e0802c770be1ac803010a87400180856a9b0001148026099f500048032b0000940892899000108806e0bd80c0222,
  0x2c9ac0014090a695000014801812ec4400240804c57000b2c805e08001af172f0880b00802f29001b58814e0801d1b00849c80f0651ec4008008002ef05393c806403a8fc010a4254e0002821bc100018042a2000201face000965c4b240024298b8c007c09d9e6f00000c806259197002c20835b4f0001d48032332b5800600804207001af8806a080555b0023dc814c2e394c0168697cf401ae08005e70b3190805c0801aff00dd78800a56f7e4001a08024b500d4308046080163d1ff284801e080017f03f04880080801381001708803c25ad2000460b73240006080403101657880680803f650079a8802250d93c008a1bde60008a0807f61000ad48108411da402e410000ad09f9f4810208006793deeb080120c99789000004800a08e88a7000018801e042bdc000e378e60003a05733c001408026f500c2ec82980ab48e700000c81d6,
  0x18b4880004c993f0003c085bb47000048807208019790192cc80f20a22b001a8aa28c00350080028d0a376080dc12a66800380800b6f352378800408000972c3070806e3facc40078bea9d4001c0800f952865cc801293e8980014645ee0000a0737f400020d4f08001c08011ef18d9b0804808001c90800265013ec100c80b9d70009a0804c73031eb4804208002330800683008b3900de1dda5c00ce0efde000ac0800043080042d0d4aa90062080867500406c8004080241700a4f4800608012fd0ef7f080200800de71a3510809008013d91162708036080ab19000394810811b4d4003a8ad86000020800f290213ec8060080468b0010c480be080016108003e50164a1044c13e658000c08025cf01f810803c25325800043272d00050080395b000610802408155b9000118801e21f91c00acd4013c0014080244311d5e4803008ec3ef000014800c08153d100064480a608001bb08003fd0098e9002a,
  0x83c8d500003c889001b75400240801b37005e0c80220800e4b017130801e165a2c0048080736101d54480120800cfb3941a0808405a6a80068058d78000c08005cf08db3080821e6dec003e0cd090000c08025f90010288024038f9000700807e43000270800608092d7003414801408001511d353c801008021f10f14c4800e8b34c0006004d6800120080aa4700cd4083960a765c000a0800191306600807a595cdc000a285048000602433c003203254800400800a6f00cc18801e03d1c40042113f88017c0800269050e9081aa03b944009408177c700059480260800b47007378819839e4e8004c08006796ae0c08054080064d1c2b58805008007ed030cb88018031558001c08002cf008070802c0800989029cd8803a023754003c02d15c008c01c1bc008e5c419800420800d8100378c8078b7fe1c001409c21af00001480d2,
  0x80a18d0001a0801e0800d016a627c8064080bd9d0006b4801a06a76800100838be1000078807a081159d00037c80100805afd00101480420801d390027f0802c0441c800ba08dfdc00463220380056058304003608003f5004000802802fd30003008082f100057080300801ac9010590801480d33800d0458ef8023c082572300023084420802e030858cc803c08000fb080016f021ffd002c0812b3f00115c80100aad840084080863f00b154808a0800407046e60803208004eb132914804005e55400621b5e880006068944006a493c3800447a2630003008088cf000370801808052ff000880800609831df000014803a08000e9037b00802a080103d001a7c80140800185469b1480040806fb50009cc801209d9a4f000018801a08004c702ab8c801828e1c4001043fc4400205902f4000408073df005ebc804e0801c2d061950810408019a31b969880069eaf940048080042d875e9c8028,
  0x805ad30013c480124a3e780040175cf8000204463c00e4021cc4001c080076d0071ac80145127dc001e0800305044a70801807f0a0003608025cd000a1c81860c6e180082081647500024c80060578580024080010f132630800e0800185015754801c0804f49021dbc80ba08051f7000eb8807a28ed94000c070f640058080131907dfdc80020b0f0806c0080092f005de88064080022300e4c0802a080223900408c80020800757984578800a080aa1700842480141e2a5c000a74d528001e080184d13c6a4807e08009557c6e60804477e61800040800827004530800808006170cf1c08018080081501af5080400a3530005a03105c000c0844d890000b48084084b2e3000354802008601c700016c8022044928007a0800199139e44806402e37400140bdfec00b82fd48c006030a7dc021034b6fc03a21cecc0022a15ccec0006,
  0x808d5b0032e880ce065ee40006080427d000dc081426fefc402643a9b9c0026052d08007012a4880182080062f12730c81c60801bef0053b8802c0819c450000e0800a0802d4303faa480564fe220002e0beadc0048080b2010001448032080944b00ab5080780800ef905a02082460803341000bec805e0800b57307ea880509f96b800520801cf30007bc80140805da9019d0c800a0ca4b80032080213500238c8052084f51900009080203818b0008207f9bc008a100001153cb0880320806b7500031480521226d003980816655000100804c08084af0154c8802c0584b00058083c175000060804208075b500270c802a080202700106880440829dd1000800806a080135d02f1cc834223e578009801efc80072148bbc00ae08922800462bfe84003e6345700004b32278001a02ab0c00180807b3b000d4c801030906c005c0468f400a8,
  0x299eac00300801e1708ea9c80be080074b004de88038083a71b000058811a08007eb3fd1e4805a541d200016080003b07c7648002135ad0001c0804d050007c8801a0801ca3025204800a08012230905d080ba080099b003c0c80680f185c00160800c6d04ec00806c0804bbf005fe881223d936400042e35b4006c1b4e3c000c0ee4c4001a080018d00b1b8803c7e49c000b4a466c801ae08005110058ec80aa080045501cac8802e0800083080028d0e82cd005a08223a5000eb8813403ee300048080745d000b60805808b266700003082d8080079f7d3fc08126083bab300005c8088614d9c0062080042d059320802a08000e502ff44801ecb93f0003a09a318500000c800c0873b1f00003c80120287a0001805595000805abdb0001c080132d001f0880240809575001530801408037f7000ae8802408612ef000140804e42b644000408024bb000da480f6080020b0273f080e608037c900550480be,
  0x43f84001cca7844001208001a5130e008014025868004608000bf08000d31590cd001432bd8c001e0800b5d00fab8800a44d00c0006ca3ff8003601a8bc01040800df3002254847a092334d000020824c080279d004208802e080060d0b4f0c800c0c51fc001e07db6800980800133080030103a079003002465800a0d51a8800080800dcd1b7f58801e080916100030480060800d1306e1b08006080267b000d0c801608017e1000d08800615efac00242b1304001205fac0004e49724400ae02434800082a8648004c289fe0001e05358c00180fd0140026080eb0900084880220800cc7002214804e0801543057d988026081db2100026c801608032f3071730801e02d9cc0042060b1000380800b6f00e1208028080015d08004bd0108910006081021700021c80aa1e75d000280803eff049f2080b4080aa810010688156080007f22245c837808007dbb66b748284,
  0xd1d57c0014080230b003f148018a43c84007c2b5c54001a3dd6180022280c14007e08caa0f00001880022bf4e4000a08001070134708002199c6c003a141b58008008000e907aea88004941c70001e0d7784001208014bd1916d0803c0800301037a28805a086441b0000b4802aba93f0007830e700002408099d70001f8802a080003b1893cc80143a8eb400460804283001b30804e61779c011a0811543000960821e08006410070048052080068501440083f0192f60001e080026900753c801e0b2f3800060805d470009cc802002038c000a080038f004218800c0803497002790800808012710469608012a74c94001882c30c00ba0d9d6800c401edb0015c085836f0001f8800639699c000e15b4d0000608055390048348006b9aa8800181b27380090429e780024080b39b00994080641d0958000e,
  0x85a2a400180814d85000b1c805c0803cf1000dcc821a080a37300c060823008026f500c28080661062dc00282d813c002408914090000b481708beb5c00463278d0001e086432d000024802008005fb0180ec801808013eb000eb480240827fa90001f4807c08002c500555c8036a36968003208107990004e4800a276720001a0802cef00226c80c6080075101c060806a1e42b4047a4684380240390cd80014d6673000464c011c00185e2ccc001e0800b99028bd880080a4848002e595a1c0036082c2930002a080960808ed3003f3c8032489fd0003013f5100004027e880012647d9c003205996000600800c110a3ba08066082d90500071c801820f3cc001c0800d850017c480560800dd303ddc08066067714001208000b508001e702e491005a0812d6f000a4c800c0800581352bf48058080d8fb0002f487d605f19800780807e2f00bc188046,
  0x8001bb0e8704806008004bd0849cc8050020ef4002208013670da640804e18daf4005c1bea4401cc12006c00a8081b389000174811607c1780300080052f81284880520639fc00d408004b100613c800a0b3ec800320800347009af4802808000470800071082a35000208000e5010ac08024037618007c0800757149d008018ced3f0003c080ec4d001488800676979400ea080184d0017b880920807967004b44804e080a061000238802e815274019a02004800dc080058f002d30818208001cd008b1c80120808dcb00a7c8800a07e7ec00246d6c8c006e5caf70010807e700013208180d700050c82820804a89007198803408014e708b230805a058614003c080f4af000f5480620b0cc000342ad218000c08000170bb2c08006083703d00012c800c09065400d2814f3800260804115000ab4801c08003b300fbc480140f32e400100838a0b0000848018,
  0x8070ed00e8608018080380b0006b0800c0807a050075c8801845d9d8017e2c0c7c004a3c3e1800c40ca3500026085aa8d000194840608c427700001882e8080007f05263880e425f9e00054a605d8000808011050023f8800c077e1000641460580036a8c264000c08029d50177b480180aabec0032a84270001c0800fd30102d8804802de2800080af268001e053e84002408026dd002c8c80ba08818870000e080540800bc393b248801e1099cc002804b5340074cb3924011408000b550ddf485ac0802ea30078c4808208001ebc99cc0803e0802e03020f0c80468193a80032022174001c0800ceb0023c480145695fc007008000a3080052f0185f5005408001d3023a54800e8b6c1000fc08594df000238802e02a954004808005cf00f7ec801e08009eb9a5b70800608beeb300006c802408004450094a4801abc25c8000c08008292799108016,
  0x170304000208026d50041f8801c080051b00ab908048080085f048d808030a09560000c8cfef8000808a8ce9000028804808000ad35c158806c0806a070023f0800408002e702c2c880744d6b6000363f070c0046080040911a5e88036042384002a080026b0172c8803ca388100050080abd7000f50803408008a503ca38801e04e6cc0030080038f062fac805049bfc400d608024b5053880803608040bd04d3ac8024080008b08001eb1ccbb5010a08006a3003868803c0801afb1e2e40800a08002a1221e74802a080011b2069b880300debe8005c0324400184080095f0027d8812e03059c046201f588004008006f115dae8804801b5580012080add100018c802408004fd00a8e480421d4c78000c071b80000208001df0107a4804c0800ce502b7dc8084075b64003808000fb032704801026445c0024100001708000b316be95004a086f93d0000b0807c08007cdd9c7e8807e08109e7002934800e,
  0x82768300042c801808023e300327c80620800e7d001040800a08002c5151b84805404104c0306094e1801580800151080024b068bd9003c08031270107b0804c86e0f80002aec78400360800a752b76c880180800acfba566880d2065c74002e4c6278001e1d03340132aee77800500802c87001b08805208980b900008480261a6f0800300801b4f1853488004174780002608000e9020c9c801601ab3800b60800c5f067144801c0217d4005a08007cf3d29908020080135d2e5ad0803c0816375000188803a080115900caec8060417264001804b3b4000808009430516bc809432649c001a080007108000d30210590012080b22d00223c8066081131d0008d880a0080246b001e4880e60cc52c0096100000b4766008774120a18001008008db57e5c8800c08001cd526b60802a031be4008a0801b25040998800c0807beb000720800208046c90136f480540801a7b0ab2a48022082c5a50004508012,
  0x550af0001c084ecd3000048800e27c5b400480412b4007c0800b470601d480184fc134003eb5ffa80042080075500238c800a0593d0002c199478004c0802add039e4080260803bad04e0f480041f3fa4000c4b7dc400420800c5b2f2fb08002c5c47c001e0800fb302c7508078080229d015560803a088151b00003c801e0d6830000e10a134004c08033f101f374800e0800359055a2080a6080a11b000564803e691808003a06a3740134080132d0033dc80a608018d9000b1081aa080039786228481760880d000a608029210038f4805008000a7080011b045fed032a0414b000fc03417800280859395000108801a080089b02073480220800329350b508060080191b0406b0802a08066e3014244800e0802be7000ec0801e4f15ac006a08000c708001cf1b4d11001eab9fb400b408271310001a4800c0da40c0006080a4c3002fb880540806929005ac0800214fd040004,
  0x8018fd000fc080063d7a3c006208705c70001f0821a080dcd500012c81ce08002955342a08002094ea7500001c8006080019105591080122c1be40010173ab400744b9cf400701c2ef4004e1800d800900212e80014033da0005407689801d86a13280020d1282800600810d210054288022080006b7e2e5c80020800de72663008022080023b00a32c805c08013f9009a2480902db1ac0204080002908000531987b5008401b6dc02ee7fad68006c08b1f3b0000a080160865657000174800608005ab167e0880180800f2508de58805c09bc00003c08001af017c388054180fa0000c0809da9000b68807c0fb43000960c3c8400420804a7d00492080cc55cab80044080337f003a008076080013304581c802c086abc005e08004c103e40080b00907849000020802e0800059145f8c802605622805383a2eb8015c0f1170003e08011a10047248042,
  0x80760f00064480124fc270001208be19300002c805a08017cb2125b8800408007ed019a10800808136c9001ae080480aacb000063585d400c444886c001e08072ef00f48083020727fc007c04f17c009c0cb4240102926d4800083013580012050674000608094010009088018080151101a8a8806408070bb000e7080500808f8d003eb080728a10cc00e208000890301c8806e49292c0082b8405800c0080220f01eac8814aa6395c0032080169700181080300805e2d025550807c08a0273000018836208030ef03b32c80160800b930417a8800e9037ac001208176390003b8803c095f02b000010800c0ac75a1000008801008008ad021c7880180e9aa8004a0816c45002e64802a08016af004ba0813e08051890007c480d20804601043600802e213354006c08151c300039c80841284240074080015b0265fc808e08051110006c081529d2d6c00d61107300018,
  0x80044f0036408022080018d2e7874801a0801b5500f5f8800a080493d0016a48026a6932800060809557001ae4805201f608002608001b70563bc802a01c04800162a6e34000c2005140032026d70005e83288400ce01d638001c03a8600012080059512c924806608004e1dcb8d08074037ee800420800047080009d7064a50004080098f033744809c0800dab1c5b7c821202e8a0038e08002a508004d50092ad013a358b1000180801475023ae080a204e95c0094091bb4d000024803034ee64004e0800f430157f880360801a7b0011dc80262f83c0000c08009ad2b60e880c47735200002297f5c00163b2050000c0800f310725288018080057701198880204445a8000c08a1a7f0000b08042055484006a02a858034208000e3071cc4819208000fb00ed3083f001acd0003808005570032808022311d54001808000590800089bd3b7d002008012c100473c806c,
  0x8c501d000064800c182d2c0058100001f7462ec8086080006b034790805808046c9001380800c080baaf000318804208000c708828480440800f6b00b17c8064080048b0074948024c4aeec0062020318003c01cb70003008068ff004790801e5f45ec003a1f9800004a403f3c002e080021d0800287013ef1000e0801ae3002fcc801c029bbc00300800ce5002d6c803e2d172001f2080501d000d5482b2080d685001c88800408004cf32c070800c0800b2d40edc88056855304000408030c7000714808c0a62a40292080f4bd0002e881140971a000b42debf8000e08253d500088c8016824850003008560e9000030800ca8be680012080065507e1a4802619f3e8003c080001738cc50800c0805cdd01ab4880120807781009c7c8004080026b056034800602d000002c1e3f8800360800e5701c8c480a608012311706d0821c02fbf80452080073708ea4480ae01f9a8003c,
  0x80079d05c66c801054b6ac00660347880018080b8cd009d68807291536c00060803bd100ad88804e022e3c001e126a50002a099b0400184e216c0042093eaa300001880120800b5103a404802005a61c00220b62e0000c080026500caf880260e1194002e08011ef00d86080ba080406d001f2c809e1fc990009c08000b302601880400814f53000f18800c0801e6d0358e080120cf6cc00246d470c0026080694f00b0088028081bb5100019880ce0bd9f401d808093f7000744819a054d5800d006b298000624f51c007208000e91392a88006032c4c004e037c20002008000fb01dae08064080602f01d2f880540b7f900090080032b2fc8b08002086464009c08009490437ec800c08014590be0cc804e0431200028caf8f000900800fa3041b5080fe080199905d2fc814a6bdb2004e401aa18006c08001fd009480803e,
  0x74fb68000cb133f0001e0b51c4008a0800ae73905a080143ef6c8006008000fb3d049880060810f61000164804e5889b0001606b8bc003c08dd8c008072dc94004e0875500072117ecc007209c7737000008800aa4499c003c08016f90ad7848020285ba400660fa8b0000a5d8a9c00123fd3380018080d6c7000fa88090080048114aa38809c0ca2f0006218b34400ba080024b080026900875904bc0801ec7003e8081560801241067184804808187d900122c8010080021d14e8e4800c0801c8d04659c800608000613f9900807a08003970168dc8040187adc006c08040b1000714801e01d958001a05d47c00421c744000182a3cb000640840bbf0000d8804208024d700116480060800a8b0063d88066081a8c018e08001190c355081f20803e7704c9f4831244ef88003c081120d0001d08210021f50001c080025f0b56088002,
  0x800b031b1358804e0801e4d0058fc801e1914a0008413e428007808006f7ac6d3880280800ce5033d08805c266260001e080029521694480f604b2080022087e7ab00002480385c757401cc08c01c100003c808408083330144b4803e0801db700aa1885b2080008345359c800a08210350003f0805028b350010c11aa08003208002f908005650072c5000a080047f74b44080360807b9b00318c800608000ad029bf880200800e2766e36880120240f400520800191022440800c19c6f8001803a5a80042080af6d000264805074680c00d6080010f00f288802a867234001208010b12498d080a4af067800460b73840038253184000c0801a93015fa480d63919c80032082af5b000634802e0807e01011b9880546e88c0005608b9e91000014807808fa5c0016069468004411acb0000c1e116804c0080038b0287b882c0080266f005ab8802423be700004,
  0x858a350000d080104a4e700084059e9800140801537095740804e3c0e6c003c080031d065d048052080044f003e5880720805e7300ef94805002eb6402a4080025f2eda2481580802329043ba48006250300000a081452100198c805a9ac068004e08001e798b11c80920a582bf00000880a60800745064794819a08012791e8098801217a24400180c4f2f1000004803c0800f95045ff4802a08273e3000068801c089a2fd000060801e081336300132c80120802a9700b0408018080083fd7673080aa080046303101c8082080630d0017b88080086578f000088801608265cd00024c80c2082c4d100014880220801a2f00d0a4830812ff7c02b608000b308000e541014901f2080017b3b3bd4800c04b774003e080183b01bcd0809c08001f3362c4880222e2744004a08000430388c08054080074500d468801c6590a00012040e54000631d730003c080555b0022c8803808005cb008ae8800a0e06dc002a082e1ff0000608014,
  0x2c874007e080b53f0032b8814a2857140018110754002008041090044cc802e0b8f3800020803f3d0010dc80fc03b21c030c0808fad00a8ec800a081ba3d00102080440800cf1001fe8801e08244f70007048148c0222c02a20ec968004c1315500002080a001002b6c8058558ad40086226c10001c0800bfb01039880063fd614005408009eb155724801a969710000408005f3124038803c080640100345080480800329041400804408066b9003698804c0807dcb005b20800c080010f04c1588026224eac034c08001cd229fa480aa080a2f7000bb080422e16b40004322a4c00260f8278002808076b70092b88030081bae50016388056080763d01a10480540811baf0022fc814a1718e000d80804f09031d508088080025708dea0805a080b39b00074480300909e17000024801a4349d800240329b000220801f8500f6b4803c02c70c00b40803637004c8c818e,
  0x47e8cc005a080164f009480809608069d300051c81c4bbf4d40100080018508003fb00fa15000805aae4000c59985400340b6cf4002a08110f50000d8807201dcc40092080115f4dd5208004080674500064880680806cc701ead881140ad96003900800035054c4080700804fcf001ce0806e080303b001cb48102c0c10000400800425005b808032089c3c50000748040080006105e50c801e41fca00018080042d004f50803e3cf764001006fe64003e080730d00cb188010080009702f0b8803c020e800086039bbc012413328400300da9f40044080067913711c80220800eb9032100802649d1d4001008000a70800305020a25009c080c371002e5c80b0080385300071c822e191da000100803923000a8080360801bd900095480de5def58042e24d2a4001c138354000208002e300d340803008002b3053c20801601cfd4000e0802b330028588030085696b000338800a,
  0x8096a70004b480fa080009d080011501ab210146cae82c020ea398180042080016112a944849e08001cf08002930237190044081631f0010908040084ab0000805b06000280803e8700ca50807453f69800060806e030006bc8012082d6830004a8806608006551f2c1c801c08005cf4fe6fc80060803cbf0423a8802408001f30710a08018457410001893fcc00008081be2d00023080360301340004080136701bf9c806eb9ed6004b00803167000800800608008c3003e5c802e0811eed0011588068abcf88004e08001df080051100eecd000608204bb001520809c0801247040298801c86bdd00012086024500003c801e08000b30aa550800c07c87800420eefa4000c24e67c003c08025e100387c807a08003370229908288068560002813d0d00014169a68012c46ded0000402ee4800120800a85059154800c0325ec004201d538001208053fb001cbc8006d62d680012,
  0x800071352c80813a092a78900004480d20801ab9000c68830c080e717002e308082080d29d00020480560806f65001ae0805a0804261000a3c8252159388004e080041902c9148042510ed80022083a9070000e480240800cc7003eac800208000291aa9288054dd8130007c04aef80090334098006c08003d1013b00802a08001c10800407018d5d002a1f11180006080803f011e2c80180819bfb0001ec801e081fd5f000ea0803216711c002408001f7d513e4801608000e99186a880fc0800b6f06f7b0806c01abc800a22487b4001e025a88006e080949f000544800a055d88048c06bf7000ea0801837005634808a0800ae700688880140541a00058080229100a8f08086020d1c003009a2feb0000148030080ad45000a848060080186700347c8088080ad3f00030c8030084a341000264801a08001cd080028100a7c100240dad680064080e4c70002d080320800089080075101a375006408001f300acbc80960800f5901ab088002,
  0x831d45000190802a3bab24002e080038f01fd40801808049e50105f0806629ac540006045fd800267b326c0036054700003c0e46b8000a0800277005cdc81026dda3000185d2f4000320815c1f00271c8040062814000c08102370006cc800c08456400960800029080014b42d80100800800295063b008004080398b0012188024085da1f0000f0800e04bd64005e0bb758024808014e7003e1881c016e3d802e208003cb01a6dc82405ee564004a03cd90001008194210001b080083679c0002e01bec400060800565357f188074080a1fb000230800c8a6f98000639e72c00540bd0dc00160986b75000018800e081018900013c806408015c112fbdc800c1b47ac0008134024000a08015b500676880200802a6b077768801608002570755dc80b6080011b7abb808006b3769400120802f7d0096b08022080eb0900239480aa0800059179018801c,
  0x876e41000020806429aa0801100800cb3131ae8801c08000e945da408008080052f342f108076a6b69c0032084f51d0000e0802a08002f99a7914802208007db007fc880ae080566b0129b4800c0810e2b000564804a0af1c000b217d5ac00845f6a6c004a957940009a0800e2f02fafc81dc8f28ec014e082d733000138801408019b1003850806a082e72900027c807e08605050000c080261d038c01c00277a400723fcf90001808010c953f6a0802408021b30605588060080055722cd88803608092e700216c800e081ce9d000290800c08003c70088b8801c080411104d70080140800ddb0022a880e8043e18000ed0b94c0060080146f1bf6d4800c038044001002c034002017ddc40070a4501400c60800f0b01dad8803e07c0e4002e082c933000150801e098c7c002c040534008a0a6d38059e97c40401b807898c0078188cbc00de,
  0x59a2c005a7ddaa0000c0807ed30003e8805808007e143f3988024814e900062086d9ab0000c480480ae58400ea24d4a8011e2ffc6402045585340008072874002e08003ad0a1508800e080149f26550480221fdef8006c08009d9007f80808a1f5114000e08056230003108042080016f080026900bced002a08256010000c8803a0801aa7000aec801423c77c00720f61280042129194009c081f4ad0015948006080009d06b3f080307ccbb000fc0800d1f17298880280800de50037c8811a08020c3003c54801e08dec7100001880260540c400b8c8313c001a1306780096151b3400040800e9b2574cc800e08068ed00065880de08b5a8d00001485260f53100020cd0870000a080187d0914c480b429cebc003c180001177955c800c803d3c001e3a1598003c0800f9503a5f080380800e2106c4a080180203b0002aa97474013e,
  0x802069140220807a08002950070e4c1ba0bcf58038002aa48000a080025701c5e48072080015d08001b100e581001a02a9ec00640874eb500002480ae50aa68004407d6e0004e080002b080003b1d3efd0202623d000006036e1c00720d6d7000840801c271043888014064c600024080ca9d002ff8803c359620001c09dc080024080025f049920800608000c708003a90717b500500802afb01f48c80280886c2d00003c800c11ceec006037bbdc00506e920c003c042704000c448874001c0944dc005c0d361c0058080176301b204803e08032a700398080b24cf3140254080f8dd00301481c0369b3400080801b37002044801e08011a700291880480800665084308801c947be0008a08000b5138834832a03604800de03843c00120804193006828802a087474000225b740003402a8880074080051b125570802808003fb003a208026,
  0xf103c009a081bbd5000498801e0df6d4008c93fdcc000a0810a41001410801e36aecc0002080076d02f150800a080a28900051c80240bfcac005a0bd420004e248d0c004207fe0000722d045c003608016f70b03d0803c1a818800200a15167000008801e0800287025924805a0818f6d000b388036124d5c00f62aaff0007808fcb63000040814408084410003f881ae23a0cc0060080478700039c80120806fb50003d88048082532b0004f88038091258002850764800624cd93c009a080e08f000270825a0824b401e4069684003e171718003a0a3192900000c8050080d14100014c800c08026dd008c8c800408000ad380ea480061134d8001801dbf80006080cf65000bf480304cbf9c003e08019810024e0800416c428002608019b50a2794803006c124004808f506f000044806c080025983011c801c6313bc0096,
  0x2915e8003208008ad001a9c800620e0b800280800b893896b880120621b4009cab12b4000e083e49d0000d0807e16ca8c0006080298f007058809a08001af2ed1cc8006080047f08005650063d900960800515246864801e572a60004e08994c00480c6174000c08b400b000024804810c1340030749de4002602aee0001e50d8a4000a0808b07002490804808000ad08002c503d08100600803bd7000cc081ec0499f8002a0805dad000ccc811608006df00296881620206ec01b40803581001824810208003f5019368827c0800185482f40801acaef7c0082080327b0007f88018080245f0dae68801401f370001801c280003c080aee9000c888016022c2c000c7ec84c000801f4b4000c2815240048080783d00508480300802429004d9c803a080002b134a4880981450d8006642c7fc004ec502a0008808005ad00e9108488034780023a,
  0xcc840003c0822283000108805004a938006a080a1a500864c80080801e89136d2c80460800ceb192e58805a0800e09011484813ad6c5b0022e080181301ca8482c43ecdf4023e08000e90800359035c11000857bb600028838dd0006202f86c004c0809d5500b8d48012080220f003150800c0801e01000c1880bc08000df0454408016383ab4000802eb7400100800a6135115c803e2cf2b80018080e5210003c8805408014b100665080ac0806c67000ca880360835ee700057c808a080a60300154880268c1eb400308bf93c0040090546d000024807e0801a3f0e6bb08014080015b080025f0132290034080000721c000801808519d1000030808c3801c8000a0856f7b000204803c08011151eb79c8014030914003a0826b0032c02b94803fc083aa810005c080126ac02400a80a17fc7000014812004e7f40006bb3e800022080011bd6311c80662e2ed0001808003370066c0803c,
  0x7a74c0262098328001e0cf6fc0026800a40000a08fe2df0000248036080023918f3c0802a05c28c00240ce874003208008e1002e40805406d8c8002e08014bd000e4c80fe080004308bf4080d20801a93034b748198080009702275c802a080e4eb000188807233c1b40028186d14001e02b3f800720803bad0082d480140806cf500235c8010080c2bd0003b4800629b050005492a678000c0801a890022b0807866e040003e3fce6c01ea0a28d001e80800eb96b94a08162080031301708c80be08483df000360807202b35c006e080944f0041e0802e2efa64002408001e702603480120ec9e8003c0800b5700a260800c8d9078006263260c01620854ff500004081f208000f1080020901b4f500284fdf94002a08cac21000018800216508c004c04db5c00140800b2307d7bc801203ded0001008003fb003990806c1c88b8000c,
  0x8023c90138308012080368b00ea6c80420894993000018806e080095900236c80100806c77000e4c801e08000611295d0802a8bdd5400a808000951f656c80a40a9c9401c8aade4400220d0b3000500b96f000120803e23006ed4809608004c752b400818603aa44036c08013451bc51480f60801f010030d0812c080009d0800493046d7900220817b9100015c802a080001308002bd107ac1005408041590292c8801e0812eed0010ec80362204d000420817c95002a54800608011450014a080621d69fc002a15b878000a2401bc002a183ea0003c08008410187088114080025f386dc08042316cec0012081143d000138804e080044909cb94801405986c002a08003e52f21808048022370004c0805c290008e881767b1d0c022208071050002a880a2043d54002a0801b05023cb0815c0802cad002f38802e1c521c001888c89c00440f9254003a08012df0b517080720802d9d0073d48170,
  0x801d8900a1e88032059d8c002408004c1610f0c805a05427800cc0800655009370800a0800565056754801e03f9c000120812a8700030c806e703640001808011a10046d0802e08000b314fd0c80aa1f46e0002853a570015c05ed280068080374f0008d8806405a6c000ce0801591002af4819e080023b0a04f8833a24987c00500c10cc0046080556301f78880900e5098005a2b5d4400440800371484e14801e080030100c5308018082425d00008080461a900400541a505c00240807f87001df4807e08186a30001688086023efc0012080363500135880460809b63000e04805a09be98000802e88800f4080018d9157e081b6080001d7249ec80960f0df80020080564b0002d8807e1729c4001e347ab000e408012b9022e5880160800283006dec805a06349800362ac564004408005f304e4dc800c145b64002e0800ec35bc9808078,
  0x80f821001e2880e40800a390412c082b8080147515f890814a093d49100001c80dc0801393000d448032570ca0000a08000d3080050301cdad00060802665000780800c083d249000048806e02a3f4001008051d3011b148036080021d5f5800807e08137c9000534802a0801fd30d395081a60800fef0b52648034080058143ccd4809c0800e8703339c806202dd000054143258002e080f0e3000144804a063c8800e201d7e400b6085f55d0001b883c03d5518000a08016d302ec5c802605d938006408001af3b6d30808c0800fb563581880ded6d9a400360461b0008208004fd02efbc8062087aeff0000388006082a3010008b4804208150f70001a880420801c2b002bac80220801051005790808c0800481004e5880224f6d0400180803e1d002484812c080018508007f700be75000c50343c00189d971c000658b52802d6080263b0f515480720810d1b003f1880440800da332822081000809da5003c60810e020304019e,
  0x61ea8003228889c00420800f59410b40809a081556f00039c806010c5fc0002080067f003608800a0801d7b0037a48002080d8cd007b10802408cdad1000028800c0800371043730806c0fcb9800549561700028027900001a080cfb50001cc8012080594d003de8807e0801fe700262c800643a26000fa080007103ee2c80960800595003480802c08001e773e5188012080163905fb34819c080269f009bc4804e12333001ac0808d23007b98848008038cf000ba8800c1753c0001c08341800081727f8006c08053230006a080288239500032053dd400a00800241233f04811408002e79ab504801e0803a6700a0f8802c022250001808005571937c080fa158f1c0024080002f080025f1a5525000e083e18000a08008e91b8c04802459ea040006056700004e0800cf7022be4804e0800d2d7528088152080164f001bec8060065b0c006c083e36b0001348058080003b08008510553d500aa,
  0x144664026a0801f0f00aee0818c0bcf78004008004eb01e108800c08001cd47c610803203cc9400460800a1f08c2808008080ba5f00031080e20803419004134805402f40c004205658000aa08002656d712c806c080fadf0001ac801609462e700001880960800edb0032348018cb25e4009636df2000500802eeb050e0080180815ae700013080be3ff294009e0803079010ce88082080016113176c80304024d40054080155f009324846ad55ed800c00a5c88000408013370f1a10806e0521ec000a0802ea5022a4080140800c11001aa8801008054d1000918801a080306700085c8094082dfad000354806608003a1079d10813a22447400120803ab70014a880060801c8d0015ec800a0800d810861d880140807597000f7080c00b1530002202b37400240800223506c3480dead9b0800a808006a1005d488228598068007e08055f3004f448390080049d0c78e48116080360705a5c0804c,
  0xadb6dc000a21ce100018043320008a085d0770001d4829c081428100017c82140804a2300348c80380807dbd00cb2c804227d718000a01ab14001e08045af00a8a8800e181a9c00d8080110b039eb4808814d804000e0800107b40c5080040bbae8004a08000a7036db4806408000bf161e14807408003b3126e3c81ce08025f9002e18807c0805d5500b3d080bc08cd6800ee08001f3181c4480544ce2dc002608011e70048c8800c0801e2b08a01080100804e850130b080ea55850401a432d234019e8d07c8001a01b604006c0803cf1001a5c801e0805723002270802e1eff6c003c0802903039984805422977c000834a24c002a08260330000b080340802443108048808a080123700996c80d20802a8300f630803c08348e9000048807a0633040060140a14001208005f310b7a0807c0800b0300d4e880e41fb8a0027608008153f09e480f2a37710004e,
  0x8008cb3d687880660951f3700000c80380800a610115cc807020736c0044454f7c00041042a400080802fed01c55c801c2958fc003e080032b009cb881120f6bac0018080220f002ff48024262374000e080011500f4a0800c87ae88000a0d7604000208015910026f0800603986c002823655c001421985400ac0809cc1000b7c806c24ad34003c080d03d000f6c808c08002cf04472c813826adf4002208007b50048788018080015100f46880240d6980000e3d06cc03109e2cec0056354728002808000b54455a88006045234006c08005d50064a480202aad74004c08002c5149c7c806e08002090340d0819208ab6c039a080031d01a8c8802c0809589002b00807057bca00032039cc400543f2fcc001c080be070002f4801e0c9c6000240800a8b064a588002081c3b500062c80640800d0f022f7480020abba130000088012,
  0x82474b00007c80420debb000420806b59000e2480fa02587803741747f0001e0dc69c00a0080d81100042c803008089db0147b48012031dd0008a080033dbc298c803e02c1a000a203509c006c03f8a4000a08008a506ccf08012080217308a9cc804208018b9115458801208c28930000548038080042d00febc812602874800820804c61001c7481fa0746f001ce580bc400042fa27c00f60802795031920806208038c900c154817808220030010d480b008027af00079481425105e800840804e8b00030080120f18b4004e607d4000020ccbda9000004809c085c35100002c8010080232f0013a4801408001af0b270c804e255b60004e2af97c00180802d9d009314802e08000ef0b308880120804061001614801a0a2ca00112086de790001bc803808001b1009a64810e1057d005820240d4013ea3db90004e080227300094c803a0801a2f0037e0800c,
  0x373a800e2047004003208000490800059031c41002a092166d00001c8058dab86c001e08005f32eba8080181973d000383a02a001da0807721000b448162041e1800169c50f40036084ff00068080464503dc00803c081a785000238807c082a667000090804208000c1080025f02c905007408021a100aaa480e2081548d0001e08296080029323356c806c12e5e4002208022250015d880540800397066570803608047c301940480320821329001060800a6e26bc000c01aba400d80800f0d00378c80800933831000034809a0952569000030808c08019810611a8813c01f800002a0291e400c80f1d7400782862340250082ca1d0001448020082068d001094804c31d364005a143700000e0802e2d00699480301e9eb400660800107014858805e0fc114004208000a7035aa8801807ae9800a2864c3c0066085ff800140925069000010825008005ad006b70800e,
  0x800059080009d968659013a0ca3ac00600ae5cc0018035a44001c03da04007a052178001e0801d23000ddc804e080118149d450808a0d23dc0172080072700e5f880ba0800e9510a7548006080747b003318802624418c002a036218003c085e45f00014080120de0f4014408006df0ebf54804608039a70032e88110,
]

theorem S0 : RSFrame.seg 52999763000000 52999763997856 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104104510044540445010155144100105154555555145445454145545115515115455555541555545505144551145505145545145155155545545551155555155154555545545145145151555554145555155555145055545545555555555154555155145155541155105155145144551555155155545155545155555545555555155555555555555514555554555555555555545155555555555555555505555155555155555155555555545545555555555155555555555555545555155555555555555545555545555555555555555555555555155555555555555555555555555555555555555555555555545555555155555545555555555555555555555555155555555555555555555545555555555555555555555555555545555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999762991808 0x0 D0 8055 = true := by decide +kernel

theorem F : RSFrame.finOK 52999763000000 52999764000000 52999763997856 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104104510044540445010155144100105154555555145445454145545115515115455555541555545505144551145505145545145155155545545551155555155154555545545145145151555554145555155555145055545545555555555154555155145155541155105155145144551555155155545155545155555545555555155555555555555514555554555555555555545155555555555555555505555155555155555155555555545545555555555155555555555555545555155555555555555545555545555555555555555555555555155555555555555555555555555555555555555555555555545555555155555545555555555555555555555555155555555555555555555545555555555555555555555555555545555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999763 * 1000000 ≤ n → n < 52999764 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999763000000 52999762991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999763 <= b) (hhi : b < 52999764) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999763 52999764 RSData.cov b hb hlo hhi
