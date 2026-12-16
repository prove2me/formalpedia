-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999976
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:48.555806+00:00
-- url     : https://prove2.me/submissions/e19fe9dc-0255-4f17-9e94-5a611370eadc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999976. Every even n in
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
  0x8019ab05dbdc813aa88ad000363dad94002a193ff000180800d03052240803408001078dbb98802a1fa8bc003c080dae70006e4801a242588000620e4cc00060c6ac0005a1a674c00781573cc003c08e904001e08023530011088016080c7bb000e348030080c031001c5c801869da04006e096334f000010811e080081500ea2482f00b9c540010080e84b00039c86120801a87000bd0807a08863e70000d4801c0800f67008b2c802608017b92749a8800408014d500e8b0801e5c733c0032083eb2d0000b08024072178001e080179f193da4803601bd6000042687b800245285d0004aac63840010020e5c0026202db000120800fe900107c807006c3fc005c0809f77000c4c804608001cf0af6f8801408017c9046420806c16f3d800284240f80002090bef500001c805808ad32d0000cc80080801945001b1c80d20800f312f8c30958c,
  0x4063c00d010000293d283480481761b40014088bbad0000dc804009ef6400260800b7b004e8081f20e266c0046080275f003cf0844a0800b4725beac801e01c440000c182ec80078025c3800620475ac00040537cc00c6080051b02922080480825829000090803208350fb000404802e0800e710016b080c203ee9400482072d4008208059e9002628801406a1b0003027d550002a01d1f4001e025520006002756000520806db1000da4804208095b10039788038083281f000058801008053810016f8801e080371b0010a4805c08bdbb700004c80a2a04ff0004608010250016d4801e15616800bc0800e750021d0803a0800cc70da4e4800e0800101080010d49cde1000604d864007608185530001c880b608024670123f4805469aa5c00065a63880018720ef801f00805c510045d880c038683801201db39801d402601002d6,
  0x28aebc0002082afd10000c88052097b27300000c8012080001f81b6408062027cac00b40807c8b0050a48052080b46b00b4f08032080d8d70004c480460805b4b00ca8080a20260c4000c080010704083c80240800c9101898484940801d21003004802e080068508ed588248080109d0038a88064080002f05ca008024071b08000e02752c000674f4b0007c4ac0e800561fa1dc002e080035501c7d0808a080b4f7001ac48056080069d41bcd0800a081708700009c80203c6ff4005208008055165888008ad0638001c08007730587d080200eeed000e801db80002616f60c00220899095000030804e02cb5c00080800f59024e14803408008ef005724801e0802d4300a9e0800c706d580006080772100b8ec80180802a6b0ad964803c08d2f2500008480121ce51000a808078350005a0800c0800d0f001ff8806208006fd0d708c800a080229f0020d0808a3c3fb400200800a31004d44803c,
  0x180000b6ee80081dc89045801aaa47e3c00520873dc90000308050082292d00031082d62e73b40070080ec7b000c6c823c08848030000ac801208000b30ed8c8800a4491fc002c0360940036240b900010080bd9b00105080860832cc300091c80400802e07004dc4800c080011b08007e100c9e5007879542c005a2f8ff8001a62a6c401ae080060d0c2178804ed0d66400846f24e400125a24f000660800a5706bf9480980805eaf0027bc80a20801583295970800a0573fc037e06c720009c0819927001e48833ea87ea4006c28888c0024b1548c0010080b8d500144c8068cd67240018667084000612aae000282c913000840f6d3800540801a03110be0801208005db00bdfcc06c02565c0012080094f07428080420805209003294800827110c0016084d5810000c0804a1a76d40046080028300b6a081324be34c0018,
  0x43c1340006080a3e1004020803c080072707f6f8800208f9b65000064801208003d701ad80804020fa000050642aa000d808213850003b0800408016a90040088012080035555e18c801e080463d000ac88054891d200044041a98002e99312c0020080902500222480161f6770000c08003fb35ae28800801f6280106080020b03b9dc8114080348b00236480aa07706000cc0816f37001f2881b6932624024ca661d4002208000ad032c40803608001f7080036d020cad000c089c25300003c80fe08003013529c0800a081c50b0000cc8042083308500043880120801337002c9480aa08011a105233080b8080080f073d408044080043f030cc8817208000e508e83c81160897579000068802e0801a5100be4480da0806e33000428801222d6d400be080082300a2a880c60852bef0000548018080121f226194802608029ed0091f0806c023df8001809e8f8700000880c45801a00024080359900157880ae0804705000b1c801e,
  0x266e9c003c6679540018170fbc001208093e500e218804e08235400de75f8f0015408003d1019a2880680a830800d008000ef12b388801a08164c0028052aac004a083260b00022080280325b00008167600001e19b7ac00a0080014b080026900d32d00a208032c900aa408102081a8ff0000b4817412050401b8080634f017b1c802814a93c005c6443ec00780d29a4000a080007f01eb88806e39d8c4003c08019a300188c806428cfec00260800061080016f1d4191000c024718001e08005990bc59c80a008000b51e456c80320835335000818800a3990e400260800a6f03287880a20309c4003a08827c9000060808003ec6001f211f53c0024084528d00005c8132027470007608005fb099e7c808408009f501c8cc800202030800520801a2310b20480240800053080035b18360d005c0800da3058a9c8256080025f26356883380806d2b015da88076,
  0x8bee10000208001910a2f1c804002622c00860808d29002a20808e08004d5056e8c80e44070940020021df4002a32c1f800880e95c80176081bad30000ac8174086348500021480ea0800fd1001af080040800481235518803c0804b07016fb0801e23b44c007408168d1000224804c0800d1f273f3c8086080df5b0005a88462080077300328c804808e3c400a60391c80006425514007e080ae8f0003c0801e52fb84000820918c0022081dcd5000210801234a10c004a08934af000038800609937c0034083e9ed000324802ac4cd7000c8080bcd10001a0805840aaf001e650c004003c4bcf54000208016db07b548804007ffc8000808079ff010648803a0faa64004a082bbd90000b080dc0800265008508815c080006508000c50dc561021e33b98402fe08009430171d88090080002908000a7292cf9000877f288000a0237fc0026081aff50018888012,
  0x800655007188818c0802a9d000570802608003d11e615485b0080015b00b574802a1bdd70000c125178003e32d7c4004c85c71c000201b020002a987e2c0012081a8f9000148803c2cc71000762e845c0008080553d018814802a080148d010720800aa2b7b40002091408004e08002690077ec8070686bec0014133204002a08001d3a41710801008052ff00ed30803608072b3000aa4801e0804f070019f8803208089ff004ab48010034c7400083382e4009c08013f300ea148022080035b004578800c08091d900096080fc5a41b801400800119058c5880e20397d402e408045c7004b9480ca1600f80030073818003e08000a304342c800a080014b017fe880620a568c003c21dd6c00ea5a353802c80899fbf00001880148b3330001e08014cb073de4802808008591b552c80365f5308007e02cc1c001e182a600018,
  0x3d4e4008203885000b408095890005b8820a080015b04f074811c04204c001882bf340078080004f09b9fc8042080121d323218833a0801279004164804a0810409003290803ac8745c000614a330002a08017d503797480ea08000f108001990183d900800344380012394a54002871a4bc00020804e79000bf0801208000ad044444804021e4240056080115f003ca0803008108cd0002c0802808e60dd000030800208048b9006c5c84ba080c8e30017e8803e0c7724000a0661c800140220c00016b9c7fc00308d2f94034e0232c8016a0802f4100df84805208121730002a0800208003973af58c801e040a20005e7302fc00ba0800eef0328508092080211300c92c804009fc3c000802215c001e0262c0000a08003df017574805002503400162483a0000e0c31ac005e08003050075d880da03efbc00b2080011b080017f00e07101a4,
  0xad3850000808004a912cfa080b408002f9102188801213f384002208000a7080016f119af100e408019fd0aa7a881040a0000004e080036d005944804208000290e17a0813008000130800101189a8100f201d4ac010c08003b96ce9dc807a19d2f0035a0209ec02ee0800a31013f0080b876c5300098267ce0001216c6e4001e08001a308002c501d801002832fa30001e020b140038a5fc74006a0801091002310801e080139f01a2a4802408007ed191b4480ae0a1190001208080c900be2c806629f0a00008080007f08001cf0ce8710006080013306b8fc8016dbce280030080015b00c9a8803605fa24003e0800493015ad08022051c24002a08001e7009df880084e9538000401faa000420800c0b7eefc480cc08004a3008ea4801e169f38000c0800281006ab080ea08554c300005480360810523000390800659db9400180800517029db4802a33ff600072083ace50001d48104,
  0x80157d1f7d848062081e5bd00041081385100a00328051090005425918801501094880014080041b060fe0805208021b502634c844a08019c702f058800814b8080022089fd1300009c80200813ddb001fb4806c08a101100002c802a080021d00bb488036080c76300593c8010200afc003c04c22400060808dcb0025f8802aa469f4002002c17c000602ea6800408cffe800080800eef1c5208802a080d405005684804208006fd116750801204bfec000c02c5c40180081432300097c805a08029a10009e080d8b18690008e09bfb0900000c804e0801ef7003d68803c08005a7035700803687026401b608237430002e8832008001d300e6f881d21ccdc40128468a54003c0808dd30008548064080bb1f00018c8006083187f0007f8800208018fd0026248052171900003811aad00022083ea7f0002ac801806468c000e0803ebd00260080102ce1a00018,
  0x81792900021c80c0086fbef0000548014064594004e7af73800220802f4b00072c8038080006513be9c803c11498c00183549dc00181bd624002e0f723000140821bff0000e880040c2220000211a65c0084080033b004594801677f0b8016e08071fb0168b48050083192b00006480940805d310019d481380800599411e6484fe0800509007e48806e0802a1300356c802a030458000a0802bf902522480320808717001130803c08000b5080011b1ea079002a08002e30d73b4804c08025cf03489c806e080002b4756908006080c9b50034ac802e0b1dc8002603c274002e080016f19cfe080380801543001bd0807275a57c023e03585001888c12c000540801ddb00c638801c84b9a0001408021c10029d8804e08000b32f69bc8058081ce4001a02b618002208006f70155ac800e11a8f8000c0bcbc0002801f0b0001a08043f900977c80123cd5380022,
  0x69b10002a081d04d00021c80300827a8700017480b4080321701ca7c80060800c7707bb28801e06696c00540800985005a54805c725b64004e08002cf0137308034080006702e158804a086aa4b00004c800a08019510015c081080802a97002370804a08637e700016481780800f0d004044823a083214d000228811a020b5c0044037da4000408000f1080011b0131f5001a0834c070001c0809a080735b00453c80060809bdd0001808450080017f0920a0801e0806faf0011ac80080800c7300204480480805171001384801c0807dbf0137048002117658000c03f3700028c329a000440800fa10d64f8801c058f2000c808003a100ce9080543b1dd8001c9cef1000200804f19000e90851a084ffed0002948002029728001072ca3800020a693c001e043cd80078080385f025d788082085b6d300003c802c08220810010b480241997cc001e0800259033338801c080b6ef0091b080c00804db3004470814a,
  0x3d194009e0800cb50014e080240800d4f1a6ab8806a53172c0020081405300061c806006a12c002a022970003c122d9800224466c40134b096d40010293424008c8626b400e827aefc015603f378045e08014e300323c803008055e70008cc80100801b05005274805016906c00ee027de0006246468c003c163c94004611bea8001408022750016308004080002b08003fd0c3c490014080004f0f8300809a0800727052b9c8014081de150008ec8046b08e1800060804de1004af480ec0802e3700364c80180802fa5001484805408014e720c24c80a20800853007e6881e456e2f0000e080004745bd2c8070088464001205ead000360802c810807848024083387b00018c802c33713c0006b32ee80078080050b00d0d8809c0226d0039c08013f90833c88084080c7fd002170800ab2d2d401709ba754001803247c002e,
  0x146c48007c08000e50646b0801808042290007e0801e02e1ac0042187e60003877c9f0001601d5bc0012080a7290001e08050080001d2d5000805e080246b00b844806c080122b03756c800c01f1f4000e08001610800293029de90046058e9c0006080074b003060805008001070263008126064844002e0802e070214c8809603ad1c00720c403800360800d030266ac8038076f4c002808211c100009c80200800191039a9481180c1494002a08f1a8001408034e10213b0802a13690c005e0804f3f00432080d4080052f07a5a88040047988007804e16800360800a750101648006081d6f300009080080800833001e808060080475d022b4082ee8a38fc02da16e4b0002a0912e4003e0802b27001820801c069708000c0800a2113af7080f6094b04300000c8048080e801001644806e080015d08002230164190066084d6c300016c803408027530c921c810a0205d0000a,
  0x7456800306ff258005a147bf4002404fa040006080406700c5d080c81af360000408001753f59b8833c080032b5cd7e080bc02ab4800120806817000374800443f35c00b00800fe9559a448034080397d001c5c800e080fe570038c8800408001c10163b083c63b871c0090080915100d4c4802a06b850003e037bdc00160800955014b08807e080480b001b6c803601cb00003208004ff0ee67c808208003970a18f8801208002d700e70c801a080f0f7000ac0806a09a20c009e0801ef7000850807e144f5c00420800337007810807e0801e6d000eec80300800e1d0011b480720814d5500043080960800de5006b148048033fac002e0800043080033514a9d9000c18000133f6840801e17eca4009e081d3930000c882160803b210266d4812008032cf00094482b8027634032e8ff970008408006b98193a88024061440003e0813b8b00082c811408a36eb0000bc801602e5900014,
  0x4227000f0058a70002caa04e8039c08002512117c080060811651000d7c8004080a59d00ad1c808c08003e5244e8c82b80800af1001b2c801c082bc090001d4800608bbb7100006080903ffb400056080028d0e98b4c02404d00c006404647c00120d28a0000c080042701bfd8801e080061102094c809c6f561c00508b93cc001e04d55800160800ceb00d044810a028fb8000438dbd000500eec70003c02e448023a080405d0007dc824c0884c9100010481b008260b90001e481d4c022f4003429799c001e0800abd029820801255d64c00480551dc00f60803cdd011640807a61af6c000a0800a97da7618803616ad9c001a78c1e8004804c058002808004552a3a98801208079ff0022ec80da01a320004c4c2468006c059910002a4a5d64000808157b700038c80167f75e00018080970d003330800c,
  0x800e4b21e4208016080082300af2c80140806fe30069a48010436f5c003255557800220804f090063fc80140800233c5a014812c16a23400d2541f6000400a4520000c0801b4f0e0718802a08057c50003cc803e080221b00234880b43292f001a8080637f0060c080e60801a0300352480660803d37024d888004080063d00b6a080308a2f4000420803b7b02a3248084080055123a834815208024af007d908126080010d056f2480284e147c004802aad4008a09c4b0016a083f77f00004c818c08003c7026cb4808a17f51000040248580042092bfc5000024801eae73c8002a080011539ed9c801e01abf8002a080454100273c8012080069d088680800c98e2d800080800b4714e768803608004cd08c4bc801ec7f75000c402b7280008b373f8023a8f9b5400cc08004930618ec800a08000c7033828c06c08026cb0072608018080040f063e10803808012290a02808028,
  0x8039ef0237b8816c0662d0000208000651e7abc80e42ef654001045fbc400300299ac00242f9604000c4c4f640020057704000a0bcdf000060367bc00505a2a4c00ac0800af1011b5c80020800acf045ef88048d760d80114080358d03dc7080ccbb7a080072080013708001a5010c650028080c473008484811a080728f0002d0804808000f1588060801a08001f3080033d0166e50054190d3c054608edf8000a0801ab908f1fc8012236f40007805ac300002081f1d70007fc800c0341a40028080010f00defc80300269c4006008021f50023c4809c08112ed00126c80120806b870095e880061ec5dc004808012311b68f480182b4994000e04eb000016a80c3c000cafbd5c004e080074f8896e0802a01d61c007e0818c7100051080501904500022082135b0007a4801e08028c10091b080120f59c400b401ea140002,
  0x80a3310015988010b03e9800bc960590001043a130003008005ab0047d0805c0800eb70010d880120800e95009b9c800a080001317b50080b40804165000cd8808c022a80001202a184004e08011050320c0800408001cfdd39b880022df944000a0803277006de0807208016e5050934802a080002f09ba7880ea0800a7500498c800e0801e0701e05887c6080015171004c807ebdee50001e03eb14000e848e78000a974c4c0002031d80003001b9200010080047fb92b00808a02b98c00323137680010080071f00439880200d09580078752fd8004065e788002408031c3027c90801207242c00420f6768001a0c326c000408106bd0057cc80560805f65007b20809408021b5001e48800e0801f0d0a63f4800c080014b174a4c810264268000f0080315d002f2081420863fc70001ec82041c085400a8082ca6d0008c481b2035fe001ec,
  0x8009c70538fc802e1d4990002608071830017cc80c40800eb104f5fc80060801693002070801a02065c00460804a87002850803008003f103621080029fac7c00460801c45000f00803208180670012ac81ea1a740806ec492770000a08006530696fc80b0080871d00d7ec800a080db23001d58805a5cb8b4000c03690c003002406c002c02daac001e080152913632880d00800655d35a688008039448001e10adac007e0804453001dc0800a08129fb000abc80720972cd900001880f2080094f0021ac800c9614ec00060805f1100b1408060080061702890080180801541004e50805203e634003008394c012c080035901ef9c805001fab40040039324007e0824de50000a8825a080015b2fbbec80220812341000360848608030010133ec801a4530a000d83676f0000408106eb000288803209333b10000348018080025f120acc802e0808d230003d8800e6bd944002a,
  0xbb9b1c00b208014e70c9df8819a56f0d4005a551c80001608000970b4c6c80aa080ce2f0005008066996fdc02ec0825e530000b481f807116c01400800be900a324800408092bf005b8c801e08002e305ca48800e080a22900a5f4804e0bb210000a0801039002b5c805071474c00280807825003ffc801e0806efb011490815809850000300800115080015d03c8610046360564004e0235c800140800b3f18a790806c080020b009368804c080046900ac2080060801d21012174802a0804ecd00df8081f208002b31e1eb48018080004308001390d4ba500aa4c2bc8009cd05b6000fc08402f5000298851004f9d8000408015bb2ec4408008080398305c170805e05b7dc000860a9540052080148d001140803008001df7d1f6080629b2904001c081cfb50006b480141e7da400720812d0d0001488006174a34006408002cf08003a101761d0038080bd8f007574800a0867d75000180801e080287500084c802c,
  0x8034c900399880ee08088670021fc803c1af7fc003c2b7514004a0807dfb00c53882581d8e9800e4024980006c0803cb50020a8800a6eee84002a0800269006240805a0802ff500075c8026083cc0002865b710002c080159703c4e8807c080033b3eece0800611535c001808002b3c124d4804a486490000a01fd94013e080010d0b34c0801e0801297008cdc8012049da0000e10876c00480831d830001fc80600806ef900224c800c080011b08001cd01fffd02740d6bb4015c08041bf0004bc807a0805c6f004628828008000e918e3b88198042618014a01bf54001e080002f0800209279fa90068a6fd48000c0800751063760803012a880002e081ed8d000594802002876c00dc08016eb006414800c0806ccb00033c8020080aea7000544802436e05c006c0865ac001601e258000c0801cb700afb080382da600001e080227f007214806421faa40098,
  0x8008ef85368c800c08014cb0027e4806e159df001323d83bc064208002d700bf7880b408001bb08001d30f5c2100160800305031c1480300c5eec0116b169f8003a080050b730914800c08058030004ec802c080800b00031c80460800aa902bba88042080006d02f3dc803c0804eb5000dd48012067b7800900802f4b02ffe88020065bb800640801bef001c50801208004d518ddc480926641480064080024b0335a0801419baa800ac0583e0002667cf3400043e6a24004208006cd5e84c8805a08000df080010168ea1d006e0812b6b000158802208054530037448038613264010003b37c008a0844e3700009080560ce4b85000004800c0810279004b6480ee02f970005038c9b000a00800f7f010230807a1c78ac037008001a5011bd4800c04ed5c009281a4e0005401e538001e01b704003401c7040008080f257002e9480583e637c001ecbe8780020,
  0xd9064001008201bf00176480781fd6f40002026188001e28823c000a757f38002a0800071146dfc80800803daf0005b480640800ed101359c80020801b4701bb7883a80800925b0a8c880b4024250011a080b82b0056cc80b808000671d94b4800808066cd000bec802a0809f6d002f788004d53f60006e28699c000a080094d011130805408008f90116288060080030107a2c8803c08003b3007f50801808007f70029a0801e182274018c08067df023cac803608002ab05676080aa35754400700282540042775c680002080028dcdac5c804639bb68009c0265e000540403980012093d8c003208019a30059b08084a958980030081c5290000c880640800a219c5f4080124da6b400860800fd320a79080480800283080049d009681002208086d700d5e4803e212b4000724a051c00d20802dd304d5e8807c07d34000729447cc0030080556f0003fc800c,
  0x80013705c54480200a5f3400120808c3b001108804608002f90382d4802609933a5000010802a0811c3f0001cc803002d56c00640a7334001a080fe05003b2082205d41a0005a01d81400960807de90003008002081e2e300071c800a080078d0a228882fc0800c41060cb0819e08218ab00094480b80d67dc000208007b506c7c0805e0801e6d001584800eb676380082080139105bbfc8002080b3ed000b2080fa080063d05a57c804e08013bb00e0d0801e17184c001ed7fb08006c0808209002580801e5dc4ec00120800d81205aa0800215c9bc002a0aac0e3000008800a08054fd008e14801408009a301c1bc800a08002c508003fd006199006e10df54011811eadc0050280864004c0825f930005f481044cb02c01e008284b700036480ae041b30003c0ee9e8009408007c92393d081805ed3d00350281ab0000c0801b910db8c8803a0802d3b000f54805a08fc100032,
  0x62b14c00c8455dc4000c0802975018a9c801226b0e800244d7af00010080001708002ab105091004a15fd0c009408035410023c48002080922f00025080829f91d4028a06e18801fe08267e50000d48022080006b0375a88066080051708cfdc806645a6800050080632f002e6080b40804d3300ebb884020800d2100118480100ee89c001a0801025004ba080524abca40074080042d04c10c80283a895400540800cc700222c800c0801c3d07215c800604d9b80032043b5c000a0800223022b0080860802263012a5480280800e7139bd84804205ece0000208000132618a4802e13e54000180841c05000150808a0803eff005e7480fc098e8d900000c80b402c8ec00f66703b00098080812f000500800a0801df90a8714804e0800a31333b1080740800f4f2c25388058117c480146080c4bb003f44816c0802821001104839808173ed00040c80d0659c94002c080074f0775cc8010,
  0x80089f1763b88002053a9400880802f51030d2c801e0800a9f0035e880780801433003d6880bc0816d7b00011080280338a0002a7e4014001208902801380807507010ba88512080214904cffc812c0802e01004c6480e2080006d080062f0274090018080aec5000d0880920805d5b0010e48024024734004e08003c707a000800c474c0800040800923006060803002e3800014080099b678908813608004c70d754480060800e091543e0801a084084d0001648022156c7800560abb54004e080872b0003e08052080085900d3ec808c02d01c0094084da9700014480080803c0d004a748028080a625007ecc8086080344500ef90809c9207e8000a03681c06667fee88011402dd50001a0f4eac0004030fe40096093cf99000018803008011150014e88012080074f002e2c805a035250000e97588c003078662c00300800a31020f44801c0802ba301fc14800e0c7f40002e,
  0x27ab0003c0801079471eb8801e0800b7b2a70ec81580b55140004082349d00084c8038041c2400b40cadec005e082740d00027082720804e950115f480880800c31935a6c81ee0492e000224ca8a40014086b8b10000d4808e49f72800a8040158023001ce980018084f5890000b880340803659001470804e0239640026080510d007328806c047c90004808000e5036b0080040825ae30003d880080800fa32ab518803cd890d000461ee7b4004e082448100007880da08002d7015cc4847a080759d0002e0826a0c2e5b7000004802806456c000808000e307493c80400800c770020f4801808006f70d6494801e082c0530001808018080065b0aac1080de0c164400680e837c003c4c85fc004608129b50000c080200805e5700488080ca0bb98c00aa0872eff00005880a80800313007058800a08009ad090aec800e08000fb12c628c0060b5cfc001c081430b0002dc8036,
  0x3582c002c8914c4004204b208000a080cea5001eb4800208006ad3605c0804608756ad0001bc809846e0a4000608d06bd000028804008001f7aa251880080327c8003a30e63400ae339df8000608b1dc006203401801300a0008001a7c96340240080281303457c81140838d6100006480e408000e345d7a483900800d876bf0e4809a080244306b010803c0800cf70013c8802408000b5080014b0206710002275fbc00c42a0a14000e034b68000a03c8c4003c223464009c0801a3f1af5bc8060149ff4001a0801c1902dcd08004080098500187880301c4b6800480804325028c68803cc3cea0006e080268f0bcecc8064764b1400180803f7904398c802c081adc1000524803408148af0001ec80120801915024768803808007b50493d8801e0807f6d00e1d480160593d0004e0443dc0048025e5400120802263001080801409e828b0000088034,
  0x80031300a1f8804207183c0214147c9c011008490bd0000d4802808000bf02721c800c021294005608029a10ddc9881240d2e70007a059884001c08005c90112d4801e0800dff0e41c880f288ccc4004e031c4801ba0800d792fc51480b00802e9d070864800408066b900287481fa0b4fc8019e080048b0234f48028080038f011754805008029a70ded7c80460800d87002ac08024b04d98003e02ab9c0028beed1400325fb0e8007e92a2740060081468d001a3c801019e984006e08005091300108004877b78000615da4c002a0806ee9002a1880240800035205f2080600804bd9000360807e082af250000b4804e082cc4d0007c883ce0845f7d0000c4829408007db5e25748178080007f11e44c816a0800dc72cfd8080540872c410001a8802e08010730010a4804a080045d0246c8804c08006f7002670803c0802b99016698804819e82800060809b45003cfc8050080099b8b17348034,
  0x6cb22c0080080181d005efc80be08027a70015d88434103570007e05882c002a091a60003408003d10800833003a690018087c8f70000d8802c0803afd000950807608006c5d7193c800208247090004c0803c1711a8009408080ab0001e0800e080064902a784826a074a5000120388c4001c08006cd01266c81e20836fcb0005f0800408056b1000408803008016cf02cb3880120a51a4000c9600cc001e080188507a1308096133014012801b28c005401a09c003408057af0007ec8024022344000819bf8c00d608002e3036360805008004ff15200081a206df7402dc08000590c3aa480149ca4540012ce30d80022086bf5f00009c8018080a29b006f6c809808067bd0120ac80ee08018d7016938800e0bc6a03000004803013ec64003c0803209035b4c803647a8c801780800a310217c8803608001bb0d41248018080510700066c8038038b3c00d80802b310017fc802a,
  0x8018a701431c801825a4fc002a112380001e08073810003fc80180800d2b08571c801288be100030080f7bb0000f0802a2df4d4000220c1f8001e12c4f4000a0802fa5004548800808001e7080058100e0690016080df33001f148038c74c3c00a06f2afc002a071e9802040803a6700b0a081da57986400849995dc0090046a940020080169f001cfc800a0800b9b0d20f08018084437d0000c0807432c378021671c48c00226eadc800d835c74800180737e8001a0800bdd00203c80ae08011690479d8812c06346000280800b510209108014080056508005cb0039c9000a08225fd0001bc801e0a4298000608001f3192e94803808057470005b480223b33580008da3408004e080b23f0001cc82ee1c68d000640800827009a38806807ac0800289223f800ae0803703008e2c80204bbfa40046080006108002572d1e0100840510480012,
  0x80064d0136b480ca080154101d85080f808149e1000500822802e550003c08665630002188024084ed7b0002f08016116b7400180800fe9002cf481160bdd48001c332070006e083c08b000064801c03d85400060800a85b2b2d0804208220db00012c807805c3dc002a0800955075a38803808046090092d8807802a268053e081a34b000fb4800e0801d3900d0908004448c68012e080125f000c1c804e025130005e0800bf5008cc48080080061100d73c80be080069d0aae388012631ee4001a05a440000408e17bb000018801e08012fd3764348024080083fb4273c80788774ac002608006d9061348804e08c36a3000014801208011f5006628810e389f74001620c1f0000c034038003208009fd0d38ac8010080028d08006a300a47d010898a8c4005608008c3020c68836c082f76d0001c0823e0d538400d44f5b8c030c08251400360802b33003e7880065c3e240004,
  0x80019126862080065fd864003008036d100051c8224080134f01ad4c8124094ec0100000c80920802285007b808180597e8000d8084fef10000b08016117e34003c081e87d000b7c800e08004cd0251b0806c0802ec3002758812c080062b008320817e12c8f4001208241ed00024080300677a0000c0801aab0541f880140d496000580804c610011d0801e08141af000654803c024fcc00b6080187105bc1080243da828045a1f3b9c0002aa37100004080076d0022f8801e08078970005ac802a044ef8001e0800419017e44800c36366c0002080151700292080ee0880939000054810a080002b080021d05e5d10022080023375219c802001b16c003002f2b40012058c2800280270d800680807bc70093c880220a3a7c0036082c2df0000a880920317d401f8080689901774c80a608003a1064458800c080031d0067208020080010d5d8aa0801c053b380162080e0d50008f480b0,
  0x80045d1194d0802e08005bf33d6a480667b17b8010e0811fb300468c809084609c014408018b91ebfdc8192080049d040b0080f811d610000c080028d0099e8802a08016bd00803c8082b83b60001408000f10110988078080004f1610c8815c5a2710037208011830012c4803c13a47c0034145d4c004a2f8aa800160800f2501d13c804e1f82d000140800a130265a88066414b3c01446f701c000a94a460005408004cd00cfd8801e1dd27c003c080019906948c8018080134901b564814c2ba054018a02650800020802cef00cf448052085e2250000c08014080ab5b000f08806408000a703339080062fda2c005c08003b3011b84807c8efd7c01520807cf7003af082500d083001fa3b7284008e080005308001750ba0c10014109e5800249cb11000040804091005a18802608000a308002650967e50054080138100ff2c80100829a01000d5c8020840bbc006a,
  0x180000b5f3674800a08001cd00db60801208007cf5b0b9c802430db5400c6080045511233881be0297c40192080654b017098801e08edeab000064800a08749b300007880c6dd8824009c08001f303131481160ed2a80132188dd4028208008150024e08082080015d66b64c802a0810cd5002e9880604d2bd8005a03b2440036080033b0659e8800c4a8fb00006086da1b0000b480a40800ddb18ef8c80280801a2d04aea4802608013c300ce20801e0815ad500199c80580800043080025f0388ed003c01bef4008c0800443a381e4801c058e3c01260803e0500a9e080c816f0f000a80802c2f004d80800abd77ac004e028ef0018808003290c224081da080c19700030482f21096c8004208007bb001dac80240b5cd400022ee968002408007551c6af080c408016550e086880061a87f4002c0804eb5000ebc8010080aefd005dfc803208043ed005320801c080006d0a96f880183336480014,
  0x39fa80032081c2dd0001cc809a078090005a08237d100042c8206446cb000c608004b10896848052080035500882080fccdfb48012c0843bb5000270803008528f1000030801a152e0c001e3ca5400004080078b5998088050402a48000c1ed100003610973c03f6080254f0b0878800c0804c7f0269f080040801a21000b88804205ef14001a0800c259f0bf0800a080524b00a2e480305f92bc001808074890010ec80da46ac08007c0b3e80001828c650009680b794024808022bd000acc805a08008c300c0e080ac1d47f8004208046d3002db480200800df30013fc803a4bb4f0009808098f5003ce0800a2ad0bc0044080a49b00017c80180800bc30102bc8004080063d0c434480ce0792500040080005308001df049e91400c0800bb9547d8880a2817974003cdd282400023bca38004e0801cf90022f480760800eef00339080622da25c000c,
  0x31e8fc0046258ab0000823ccc000420cccbc004008019ed01274480300d78d4025a0800407010828819c0475b000380803aa9000500800a37ad0c001208030fd09f1088020d07cf8000c0800ab50057b0800c22e388000a05c214005608001159d4a68801e080084104d9a480349f6dbc001a080061f07cf40800628b1c400180800329c1696480160313f80062035ac4005a050620009a080e2f30002dc808408008bd41736c801e7ee6880062080227500452c842603bca80078c308680022179cac005ca9b2e4003a080023901c968800c0970e0005a08002e70823d480d40818805000094802a08008331658b0805e0806ddb00054c8024080078d0591fc80681ef784003613c730005202585400ba02f23802640804b310166b0807444807800340800f7f0d584080e008000a703b00080220352a4002a,
  0x63925800cc08000971152c0802408104b3002208801a0813fdb00067c8004080077900b4cc80ae0cb3a0006008012bf0109e080f808003054bba10801c08005271fa568803609582c0006133800000810a8f00024c1e638004e08069c100461c80ee080137b00cb70808c043be8003402019002180800a3901bc8080ae6474140046080062b07c5a8802a0800757012c0c80a40b8b2c004214b6d8045602827c004e5c2bd0003a8bdcc400780a1cac000c0931da90000248042080802100261080062b6bfc0006083718700052880aa3f4b5c00520802f51066ae08012080460900f30c80660293d0005c1d397800040801bd9001a10809810aa40000cb901c8006c01e190005e1fade4001a08113810003208040080045588032080ba0800bc30cacec806e0800a319a7bd0807601e41404e607c3c80038030a180006,
  0x1a640011c6344d801cc050970001a080321500db2c817e080b0cb00b7c0802c022258001c080d68500081083a4080094d00759880040808bd90031e0800e081bfd100016c803a08014d501e870801e03591c000808029a1025474802a080e3d10005f08058080006154c4808140080005909f400809a080c0b30055a480bc08b2e1f000014809a0800a7f03f5a081b255aeac00d208007bb00405880a21000013a63b148046029a18001201c35c0006031848001e4e189c006e029800000a08467b900015c8006080116f01b8a0801409cd88003408006ad0235b0808a080195b180f24800e08001850132208030036dc000ee037f14007a08018fd00a4f083cc0a4229f000008812c5c150000d608001bb02bc5c801a08000830800449049c6100460e778c0030bd0c6c00d213b1b000f69b8e3c002a0800035080010104d851005a06318c0122080276d000988803c5a71200004,
  0xef2e0003c05dc78002a5e9e54001e0865279000048803e025f4c00180200ec002e023490003c08003590136688006080079d07911c80960800aab0436208096080280d00300c802c080b8cd000754806c6b7454001620caa800366b6db4007805dc0c00e00e01ec001e988700001004662000b408007d3003648800c08112a90001e080268db344002804f29c0042080007108f640803c065208002c2e8430008208039a100051c8038082c7b90000f480640824e510000848170080f4df00257c846808006830f5d5c80828fc28001e8080561700053080ae08c799900002c80a2080277f005b30803a08004ff00530480420801369001398800e10292c000a080cb990004f8807e374a840032080043f491818803412ab6000840a9e18008094bf880130080026b0a22288068080531d0027b880220dac34008a0800de50121b080a8,
  0x8000bf0853808048080a5c10011d08048080027708003b900732100080aed30000c7ec058000a0800139088df480da080004f088db08054067c180036073acc00400a7d9c000c03621c002c7f4f6c000a0804b07008988805c08059b300faa080161cf3bc02360800503401eb8807002c358003e080085dbc408c842408158c3000204836c09ac8c002a080040f00ccd88020103928000a16fb24002008068b100082c80040d3a94002003f91c0046080079f003ed08014080010f08f318804602367c0014080077300d5ac800c08e3dc100001c8028081032b000f24802a0833bed000138803c0c66c0004a08023b100eb1c8006466fa0016e0564dc003c080013355d534804602ae400206080e1890006dc85ac08001f7079d9c81fe27ef2000280d593000080802b6f0c0c80800408067130003d880080802a1303bdf88016a8dee4000608b5900048,
  0xae938007e3bf2f4000c4323ec008a080554f0183d0806c06b16803300824551000c28808208000e572c3fc803808063eb00cbfc805e539ec80056105f04007608024a10043b0803801c4c002d008004c700bc60816220ef9c0006093e245000010800a08b790700006c807217e038000606467400420820555000258800808001cd09efd88004080208900ebb08050d9865000121294cc00ca0803c5300310880060802d4d003dbc802423d4d400ae0800133012f18806608000bf0800337052315002a080a7c90014e88008082b193000118802808002d708007c90061f90012080049d13b084809802e61c001c45366c00561296100004080754d0188b8801408018ad2354c0804c5db868006e068aac0184a3f0a4001411166403d6c8c9d00332083ac5700011c81960800dab2f8fe0802a08027e30023648002900d18006408005b301d1c0801a0800c9d00bce48046,
  0x804e2b00b268809e0612d4012008003b900472c81f22a51b8004008496750003d8816408170650000b0807269919401e608016a900af4081c20dccf400cc073724007008095e90005c4803c2968d40006de1d40000e09085c005e09bc88005c093350001c08017cb1764d8807e0803b1b00a8b4802408082250077c4800c08005f30036fc802a080065516b3d8801a0d811c018409a9db300000c81aa061398006808001eb275908806a1c46dc0126080b791001f38802c502ff002e60dc9a400608b266c0062218c60002e080079f11c874802c08018e5035a2c8072080127d000f08801c0800fd30638d0802a8f75f4002609a9700028080015105b0e080540800eef1a0988801e14202c0086080472f003b9080540800095478108803408012730820e0800e02c44c000647127800240805e39003e30803601e6440036d62c680060,
  0x7767001283d3480008208033ad000a44837a10f448001019d778011c08013ed00199081c8082b4410000a080301e22400090080119b001b2080060800949001c3c8022b38d70004e080b39b00c24c80080801619279b2c800406ea84004e0804f7b01338080720801bd9004bcc806c08010a5018e1c804e48e83800082e4c9800b839121800660863f0500023480fe3caf6000849e5d6801cc197940006222c924000608022bd036f508040879f3000b607e874004e093a28039ad530cc0008080b1f5000d94801001fa6400065e6758000208010e7003ed48082137d30026011e4f0001ca76bf8001e2f6a6c000e01c120009650ffa400060fb588003cdc2130000a0839623000144804208ccb8002c063e80004c0787c800d8080009708000b3053fe90050087e5dd0000288040,
  0x80025734359c80300c4a04004a196228006c080010f010010803a28e45c001e063ba0000807c39000820800049080016f0b484d00325ddef800c40801087004f20805604d13400660275780028081967b000eb880085a12980066080018d1c09f4802a080032902ebe8805a03153401a80800dc9002f3480f208005a7002bc0829209e76c005a309798020a0801615002094802609c564d000008801808005bf00c158800c080005308000b50dd0c10006080029501afa4804608046f9035688803e08069b300028c801c05175c0008088d54002402aa64008a33609801a204b47400681dfdf4002e2a7128002a051d44005a08092c30005708014486f58007801c8980012080346901c00c80180fba1400720800b7b0a9dc08046061a340014080039756c12c80842e63b4009a13bf30003c974538008608b0f400be,
  0x80100f0adc1c8038220024001e35bc18005291b3fc00a208002b300a86080080803e23000cb0800c04ca080024251e30001810d900009c0820bab0012e880180803d2104c4d8803a02b6bc006683692800120800b2d02249480488436e4000608074e100133880321877fc00540800f43002e9c801e066050002241dbdc012208b6d1100008880a23d453c009a03825000da080032b005edc8016086393100003080c60800fd94e281480de08016d3029f88808c0801e8f00fc10802e0874ec00268429c8000608002c501c66c801e625ea0005408d278000a08012b5000cfc80240b997c007e08008ef002ee0805c353668000a08480250000fc807408017ff00344c8016080033700a14080080800a570113b083e2080685700048c840208016e501d658801808008e90051a8801a0808843009c348016085a17f000078803005f268005c3bd1c00052,
  0x8000e3010678804e1332c40036217ab0002408001f7071db880a00805e27018a388032327814021a3985b003f67c88c400063b12e800320e299400180283e40048083ea410004dc804208004550b4eb0804608001a308003130547a5005c0b9a3df000004800604d140004c0801d1b06feb880240800043080007f0691e100cc080116f0130f88044080092b0be4c0808e024fe4000608040eb015c4881e2100016f18a88c809c2232bc000c0343b400520825e19000120801208001b7012da4804408026dd0011a4805208036bb00825082305d683000040800d2b008b688068080240500d9b88054080892d0134b0809401ff68010208039010016748090121d040002201b2000420801b0500094c803c0804b430064b480300220ac001608082f9000528801402edb0001208abfc004c08007cf42a1f480320805c77005c50842a0800119080017f0279850138dcd0f403b6088cdef0000208016,
  0x5039800ea08058bd018034801e0819bb500071880601b2948004008003d19857b8812c080035902dab0824208003a900454480884538f400b008011c301c8d4803c0823471000364801208007f7008540808e08002c5754ecc800677620800480804c7f0005e8801408018b9269c208012080070900332c802225d6880026066664003a0800a8b02e8d8803e08099cb001a6c80120800025222068801c08006855c4960801e080043f040f5c80200804a230369d4801208d6171000040813c034758020408005dbb7e9408120032100024674d9840264b2b354016e08ba70001e081b38500024c80501a0da400400806817016a0480020800a4900263080060800c1105fc448012299440002408035d5001288802203e19c00245b16f4000808003fb0039ec802a08116dd001a3880400493f8000e080032909019c80606bcf54005a08040df000458802a080018d080032b009525005e5d3d080008,
  0x9238c004c080041b01a15480480800b99009bdc8020080033b095a94801629d09000440a7c0800d808013670011688010080af2b0003a88056081ca0b000f8c80b2093b88017408001b708002f901b4e1000e10000b3b25fec8010060fcc000e0248a80060080221b00c698813602c0c402343413dc000e080028d83d7a8806008055c9009878800440b99000380836f2b0001a08018128c300052052a94027608051070005a0819e0804fcf005bd4801a1e9f10007801b440001e080074f00238c803a7c01d0001891c0200074139f5800b80800481006df8800202405c00040306e40032228358005a553744001e080051b1ecad880a2080119b0897ec80787bfafc000408059b300d40480240800f0700c06c804a1e583000362c6e0400660805411017e58803408001cf013c50800c082b12100055880440800fa1006e9080123099f4005a,
  0x80eb850017f880240816a230004608036025d240078080481d00066480760800665004278817c080179f05d920810e080c9df00022c816e08012310072e880ac81ed90002c0800f310029d8801e10c51400100802ba500846c8012084ac7d00010880065c256c0014b8b56c000a0802ea500db30807e0808d5b0001a480440807fcd00118c802a0533680040953358000e0b7c74012408000ef06c87c80020800f430032b081fc993c48006604628400209de46c000a04cfc8007e0803e05001be480d408041bd02b61c824a0802eeb0007e0811057ae400028025350008658214c00100802f7d00cd1480200bf444008e08d6843000018804a0823a2f0001948096090683b000058802e2b4e8c00060765c00026644a1400160b9898009e18706401301ceb4c0254062d74009608004d5170438805a8da184007c080065300fef48014,
  0x825ac9000710802a0800653005bf480820800685006d38801e06ae3c000c080003d074fdc80080803a5b00ff8c801808008f5006ea4821c08040250287d4825c080541900129c80f208003fd01013080ae08007c30f3b5c807208084470027d0800a0d388400540804c1500528c8030c13eb40020080a5d90071ec80840801d410020a480f49b4f84009c08002d70c69b4800806a7bc001e08004b14a3aa0803a0f5e74001e08007b5006db0800c080033502fb68803208fef4026a080009501b9e0802209264c005a0801d53009eb885949aecc0002408002f90056e880182826a8001e03fd5c00384e843400ae0802353002d40802e08198f500024c800e08086090006c8801012acf8005c04b73000120ade64003c2e256c004808b41d90000148028084e3af00012c8174080027752086c816e08027b9009ed080500807d8f0001f080248837a80060c78878001e1b49dc0072,
  0x8000c508003a9013ce100780edf300012060aec0096081a47f0008a0800e08ceb400d032f67c006c5e262400780e166c015043d40c000e080413b000620800c054e4800460800dc90070bc8044a9acfc00420804c0d004930801c08093e50035888032080874700dbbc80423d6a9000221dedac015e07da70053a0804f63000eec80640806d4f00182482885b797c001a080095501ab708012c89a34000a080025f403278800c0804d81000480804e0542ac00120803e1103da4080140b2a4800d035db2800aa47990c0018522c94000c071704002e08000b549d400800202e28c0016080762d003ff080140811a25000278801001f1580008060ea80060080040f01a6388006080147100184c80045ad7f40018080023b0eca0c80987e6ecc00045be144002608003cb004bb0800c0438e800460800fad002694800e,
  0x4557dc006401fee4005ab5b70800780801387008e6880b649b154003c02cb540148080392301b35481525241d0001c08017230060d88054080d427000270801208000c501f19480660800133048900807e1edc2c00140ce2705000004801e1ca1e0003601b97400101d9424005408005d11b11ac846a0fadf8024c08005ab0073008094080004f2789e8806e08140fb003d4c801e08956ab00004080640803413000648803c038e80003c0801fff03de48801a0803995017dbc8036088c3510000688010056238010a083dc090001f481200c32aff0000048016080b3ed000348801e03d7ac007207b438003208128c006a280050001208004c10585248066079680000c0344580002080107900af54801e08318eb000088805408000590a5680809c0c9698016e0800233080040f0107d5057001a65400243f341c00040800a81028b6c8032351928001c,
  0x80d34300098481be080020b04cd3080ac080109307ed38809e0800d4f0015ac802813f1ac006012d10400260816abf0017608016080042d00c36c801411f0a40006176740003a029934001a080152b0052d880100821c07000078802008004930569488066080167515e8dc80881c785c00b60c29f000643ccac800c8049df80132080024b05bc2482040802b55000bfc81da0800599061948802e08014b1000ccc80060817d970000f080200367300034080025f63b6888078192d08009010873800549324300182095e24005208003377a2a8880300801b2f0743e880360801f1b002a5480aa08105d90002c8800c08010c13a4b90800608001eb08005fb009d6d002251f480001a082803d0000dc810e0800265009fb08028080026908004cf005fa100f031a100032ca97db800423843dc0006033c0800be0895d7f00006c809008024bb007d0480aa080885100083880540800709121b808096,
  0x8781fd00002881260802cef00988c805e080a6c900093081fa0801ae3016ed481b608001370136108012291314000a0803bf5000618800ca0d5e0005c0800065354b18805808002dd080063d00d57900320834ea70005a4801e0a45a730000088016080bd61001d9480c20d9fb8014a08483590001c4819c08012b5193d7c800c08008bf0020dc801e540408004e661c8c004e0c39900018080154913dbe0838a099bcaf00000c802a080022d04c2488086049ce4027a080098f51eaa8804a0800e1d07cd84804208006a102e1608004057678000206d324003c02458400ba08308030000c880120e962c002e08007b5ad34a8800608003f51523f4803e080008908000ad119a2100120808acd00319c800467d2bc003c08611770000fc80ce7a0620006c18ef78006ad6869c003601c7b80006025e9c01da080c919002298810408000e5080031d015501009a48b274009e0811f51000f5080ea0808243004cb48058,
  0x45f3000560826dd70002fc80280804417006f6c80540323dc00320803cf10071088024080006d080008b811601007808018550646108028080064700264080300809d5b0070208062080058f114cd4813e08006f110d72080ba01fbac02b8080484704b6f4828e08d9200012d3e274000a0c07980012080df870001a48036091d967000018800867d738007650eca4001e080006139c7e080c80e3cb000164a3bbc0024049ddc004208024b50010f881bc083fc79000120805c08000c70952b8801c0cf0f000c008013f3003930804a080325d00082c8022075d98000608016150e3bec801405b4840064080ae59005214800e08047710245c0830408002c5331a58813e09656f100000c804a055df800300800269016418800c23cff0001643bdd400740822c3700105480360773f0002298301c00500800dd50095e4805e919d10005c080009709ec48803c08000bf015fa08024,
  0x838dd7000084800e0811f8d000638802408376010003408012080574d00affc8060080ac15007894804008137c50000cc80060804219050d90800e04c364005a080006708000835ae18100480800959028250806a09011402480a92dc00d877f8e4005e0801ca50e68e080921b9c3400e8083fa7300006c81b806fb0c0030080066502f38c80400807e29002754802c080028306961c80be11bc9800180802ddf000af88026470fa4000c255e3c002810614c00202c7044002e08010af007c3880f8021cb8002e0807a7d01797c80300a56d5700000c81400804577000b44803409bae400389bb2d4001c0800493073fbc839075678c0068717a9c00360802f0b002bd080100800c2f004530802c06efd8000a0801a87007e24816201bf6000123a2ec400aa08063c5008e5880787f18b8007608002d7032c4c80680803b8900a31c808a0e3eb8000c08004bd0800655004e510100,
  0x804bbb0225bc800404050c0020080668b018f1c805e055f380032081141f00295c800c080083306bb0c8004080175d00d95c81f208002bd00f81080960806493004df484620280e002580334b000320c81640024041c440030080253d0012648072093a00000c08043a5000da8807608023f300600c80260800dd30535708046080108501c85480840304ec002408074b9005a0c8066b74ff80002045004006608006a100819880122ae744001c08001af00bf7c8008080668900047c8006084640004608003e5024ad4806015aa0400b4100001f667524800e0e34d0002e080028702c754800e0591e8006017cac800401c1028009208172b700042480a2080059f9439d080940801bc50d58b88248080025f061568801e12715c03160800d13603ed0826a08f01c00e403b4fc002a05e5c0002a098703f00000c810477573c001c08016cf0049bc8084,
  0x39b28001804cea80006101ab4007408115cf0021c4830cc4885c029e08003a9080042d00cf01001e080824f006114801a0342b00016081520500054c804805a3e400300b850c006008009a30c359481e059814c00480800595004b3c8026080434f0088288040080b39300178880740bcb7000100aa67000a80800af3005ac08020082e3a300010080cc065308004208028c105c6bc8022080b377003960800208005095e27848022084b3a100004880bc080084114d4608012080623b0006f48036b26630000608003352b9f9480be0800fef342768803e1b78040106a54d400434db1ac800589b48280272b7aae4000408023d50027cc802c086f48100007c80940804d5100083480aa0803afd053638800cd712f0005a63fd84002867637400021c57580006c1357c004060f354005a036f78002c0a9030004c0800f0d0011e8800e,
  0x7e6d4001608013c30146a080324589d400220c2e68003e4d95cc02e208910f100006880400801c33002808845208003550897a480060c7a18001c3ff630003e48d79c00a605bba80096061e5400200801b9d1094d4806a0daa180006080115900d68c803c02615400bad2861000140805a670020088040976bd80024080036d8e0da0806605a864001208003ad317a908030080011b171930801a08581c000608016db01f8b0801c08028bd021648804808025f7068bc88018080067f29eba8801408722a10000b0802e04e354001203ba300222076cd400ce15f31000a036f510002673f73c006a0801e25003030803c36c288013a0819def000bbc80ba0814485001690805e1a283c0036080b4670091088002613bdc003a02d6300050080eccf00031080a80800eef4ca180810204c55c0078025514000a,
  0x8004c707be8880120807a05001b24801a0800199057ac0800c0800ae503f3b8800c08023d5001d90804808368d10007008058080017f036ff08056093ed40016080085fa6de98809608017ff1218e4836807b29c00fa0ca308004808013190756d882e40ae8f0005a0800a1f01cabc801c08023290021e480980cd8ec001279ed30001c195ca8000edd14840004989db40014026fbc00b4080999100055c80220830a5d0002408026035804003a08002bd08e200801408345f5000058813c109da00038c9fb3000b80800347151980810a7f9a2c00580801b6b00e1fc803e0503c0014e114abc001e080028306bef8809e579a3c00c406d674026c0803dcf0546c48190080007f080008b076bb5000633b2e000ba080096b065004803e0800779240f50802a080025f24685481200808351000efc80b2d808880030481c68001a3514dc001c080006184abe48050,
  0x844a770001b080785abb2000060801343000e7c8074049264001e082957f000b90805a198bec00ae0800481c8e36080784c82f000040801877012e88803803c328005e0800f0b02b0ec80b60804955009bf0804e28c30c00b803d47c0020080016f8d7a4484240806ff50112d482ea0805dc100e30880180839f1f0000588024021c50000c0800653002f488024bc01700006080327b00068c800609254af000028802804cc9800180800fa300175880c623595c0050052f3c0010080069d50bcbc801e6cc9f0003e08000b508000ef0141a50016100004f06ac3880b601f6cc00e20802327037de881b0080020b007ab8802637c59400c609984f90000208024081f9ed000088805808002330a1f58800809369db000028800a080189d00b96480e007fcfc00d0080690d00255c84d09ad35c0036080f35b0039b88046081205b001e548054b3a0b4005a062a90000210a104000a,
  0x30a9800180592c800381184d8005a028b7c001e01a108002a02cfa400060807d03009e1880840806e7b001bd0806c9212a8003635278c00160801a4d033e40807409ec78004e08023f9000904827c08160870004cc80a80800f4701cedc819618000114699f88318080002f0d0bd8805c891ee0002808087710009f080060840e670001748002080b5d50039808036d640a400d00800f070040a48002080da71003b30806a08000fb080015b0129e500123399a8000608604f10000cc81820801b6b002cd880540800be912cac08064080033742b9e88008045c28006c0808ba30009108016929754002a8f5ad0000e4b3f0400e20bac300300037350001e080014b0c7104855a4eddc0006038000028b7164c01008003e5091da0802608006b900c79480160809e17006f48801e083f98300036c801212f5b8005608fc9c002e35c40000087f0bd00010,
  0x80022322535c807808002f50304f48028080001f340b3c810ed60ad0002a080d34b0013ec80ea08047b1048bb881803b4588029022052800580801a05001a2880b403ced0002408c388003c08029c30047d080668f613c0026189718002ecff3e4001a08051110003e88064043f8000200802f8104ef40803c09509800060802063045e5480360805bfd0064d0804e0b363c000c080de9d002e6480781e9904001e082bf010000d0800a0b1834001a3c91a800ae3a67240006900040006401c6c80048455178007a30dfb4000655e96800d808213c5000098801e01e4ac00600800d8d00bbe48004aceda401e8080057708c5e4820801f854007a8fb66000dc080cbd500040881bc08002230fb9d0820a080009507317c80c208069c1000308804090c8b800d208058a3015c54800c08001b702001c802a08002c50058088030,
  0x43292c000408067cd02445c800e0802a6b0102b08016772cbc001219d940005c08007cd3a56f8805408054710014608024d448a80058080033d080083f006529001e082a61f0007148008055744003c05fbf4005a0800409011210808211d47400442d54a4005408003d70239b4809414c724040408006bb0199ac80600804b4903575c801c0802113001344802a1d1fc0001a0801f9702e1bc800a0803e1d053d18800e130f94001c0806601004f5c83980804549001c04810e2e48880102080cc61000e9c805802e4f4000609b50800382d7d7800b801bd98002c0800529022ca0802e533424003c08000590360b4806c6e63040032164dd000fc0a707800a60806faf007ddc804e080b50f0005d080060800e6b002acc800ecee6d8000608015410040fc805e080002b12d38080189cc330002a08101ff0001748182353f1800b8080052f1b9a08800e,
  0xdea6400900809d550009bc801c089b5c00aa080004308000a7afa501028e2996ec01c21a7e2000d608013bb004644802a080025fadf160806c080134911c4788006153c6c0042080013355f57880360860551000054803008001c9080028701788d007a72336800904176f802f2187d340014970124001c0cbcdc00180804ded00273c800808007db003d9480ca08013f917b800806c08009355f9d48822e080010f48975c800e1087100058080015b08004b101020100440804a410087c880a207f40c00100802a650018548014078584001808015c1093524802e08009713b54a0802c08001df0307b8806a6eb86c001e01bf78000208156a900328c80840824de50000bc80120e909800ee0800c0b00c48c80de0964b001980bfa00028a080359b0011fc8190080033588cd1c802008004190093bc80cc08102ad0000ec8036080320900f8c880342576a000a40b30a8003c08011e70016a08096,
  0x8e7bdb00001c802aa376e0005e080486b006ad48158080378d000cc4806404b84c002a08006cd066a088018081a5930003a880620812ccb0010648106090dc030000488206c6261400523f7b48021c0800aed1597508230080110500241080100803b8104f0b08032080441704b4c4801e0226f0000c08009a900f6f8804608012df0093fc8122080187d0014188012110954003407833c00420800427006e8880200800b0300552880784fd828017a0f7d8401c8063ae4001208002a10814008010080119b003ea08006835e9c00f86f37340028083bb0d0001d48024080016103098480360b08e00024037ab8000c080214f12f480805019a5a00028c9f810021e32ac4c0316092ff49000018800604395c000201ff18000427e670001e0802395003654800e080055d045028800c01bb20001e0b359c008e08044650055f8802a08000350a58f480a4,
  0x26f78400ba0809d61001860804a0810a4100217c80ee08000ad0b6a9080fc0800bc315f40881402bf8c800180a77e800d2219e9c01d85eb4ec0050080492b000f648078027d1c037e080017f00c158800408006470098a080020802da100251c802260292800121a964c006007c5b40014081bcef0002cc8046080006d86b3808084084f5d700007880180801ea10142c8801a0802359011a44807804fb8c0028089e7010000b480120800b471c19d0808c080021d0db098812c0801253018f4080a60801cb500cf3c81ac08142270003ec80100800b6f08ba34806608001bb16cbf0800c237528003808003d103764881182bc458048e2aff8c012a08001f700a818803e080028319fc7c80182fb5bc004cc88884000608003052e5b58803e0802221003ae480280806dc300024c80ec08003a951811c807c080133700578480320801915001738801009faf8001a0801ba70daeb4800a0800125071c70800e,
  0x803b9f00046880da03571c00960801d53104318800c0803c17000c708018080071301688080880806253012c3080140d13d8006403a3800044054608001e08060f500029c800608005651e9710800608020ef0ea424807804492c01ea0316e00012422a2400560803fdd0183b0801808f76510000208028106770020008002c50800469005f9103480801aff0013008006095497b000014808e08027c10062588002080016f021e9c800a0804291017dc0800e42563c0004074034000c08000fb080067901c8e500e402c5d4001252e1f8002a0800d2b8cd474805a0803e33001290817c080049d00a1a880100800c250059b883620800aa9076fe480184e05b4001e0f93e800040228c00012bfbd64008656ebb000a631304400300804e3500dc44807e080045510ecd880080720c8003c08103c3000ce0802408015800460802627030384802a0800b7b5ede68803c080085d0f12c08036,
  0x67465400dc044ff4000810003d10198148154024cb401040807207000224842608014a1088d9080b201f08c00ce069b30002808003adc4bb40800c01a5680036082ea7b00020480320803c6503a4c8802265693400240800fe90fa0a480c2082327f00060880340800ed51915e0803201b90400124c8d7800160801a0301002c805a0800df30076988020080762d0002d880460e816401a601cb20006a08144ad00030c811a0804e7900097880b64a96d40064b9871c00d808005575bcc8c81700f9d0400e82f56d4021c08001b1019d348002080059901c1f8803a05a30c00201cc5d40012613370002a0c7f640006082846300025080163bd3b4000e493fa8004e314eb400160802f450051c0801a80a91c00ee08007bb22d190801e0800acf08247c84b6965ef80074080a65d003160800a080191500189c806e056ef00004,
  0x8079b1000528803c53f430003c08000710e5a88800c0803637005ee0804408179bf000118801c0800029220da080480b64900036081068b000ccc808c027b24000a5a23e801140807a9b010770809802ad60022c43f9c8003e9587ec001c1a0ae4003616e22800381b0ed800cc287b6002400800e4b006f208144080359900245880c008000590a1ac8825e90273400180800b3f017f448010080000d33642c801201c5a8002a39cdbc000c141834006c0800823040d1c800c386f7c008408000c5229f2c801a026b1001c00e0070010882d100001a117e44001608019fd1e3de0806208011594598fc802208025430b791880921d764c01264e6958003a1111740026080015b543de880223d776c0066319de80006022e8400c008001513eb914808429b50c005601b7d8005208041ab002c948110,
  0x82732900007480360824d310000688048080149f0625a8804c03d590001808225850005408036080189b2651ac800c37fd340020080033501dddc801c0a5654020c082fb1900004c8022066228000e0808d5b00029c802e0816bf1002310801a08005c9004d8c813003aaf4021e243e200012d73ddc0016084ff870000f0801408016bd006dd88022080806501394480c208004fd1df02081b0081c58500028082bc08000a70217c88030406818002a081c6d50000b480180f9264001814253c0020506e6400360800c83384d58802e08178610006548008081ba4b00063480060808c170127308004a6f668001408037f3032da080b40aafa4500000880340be5f00026083e61d00004c83660800dd507b158804605b404002a08028670046c8812e0818a9d001eac807001f4940140080794b01064c816e01f04000ac14497800b009c758002e080009d0975e480067355a0003c,
  0x8014bd0021b08006084079b00035c800a08001b727c090806e3cd78c000cc771640028080013d38ae7c80c8080334102a16c8058080076d16aea480264d188000a0c19a4001e208035c30009ec814408268c10000c484561413b800d83ef87800cc07270000285318700038080c1db0001408048080018d6ebfd0800a080007f0302c480120800a7b3f847880440805afb0067f08016084f43500021c801208001c1022f208006080060d02889c80ce0229e800040807295000630805a0763440012080019101b168803808060cd01d578800a01d454000604bf48009c0801ead002c108050295bd0017e080460104e5dc824608015290f4e7880ecd6e070049610debc000e080b2150004488054cb7520000a0800c117ca3ac80140808e51003f94800608006f1002218801008006490069d8804408276fb0005908010ad3790003647b824002608004cf00c3c8805e080030503321c802c,
  0x47f16000601a1d20004808009710e2770810808007cf03be8080627f9b2c001008202ff00051c805c080067f01f43c834046632c00d20a3a40001482541800c08c4a2800d808184f30002a88214080703300714080602d3a800158db15d0001e0f046c003a0803eef001c2080080f06b0002a076304002a080030503a5f8806a082243f000264803202a9b000540869cd9000178806a08063eb01ffd4806011d39c001e0cbc580008080c0050003b88076080098904275c8014080560f015eb48016ac9728006e6a953400100928d4021208006851500c880844397c001ea0801e2f006c848072084e0350000d8822e104a8400e6054aa0007023358001bc0a699800901ef10800080865d8001808037f1004aa88042022a240048081a75900034c8076052c38001405b18000cc2ab108003c,
  0x2c80c00b20a13b8000601d1e4002008027d10064dc805e96f840012209aa0c005408002656e06d480f6af9b0805fe08137fb000114800c0800aa940266c800802375c0066025aa800a003b088005a0800e9b001c5c803e0805bf101539880065c30cc002e0811d770002a08030080015182a3408050081ca53000f20806a0270fc003e08007b50699108048080138100d9c080600887187000080803c08008ad004bf880ca36683400800800083107dc4804cc29c4c001abbee7800300801b4701154880ca4d2c2c03540572dc0098bcd08c034c0800aed001b5480ec084f19300032c807c050bbc000e0834f8d00005880240800313006e908034180000b429528800e08070c300059c804647e20000420804681000dd480200b8e81d000004804e08860e30000a0801c08148fd000288804a10172c0012c9bd50005a08018850097cc801608001c10081308078,
  0x8003d70b6bec80c814ac4c004008022670033e48002080247900299080340965880030080c0bb0081d880720802b3d003aa48030177f24004e08000b515c7c88032080042d29ac5c80582fc094027801abe40078061cc4005a080040f0a4b00807008002ef12a4a0804801eb70003008b5b0b000030800606540c00060800e71015768801208109750000fc802a073020009e313dec003091d6ec004e2183f80016087e75d00003c800e02afe000540591b80024080099b97a99080400fe0d000540c4c0801a602a95c02f4080004708000590b433501d8080006d0d011c800c0804717003e64801e186450002c08002690e2b88803408007f7c3e97080e60803a3100107c8124080207d010c1481b88807ec0006080007f080009d4a378100060828d8f000814802808727c00360800c95001ed8801a53e8d4004c080010f08e1ac80180837bf100039c80800231740048,
  0x80004f03a128805c14a230002208001eb01b1bc804a0b4f08000c01cfc0001e9ca874008a01b0b000a64c695c02120802593007b8082ee03c56c000a08002571f76d080060804ce7001e3c802606c088004802a5f80022b3b86c001803d8e4007e08004930264788024080044f593c1080260801d1b00160c81260800e0900315880160800d87004aac802c92efcc000a080268102fac080360800407050a84800608525d70001088006080ab0b0037bc80f008000a708001f305d7450074ced48400840b36e400f605248000cc0808957003f888012024374001c08000e9028f5c80ba0800c6d2850188024a299f0008a04c884001e183d800006be09bc003c08069010003548090080097106423c802c5ba8cc0096080121d15eb788292080006b080023b04617d018e15180800461fd1fc007e080052f00bfd08006083495500012c8078137e140018,
  0x1474d0002208001af08002a5012dbd001808009c704b9cc801e08000e924c90080741bdfa8000a21e1cc009c0800277008ab4819e0800241032fd0848c768858009809e0823000008804c08002dd00dc5080804d4b50000652568c00100800b2d00189c8072239ee000380800281b7df9080160c8cc4003203b960004808000d302dc108018a9aea0000c082ba7d00057880480800f5300231880120804aed00085c803c0800c7700319c8012080682d0003b880366e881c00760802e3301c3e080260800347a63bbc80280801951000c54855e0802225008fb880420807a270033fc805c0801669019064804608012731239008032080be93003df4800c083ab590000ec80761000017231c4880022ec16c005208128bf0023d080260803cdd000b9c80a60913d5b00001880863b341c0024482be4000c0802b8d0039bc806c082403d00013c801682edf800e014a4580132c4a144007c08007e1008ff48072,
  0x800d2b002fd480240804e170019f4805a18550000040803fdd000b288038080a4c5003b488018038a58001008043a5018d68800e080fe4d0008ec801008026c907755c805a113628000e0801cf30016fc8030198ebc005a0800083133fa880cc08010b1000f8080245403f8000c977320004206374c00962daa9000c0038810005a14044c003008036ad013174800ac8b278004a11012c00062dba88002e08006651e57b480060801b3b13f74080502fada00040027a20000e6dbb7400700807621005f6480026bd260006602f5f4010801a5dc01780802b7b01f68c811cce49940372088d9fd00002880580800043080018d0cc7090020d196d800342157600032080909b00334c80640a9341f00000c807a080013908001510296c100120f830c00280804c7300078c80620802e7f071f4880a86e5768011e83219400ba2f6e08002c,
  0x834ce100014880286b6028001801f8a800020807d8f0016948052080013714b920804204c9d400ae01e6c000560800083062fec800aa59f000036097c2c00a83372b400200debcc02be0802a6d000ef880720834d3500023c802a25ff300046028884008abd93300014081309f0033088022069414000c080010f35dc24804204e3180018087eb77000048803c080033505c100805609851c004e03db8800dc57060000de0812c2f002c4c83de0800bc302230880e0080046901b8688004372540002a08004c1068e5c80120801475000ee8800c08006df0557d08018080326b019e008038080056502fe90800406eda8004404e50000760305ac03780822dc300018c800202aee0000c2ba738001e0800ae50022e4803a02d078000e4019cc006a02f7d8001e108114004a0809e27000d18801208126890001c4803c,
  0x4f6c6800683b0818000a0878b2f00005480480a376d700000c8012568e3000380223a000366f544c00e8085b6af00009c804a0998d2b0000108312179fec00be0801d0917af908030082b3002d808000bfaadf2081ae05ccc4000c08001cf09cd5c801a0897159000058802e0813895001ddc8056082d9190003708028080010700f96080020b636c00340a7fee700000c801a080159b081380801c080011515c558807408007e10069e0804604dde4002c08001c142125c80667cdf30000a131f640008306fdc011220dd08002a08010c90025a48044c3063400240800fb302143c804808000c7080014b15bfe5002816928400b60f0e48010c0802ea3022920806837f570004605c61c001a08003d1019e1082e219d344046e081313b001a50803c080068505c5d8800a0802c9300fc84801208013bb269d0080480802cef0171f0802a0dae74000e08005d5083600809c,
  0x26a498001a080028100db94801e05baa800d8080522701a34880900835e870002d8803613e22c003a080019903e8c880900c02b8001e0e070c0030076734005a08000fb01db98800c070c5000360801cb701be94800c0800b7b79acac805c081b5c5000254802408156f50000c4883e0e2e9000480801f51002580802c080377f000428801004b528000c12b2b0001a0fcb1400220820fdb000e588006753d14002c08314b30000bc8166080141b0057a880660857b6f0000cc80080800035055ab4801808b28e300001c802e0800cb3033720801408009eb0460788058a98678001431c0a00024054b98004208005990045ec8078080098909d10c83dc08003730700d4802a06a338027e0803a1501bab481f6081eedb0000f0808a08002230380ac800e1d6900000c0d2d5800100874093000078803239202400c608d1a530000888010354048001a080155f0d000c80ee,
  0xcf4bc0002080091d001a18804021295800080205280016080009513ce84801e04e4e000120808003010e9c80124152a800505502080028080026b008c28802c4dce9000ee01afdc053008029f300952483e208002a5080031d02769100500802141027910802e080006d08000bf05e435001808ce69300005480060802ec1000ac88008080877f000ff8800a5aedb4000e0809017000338801c675660001808059f50012f080a40738c8000c296ad0003005f6b0001816d840001e0715dc001c094282f00003c800808382eb0000a4800450ba640048080067f0036b480440826e5700023c80600800a573027c4809c080704f009c7480fa0853ddd00015081ca23d69401d408012cd00413c8018651d9404c0080c4b700021c80a20801ff3003600800c08018fd02be788032454b5c00100832dd1000564805a4beb50000208002a1579cf480a80803ab700346c80340801b65006a5c801e,
  0x31647c02720826b85000188801008008ef0031f88026089af4f000074801214133800b208000c101425c802005286400041289940008080bbf9000e8c801e5f1f2000c03ac72000900801bef000940809a0803199086cac802a53e098000e0caf0c0190080abaf00096c80381fef44001008051c1005244803202a0f8002808000c70503e88086092f240010043c7400b601fc60067e0802db5009914801c9b2104006c080002f080003d260215002a5c0dc0002a0800577007374801a080dc7500318880300800eb1097f588024175d30012c08011ab00113880400808d5b000198805c08003c7039d008064080004908000ad04099900300800be90041e880180800fd1032f58802a04032c003808004eb1a507c8028080b98d0001a480125615700056080064700b00c80f424362400360800551006b70809e08009a312f46c805208437a5000270800203289c00ae08ff12d000010800a,
  0x800e3b7100688018889f4800a0080108503c768800808007730f04888004576c3000720801d390028d4802008028130a102c80347db08c00780800fef0cdb6c801e4b78d800120830a270008ac804e03b98800ec08003fd00c52086820806f7900e934803c09391d500003c80080b7e2400701c472400da080085912d9c0805e5c72ac0006080006b0a70b8801a0221cc00a8ce48cc0024085e98700004c80360803145000a40804c2b23d80048080c133000168800ca87200007a08022030059e4801016a4540066080008b283920800208009c7006ebc803c0808ab30008cc801808156830000f48046080021d031758800c0800ab50773d080a802e380019205e70402d0661d7c02460803d37046cb080020805cbf001984804e03c2b000060800971dc0e44800a080101f2a1770801a0800a130b0f0c801e0800aed013f008078080006b08001df1c19f10006031f9c00a008000ad01e21c80fc,
  0x62072400320811bc3002690802a073d3c005e0fc00000e008002410f3940801e080071f00f92c802808027350068ac80f20800581164c5081f2a5b71c0006080262903f9e0872608039a10024dc801e08006531dbe28800a08000e50bb1dc800c0c47340078080025f080042501efb5001405729c000408000a39bfa8480065d4800008408003b93852d8802a080191b000a748090bdb5ec002431f65c0014055e1c007c37614c000c06f23400661438c800240403500002144f4c00582a83c400ba2f2ed8001a0805efd0005b4800a0800017c6b880802c046f580010080079d072fd880080801145099c3880700fb1a8005c02992000288dfa50005a49026c00b0080236b003014836608006ad002dd08228082d1f70000a080b8080004f08001670b241100260c26bb3000004801205e100000a19b75c002a08cb3c9000018804206e22c006e,
  0x88304001e080e1fd0001a081b02effc00030080143b002fe0858224383c01744e607c010208984010000b0806059ff50004009279000b0080b2c30001708028080d8e9000600802a080069d00648c8030080a6490016748036972c6000620d294c0004d1373c002408002e30a3674801e266010006638efbc002a080018d178d70800608086d700b69480120800fb31992c0800c0800d87011508804867d8080056071a140024084344b000304809003eb4c01e008001f30d7a3481d8080b79100083482e40813b1f0017fc805a37f2f8003608001511047d48012080045d023bd880340825dbd000ba0807808035dd02bdd08030605fd00066cc73d40006040c68001e0802cff0a7724803c080037301bd148054bd54e4001a5b3da8003c964ab000761ef2f4000e0b985800461d172c0032120e380046080044501830c803c,
  0x69f6c000654ac38005a31b78c00b60803a27000b1880e83076c8013220ec1401560800449260fe882dc08004b17b73b0802a0808e630014ac801e1925a0000808004cd004450809c0803e09044a38801008002d70b3ef8803808002e3009c6880e40800647004e4080063a51e400a808008c32f2a2c8190113de401d6630cc8001c080002f08000a310482100080800c5b0082908036291344000c11023c00a6386580001e08036ad0265d4827823421400880801777009354808c08000c7080031d0b31bd00ca0ea2b800ea01b35400fe20639800160803cd1041424803e0801f4b0058a0802808016330190b0801a0802c1700d21c800c0373ac007c0800af30095048026c0b740001608029e30008dc80ce085a9800220800e3500a29c8012085fcab00003080240294d8002c081d473001190804e08018770140148016080ce990001388026080ac090002bc806c08058d3004bbc8054,
  0x80096b0606608156c41afc00260a4e4fd000008806c080079f8e9db080fa0800107080017f02e73502760800be900d890804404b54800721f836400d20801a23015ee080e20803c7101041c804a08928b10000b880240800161052400801806abb002ee16fdd4008e24cee800180800139080017f03cdc900026831ac00643b804400360800a1f021f9080383acf000052058cbc001a127fb8003432064000260839811000454804698ab28003c080031d006870809235b7e401bc01bcdc02ac08003d100bb6481ec29a15400040807f39000c3c803810d06c003a4d9d180002084347d000074807c03c1d400603577d4004a0a9f7800a663ff3c01e80d3d840010ce33f40018030f3c00300802bcd026fac801221f258000228ca6c004008004fd08005db003e65001201c1d000020cc501100000480f60801e2b019be08016,
  0x800175901d70803008021e9099e10802c080006d0afc7880a808307850001188034089040011008009a32214e0802808008f502a930815e0839f0100047c82200802d1f00147c801ecb9568001e47b70401620668e8005c06ff20006c080646700086880460800d870367ec802a2d91f8004e0800871004974800c080e9690051fc80b008002cf07600c803a2b0260008c08178a300257880042e008000120801021005514805c080383300d6b4801c8f891400b60d1200004608000c108a72c804408003010aa884824c08003e50a151c81081820ec00f615626800a2080015b0800287033875001608002c500adb8804403f1600258080954b000190819008000c7014370805abae6f4000c10a214000c7ba6bc0014150c2c011848a8e4006e08032f302e7a8806a08000b305ad5c802a0800dbd282cf08020163b70001c080c51b0014588030081ff0d000078800808077810016888004,
  0x20acc0018093d2c002c08085ff002e3c80062eb628006601f9dc004608009256789f08048029a6000200804c2100baa080040802239001ff881dc08006a306bf2085560800463045f9c801808000e3080010d0ab18d001e08497d5000138802c08009f7007970801820fd80000a077a0c00626f9668000a081a93f00021c801208207fd000090800e0855c40010080366b002c7c80e0080359b0093a4802808077f300129c805a25f230001a32e274002a0802fc3000c08800448a3e0006204252400fa08026c306607880c82ebb78016603f444011c0c97e4004208000d3016030801e0ac45400540800281012014800a01c12800383b4ef8002208018d900330c80a831f3d4004408001011c096c807c11645400560800059a0c9b8808203ef94011609f6dcb00000881ec08006df715de0808a088f5c10000348052059628000c08007610408f08030,
  0x5a40c00be0804445003870802a2000007861ce480300319ec00f2043e6800b2082855b00006c83c611df480114052440002cd74548000608004b1003994805419cce4001208006bb00d970801e0824abb00023c804808193df000b148022081242d000480802a08052ab002364800e081d813000f108040da1570001e0806a4b00276c803e0807033005488800424d530000e08f57e500004481ba08002bd0738c081b8080392f005870800c6e70c80048080c3cb000448807c0800305008490809601fb54004208008a502478080182e989000fe17b60c002a0801867020e0080dc08001df00fb5881d0080896300c5988196c2597400180804bcb00bed4804808005d1009894802a080246b000738801a129e84004808005c90c6c1480a8080144500cd8480180735bc01c20800dd5052e20813c0800859009dc88036099ccc000c0824fdd000084810e128208026c2a7a50000a,
  0x80101f0029548028080011503a7dc8018096d140218080011b01b63480346b1e0400080810c81002e7c801c08037070006e48056357bd8008218a13400620800607005300801c08000ad067728801808006cd0044b8807208011a51f4acc80860af46b900000880482481380010080004f112d58802a080013708001df033b7d015e100001f6dcbe880100809af30001c8806e5a978400160210c000aa080cdc1006cac8036080002b070600805404787800182cd158001208009d9117d6c8018085996900011c81540e364c03e402be6c00de075498010238e17c0158081df270000d480760997cd700001881dc0d0af00034080c88d000258804e15cb94001a0b396dd0000088006080003d08c384800a0802ec300331880123a24a40032080b9510008f08024c160280022082580b00006c803e03d1f8004820312800242de0300060072c10002439bcc8004e,
  0x80092fcea950802208008e90761dc8006577560005c486068004c08028c10165f08002080122b0046dc805a08023a7070fa8801c08005090425a080249f3b2800324e9a54006c080552b004c24800a64e3180030033a6800a226d6cc004402542c0096082e4b100005081240800853490b4881dc03bbd000ea0806dcd00021482fa116398006a08019a30025bc8080093104001e08007514faf7880220800139029afc816870b5dc001ac929f00016264594002a1cd4900030080062b280230800ea47344002202ae10011c08204fb0002d88058438438004403fe2001181ba7d0003c1e367800200668c800900b2288001c3e3b2000a808000350800061c500d1008a0809ca300072c80061a4ab0001e0205ec00183c0dec0066192198004a0800de500128c811e86260804501000029080003d1f9c39001a,
  0xa22284006014152c002805fb2c001e15c3900090082f4bb000090800e0805689001e1c80160802d8901ed98801e35cd0c001e277d1000440801ddb09a118801e0b600c012408060790104dc80c008022e500596480ce08101a5002d08800608013910a67bc81320800827100888843c01a1c00078080187106bf10802c080ea1100104880a60f4dac014a08000a70459d8803632f25c001a080033d01dc38802208096c1001c2c8060080375d05f09480c2d04e100004100002b0c2b68803214be4400b208082930023a080c60801337076d4c803808002bd0b380c8094088d1c005c1d1e3c002e080031300c2888008080832d000bd8801e080100f42a69c803c37de2400280adacc000e0af37e5000008804208036bb000b14806a08488c900006087040845edb0002f8811802b818006208000fb01b8fc802208000c1080011b021c610008020d50001c09331800b008043bd022f288024,
  0xd2e00000a0828ead00006c8090081826f0000fc80420801d89000be880300827c6500010880480800b1500172880265dab7c00dc319b54025ac43be00226080201d0b2c448300081053d000174809e080025103dec880640805deb007170805008000ef54ff1080340800dc723e158802669521c0040911424000e987020001e0800ed1000fc4800c033d9c000a080022d32b06880320802ae3007cc4801608005510031f8801208000b3047a54807a0800fd100275080582c89e0004a551974004605538000320247f4013608dc9000420803d85013d948002080018502e718844a080026b0284ec800a0802cad0877808504080206500a1e88078080048b078e58800e030c040040083ccf700039c8066035d60002c0809bc5000bc8800a0804c070118bc800e0811f890001e8801c08003c7010c20801208022030063cc800e0811c3b0026e080ba08033b902432c80100800509015abc807e08002e7c46ad0804a,
  0x803d6f02fae4800e2c5d48025201d5cc014a089f91900007081aa0800b9301519c806a0800e7d008d18804808039fb01c60880d4025f90011e080353b001dc480128a2fd001ce080080f08d32481380827db1000114804e087ef3d000078805a080122305b0a480142ec2dc0018080285b000d948036080028108003590185f1004808047cb00b0e0801c0388680006080079f00ef7c80548027dc003e299ac800d202849c00ea0800ef9124cc081440802c09000908830c03602003420805ea5001d14800a080586f015be8804244cb14000c080132d021d2c801250acd8002c080157f1672d0802a58af44004008003d7014f7c8072080067f131508805a0d154400241dca84001a01cf58002e08000430800053ae7a0500360803f3d0080408054080a12f0021a880200803aeb02f46880d2023bf4000a01d6a0004808046c701a2b080500808bfd00071080e260daac003e0800b4728d4d08018,
  0x105d5c00683ec93c00180801a4d19298c803a08000c1032dc0806e2804ec03cc948b3c003408008334b7704805008058f9000ee481fc0802ee7004bcc815248e428010801d4c8000a0a22f4001e1967b8001208295030006b480a8080015b014f64803c03cb7c00200800eed067f64804ca0ea1400020dd680009408001bb037968804808116b9000348803c13a79000180800f471bfba080680800e1d0d90f0804c083acf300046880120fa65c00385c393c007203a040007e052d5c016e165f9801f208008bd004ea480e40801c451a2c64848608002ef009d1080520c95f4000c08cbadd0000248020081c6a3000c5c80280800dc9002034801208000f1080021d0273c1007a080045502f714803008174fb0003f4804c080422f000e64801e700ba8001e2fb71c003e2009e000403fc4e00012628b24000c0df044002408684e900003c803c,
  0x39540006608035b702850c801408994cf0000ec8010045d4400260800ffd0014e080100800a21005c4080d201b71401c808002875190b485fc0681a40010085b0c000208000e31cddb0800c08032b3000a48803a080521b0215ac801e082fdf1000078806c08000fb018870803c077b0801ce0800abd0f1dc4800ea1146000f40800e570bf448800211dd0c00045ef41c004a081e8650000e88016080139d012f84801e0818e710000f080020839667000044802a080215908db68801e0916fc024401b39c001e080a5a3000498800e028684000a0805cf900817886a40805803001060800c081d95d000578800c080647500043080100807f19006510800e08003b39197d4801c1055f40018080728f0004a48012080585d016068803008001df090b28805008035d50875c8810c0812a51002c7080140800c770028a8806409072000563bb2a4003a08008f50051c081380800043097350810a01a3ec0004,
  0x3e70e8008405a710020408000970fe5d882e209d2f402a095faec001e0801537000f28803608013bb019e7c80460e373000780800af330d0808008183590003c1c0f2800160f33840062348418005a1b96d4000a080035f02b740800c2b96f8000808002dd18edf8802a03f9640064081350700072c804e080742d004c20805a09683c700000c80060870dbf000060801408016390a01f8800a08002930069fc80ae06073800128c73b402c43af11c024e08039ef0569c0800a0800eb900150c804808000fb00f7448002080085100ab88805a08006bb030ca4805a369b30001c08000e508001193161b9005c0a9b4001ec0800a570230a8803601b76400541515ec0028080715f006d5c800208005db034d808058088cb1f000030804401bf5800de0803991006f4c806402a6e4001e0819f850006788020080035f045c088090080003508000b506a9d900d6080ac450027b4801e,
  0x80051b0c8f34806e085d7d50001708036080013d025dd4802a080062f00a8708018136420001c26d31800140922a85000040801e01f9f4003a08002ab541f508036023ebc002c0869fc1000124808456f414001e080003b08000e504b8990054082de000760802c2f001cbc801a088f009000040807e085d2590000ec806cc65f24010006b28c002a2c38c8000207f4b40066080025705ac988006080228702824480b20801ad712ca98808401f1d0037414ed78043c0db090003e08005cb04b5b48070099a8ab00002480020a1710004021ff3000720807e47008844801a0842913000038800c100001308001192df3210036137d14000a147ea00006080872b00021c803c39f86400480803ab70014348024080e197000234800c2e9b5400b60800373010f00800a020ed400320864517000038809c0eb39000040802d1f0023888026080b1f1002f6c800a0cf2880098,
  0x800e1d060960803c76de08008c080477d0033d080d24a752400724a4f08001e01d8dc00703bf844000c08005b3298cbc800808000c108003fb02f0bd00283951fc00120711f00014451fb8023e06fe1c000802c77c001e08005bf00f320804808011630015108508080010f0300c0804808004e199be5080261147fc000c08010fd0074b480880a55c40020082e04b00008c80dc2b9a9400aa08000970497f0801c08011834eb95880060801e4f01373480380801807267ba48040308244005a0803413000588802c080253d01303080044ab6c800200801145001df88054081a8c30001c080048e0de8001a0c1f6cf00000480e8080351700fbf4803008008cb003c5481866f56e8005a08001250e3c1c814a080001f0ab48080d80800665002d90804a0800f291597ac8042080819d0130e88054080187d0371f080042c590804da29e32c006c02ae94002608df1590000508022,
  0x863a8000300811b81000760802408003cb0055b8804608033f100bae4803208039af007e88804e75169402327e5358011c08006490040f08150080085373d33080605e6cd0001208001d3080037300ebc5000408024dd00a8b4803818888400106931a4000e0802ce3000c38804c0810337002460801e081e94004a0293300040510c90017c080696b001598806655c93c0010083a540072745bd80018080154103bfe8802a0800c0704ff748032082d9fd0000a080280800049080008905235100c0061110003008118270000f080540808d71001de88056082b12100058c81d46d23dc006a02c16000260800a31406c4c82320811fb3000ed081b233ff340040080020ba844ac800608006cd002c408036080274d0007d480ec74a5e400a00a7bf2700000c800608044a5008eb0807208000a308000df0a4155000613ee400092080011508001511160fd00be08004ff26796080321a73f4003035a4ac011e,
  0x770f805f8d0f638002c0811c0f000490801066b07000020801acf000fec800605f5c0008236cc3c001a08009f50e1d18804c08007613d74308012154c5c0024210594000e025f18002259e254002a080078b00c750800e32e874006a019f200050250b40004608001fd4115dc8302a05e9000460801741017904815c0d3ac4003807412c0036081451f000a708048404080004008008db033c00803e669a5400040800c730d5f6c804a08029d70012688142605694005408003d709885c836c043fbc000208057050048e0801e081d58100020c801608008c3001e18807e082731d00021c800e3141200006080363b001054801e38f1f80082081afbf0000b4805a080007f080051701e96100320946a230000148046080074b028b90845602fe2c005a0fcd50003628bb4c0050059d4c000608005275434188018080321d010a788024,
  0x8000fb40b198801e09a89c00020800313054b0880960852ccf00003480a6080001308002950f960100180801b47050670804a0956c4d00001c8046080983b010fb0806840f460005208007cd001ca48018084b0650000548042168c480006080ac7f003804800c0812dc10019ec800c087865b000024800604efc0002a7f84bc005a5b4c8800bc0817400028080010104be1080c24addc400280e28b4003c04fb6c0030080076d01a124809808030ef05c4dc806a08000b305334081260a94dc0092021890021a2f1abc0054080051700adc480da062840016605672401b20801fe716a830813808518690003a08028080027703eeb0801e263e7400080a78cc00a00c9b6400020800e1703cac080280212d0004a0807c730002b480465587b0002a083c8e100038480a80807b37002064808623ae20000602a6f40024080b1e5005b1c80760a27200014,
  0x80045d078a5080080c58c000b808002e7062af080200800683021ad0801e08b0b4f00002c803c08004e107a3ec80a003398400082a0c7c006408016bd0010ec807408015431e919484501f8d040336081cabd0000d0801c063d680006080050b010014806608313970003c0803e0804c0d000e2c80100800373024f9c8020088a4b5000064801e21f778001607a694001e100d40004408001859a4cc8800c61402000708a2340004a23f4a4002e73bab00030075b1000300802f7d00087080aa0da69c000a9616f8002a08017e100150c800809d1b9b0000148094135ffc000cb8815c00120802e0300e520800c08536800a408023830065808036082d11f0000948084d3500404380c568402e208016f9001958821c08009ad003a608006084f5070000bc800408364fd00009c800c0801843000d5c8044080305b04532c8064080008b066e64800e5700680028,
  0x800305005478800803ec3801080830d5700008880101f73b801ec08001cd00bac0802a080189b00363c80320800c311a4f8880040800b93580080801e359a54000e2e62e80052080142f12360c824e0800d556cc4a880cc0cee9002820844c1500042481da081201d000ba880dc08005930c372080060b13b4000e08067e5003698804608001a310e234800e038cf0002ac773ec00e45db7d400043a2da4014008009e3006704804604ab20002a08099410006b480260800517022040800c060bd8004040f968005ab0abf4003e0bfc4800345c86b0003004e930007a08075d9019a2c80523f4638009c08002091031a080a80800e5d0013508398080285b00332082e04dda2000e4080c655004188805008004b1007898801c08005b3c48600802a5bd79c00300b90dc003ea4a7f00070044e50006c03b05800985f9c08004c,
  0x802ab9000d38800209a42c00060800c6d5115088034080001d080006b4b777100300800067978e70801408060bf006ce88022081216d000264809e0a031800340a4940003038ece0006c0a1838008408000a3285a8080fc0acae8003808005db0085e8800c080044501580080340800a8b76a4d8801208389930000848080067a5c00540803ec5001dcc802408002a5080037301e35d01901204bc00e40800a97cea81c821851ba04002e0800989004fb084040846975000058803c0800175048fb0804228c1cc0024080008b2bdaa4800c0d7194002e25b270000e2f94d4000c08002e3062ce4806a5cdf780032080032b0cf094807c0803b2100503480964df340001e10407c004208040bd0096008012080842300314480320812eef000128808e082074100102c80800b5fe4003c070e74003608036bb00a2e8806a0814813000cfc80200800c77026ffc800a0595b000900800dcd008730806c,
  0x80493d002a38802a08000df0922fc8012869320000608046d500b9ec803a0812cf70007208030ad19c00008080269f00a4308010052c50002c080545f001af88024080139f00a9d0801c34e1980084080019108005ad016831001a2f9b1c0012038278000c02c9c0007208004ff26164c800608030290023f08118140fa000f808023630076d081da07fcb403160800bcb2a9ff081a40805fe70047e8818203664400520800dd5322da08018081563d000390802c0800eef03e858802a0803bcb00bdc48012aa2de0000c085bff3000028803408003716719a0800c080c56f0001988014080b5ff0007a0803c1073f8001c080049d02f610802608972c70000dc800a080037752f8f0800e0805491024bd480d6035fb80086339dc4003c080065506d5ac801c0800097207c54806e332a70021432602803e004ce8803b4081752b0002e08034086a67f0001c8802c035aa0001677d6fc0066,
  0x801237006aa480960800371276e8880c001d74800604439880048082537b00007880260a08a4001808005ab06830c808a01bb480400081573d0004688236080035f006b6c82fa7cec0800164b651c004208000b50551b8800c79b33000200650b0001873ed00002408002a51b6508807c08000c108001371025410032131f2400160811543000e10800c080193100e5988042081251d000d748002080013d0b38d080ac054648002a080007f17c844804a0818b270000b0800a15c8340042051cd8002408039bf0064508014037528000a08004c7004efc80aa068ba000040804be50003a8805408003f52695b0815e1a5274024a1fe72004c408286a5000b4880a003e808000e08089570005d48042020df801480804333002838801e0334a400420821b390004088018080019900fa38806c0802ee7028aa0801e03c21c00020ce1200006407024001e,
  0x7afbc00d614dc90028e083d28300033c825208000a308003cb03bdf1002008055ed0018d080064d35dc00040cf66c008c0b1d9400120882f81000040806a291024001a2f70f8011208893f90000e480840816c030000b48020093704000c78ea1c00040800277008d3c8038083adf500007c80100f4b3c001801e234000e08007510345108078081c06d0002e0802202267400444074dc00ae080170f1dc938816208077f90001e48192080028300c53080a2032be402820805e210031b8816e080063d1bb584800a075738004808054f70002b880120849cc003c077b1400320c1408002808030a3015a68807208000fb01655480120809a5500c330805c081ad19000478803c0801acf01d20080400803ee1000480803e082dc730006f4804e61c8e80070b89ea8007201ad6c007e080006d080041b0589f900120b43b400ea01fc5000bc08000714339d8800a,
  0x805f27015348802a6baf6c00121afee0000c08009d9007b488140080e9170014c8800408000c7080040f0228c1000e04132c0024080047f00b4ac805801ce24001a08008bf00c27880360cbc59f00000480e8080becf00023480747cdb0c001c02892c00740277dc0058080157d03179480560282b804c0082813500037881ca0800239015dac8088b5c0ec0180387d44000235c470000a62ff640068080578900052c80160800c892ca7e08012318ce4000255cc880018082035700038880040801349008040804a0806f9d002f8c802a10a3180030030998000c08184eb000ee080060800f67001b4480280803b9f001a7c800e683d68001c0472500056080026b02b5a480e808005cf296b5c800e0f45b80058080263502e6c8800c045bd00036090e9ef000054804208004bd0ada60817c2643b801d2080145900b16c806e080260b0d4648801c0b8530007a,
  0x8022f7010698800e0cf7b4001608007511240e0802c0800dc7024848806678049c0078145bf4020ad3f2380184171150002c195a88000a08052db0023ac8014080512500c68c801874dc1c0016080003d382d40800c0801a03083fe880920808a410004f480fc0c27a405200801a890067a480a80644c4004e0801ca3002ca080480802ae3001d10806e080cd5b0033f480040809787002c04803209b648003013acd80064053760003008000c190df80804e0802069008d0c808c01ad7c004008005d502e5e48002a54cd80004080332502fdc08014025ec8000407e750004408001b7095c68801c3f4050000c0c68b8002c08002e72e15a0803c03ad3800220800515099b7c80f608087bb00973880bc081981f0012408042080cc8b0004ac85fe08025bd0044408030596fa000a401ee0800c60802d1d005cb48010080df370009cc809208058a30043d880b8,
  0x7479d4000408406db00009c812e03137000be0811e87000dec80c8031ffc00120816c630005c080280801b9d001f5080500a94900028442200003e945bbc0040028cec00360803a670014888168054d980156100021d09d0d480c60803e8101ccb0824c08000650610088302a6a0cc000408002e701e5c48026081320b0000e08042084852d00004c802a0823b8d000208801c0808d9b000b7080320801e0100085480160a2300008a01a91c007a080157d324088803008090370001d8801e08001bb09b5fc804c0807de9000324800608002570ee0988008080138b0015f8802a080018d01f07c80b205e1100024965a4800080800b29009cc8804e1ed174007c08022a3009f548014080646700245c801808b8bef00002c80cc081423300012480ba080100f001ca08460364aa000840801c330353b8809601b1d40072080069d01e4f880300803a150559f88012057d8c00120779a0003c,
  0x158ac4001e05c62000284f407000620804705005b648052080269f002418813e086bcb3000024838a0593880074080002f0c44f0805808009070afe0080aa05194c00040dc5cc0030200e2c004408099fb0030dc805a088866f000128802a08060f501b8b480be08323c3000078802074cfc80096708d4c0006080062b69d4c0801e08620b90000f4809c0804177037e2c828008113950009fc8018129cfc0038038fbc001e08001370790d0801c200000d27af688038080078d00f99880066fbc5c0054083139d00011c805a05eae0018a080254307a93483c60818451000540803c0800821004cf880422b00ec004a08008e12ec3308022080160f002f04802acc27a800c808e165b00003881720d8b3400380800a7f00aa3c808a08030d7043e208186185374006a3d7dc000560800dff04ec148016c28d8800060719040002025648003c05a32000c6,
  0x6f3d44001e080051527b208803008023bf00286880060800b9b0a476c8030080077900ab3c8056080010d19dc208022452f94000608008a5394ad0801e08005d100ce948006b3fc28009201aedc00c008035ef002894805899bc0400680800e7100140c804208006a3018ce08012080254b00072480341f9cbc005c745564001071193c00182d174c0024a89a1400f60800b8908041882c6080017b0800469023b950358080259300a79480a8c0a9ec00240811ea30002c480900817b0f0002dc80780566ac00140341a4000608002cf4f7f80800486b9f8007a2b208c000a0801a7d1d3a3081705d6bb0016808442450000408006080d4b100401c800a0800e6b10506080300abe400026a44ebc001e082d4b7000758804e0808ac7001ba48046085282500027080985e04200076080b82d0004bc824808003e500d4fc8016080c173001c6880420813537002d3c807219bed0001a,
  0x604404003208bd905000058800408001b7126cc08006080e4af00204c805608000a30368f880480801e13000e688042081665500298c806a685b6000420a7b5c000c22014c00b603a6e8004c080002f962580803c91b1f8004a0a7b6c002809e790300000c81c8080ad5f00209481760804f91000748801c9ba6f000300801981001b3085180400a00072080fcfb000d64800c081b91100008c80340801d210fd8e4802002f95c003a0814c8100079880504e5b7800a6086c86b0001bc802409fa9b700000c801a0b9e600028080002b0854d0807a080743f000aac80780827fc500050c80300801d7b03c5b481f205a818004032833800020dff04007e0800bc3074f6880280802f0500fbb88012080253d08b6bc802c080063d1e9ff4800a0800065080010f0be5a90048080016108003970418c901580802821037e2884140800e21018ee080dcbae148000c1ef990001e313854001a0801fd30577608046,
  0xafce4000c0800f5b00158c801e0a8a3000420801cf901018c802eda3b50004e0806b57000bc480c008337a5000174806e02ab18007c080079d027780801a080059313e9a4802e2eb2100084080098f0063a880140805bd50002c0802808002393b8a1080380802b99000e0080226cc27c00de0b5800000ec78e14008e0809151000438806e08001c90859e4801862de5c000602b07000662c10c4000608001e700e488814a080132d00c7ac861211cb6000fc245a280006080020b06dd448058028ecc001808187ed0001d4800c08008053d1ff480549ac4c4000c080143b08e29c805a0800295024630803008178d50016b0801e0206dc00560819bad000188809cbe7d50003a080116f0086948084031254003202f5d000225557a40012080074f003d088060080023b021948801e08032d1035964802a911b08001e0800bcb01da9c800c1abfa4000c,
  0x874a4900004c80489613b400c408089fb00038481403fa71403600801a7b008554800490222c03b60800a93b37bb080780805bf1000ce080220801ab100162c8074c1222c00220d9410001a4e287c000a2e3e780032da62b4005214b860000c17dc1800300334c8006c4f16d0001a3717f400100807e4100029480020d893800c06a9e58004008002e703616880067a17a4001874e2fc008408076db01172480c2080040f012ef080404fc5f0001e60419400200803661009844801c08113ad003564807e0800551041c4080122a6fe4002a0807f3900367880420800751019d34803c13f68c008c08004634e046c80040428dc001808946df0000fc8006400ad000b4081acef0001c8805008009d9286258807c2802f0022208001190162cc8030085ebd90000e4861ecc4bf0002c08005b3a157d8806408000d3080080f0127b10026,
  0x4cf5001ce0801ad70113dc80a20803ec3040590800631bdbc0330080014b0800167024e4d0234080023b1106dc81ec080904100cc9c8008053ecc007c073d1c00080e76bc002a05e828000608adeff0000a4806001fad4002408021dd04c39c80520800871027300802008006cd0b9240800a586044001a150ce801080afa3bb00000880ae03592400060803a1305f30080221b68ac004217f448007202b89c00920800d2b00a670834e08b23ff00001480e8a5a61402880803b39000fb481b80801073001edc8064084b53900012c8104863fe4004e0dedb8008808063c5012708803208797c000a080120d20c0708036034974000e08027b901f4d8803add54dc00080800d2d083aac80460800943a018c8802c0cdee0000c0459380036024f4400280803c6b000dec8032080007f08002411e1cb9004208036af01103c8028a8af2c001e05f478009e,
  0x5d139800140809a0f004730804e084777700024480280dacdc0036080024b009b8880120805cf90173ac804408003e5b9781480340803d030019d48006a2ad880060295a58008a08001f701c1dc802a0816735000e70801e0ba564002404617c008c08090e900a67c80127bf7d00072080dfc300629c80fa0800d01213af8809e22829c001c081b54d00009c805608016d9000ba8802408001af0315b0800a08004551123bc80660743d0001a08000710800119080e55003cc3eaa4001e85a34802c20802e01060ef480c6080151f08a888800caf0740001e03bf6403e60800ed128206880424c6d44001ec82598007c080a3db000900800c081ac29000108802604cab4002403013c009a6272a0006008007e102b6e0801a4d854400120805723004c588010080e54b005d1880962811fc005608003b901d810809c08000a308000a761e389004e0800c5f0099c4802e08011c50012608018,
  0x8037ab072de0803e08001c901f6e4804014b0d4001ad372f0008eae20ac0024080148d08a1bc801a0495b800400ecbc801e2080181d010cac810e1a178800220818dcd0000e480c81004ec02564f1058002408004d50d3110801808052c3004c808066200d6c005a0800089526500800865b4f0002e1fd4e4001808022ed00f90c83900aad5a900000c803608039af031ff88014162610000a03a83c0020065734002a0802ff90061d8805a025edc0006080075500a29880160d90bc004a067418009c08000830800167381ad100fc0841a2b00006881ce0468bc000608005cb04f79080701ea89000240807525007b788018080017f00dfc880420801241001104800e08013810013b880a8080044f0b24f8810c0802683008670803cc5bc68003809fae3100000880e404d86003c002752000e20800043080028725a69500180a19fb300000c8024080020b016b548036,
  0x1526100002553d24003a08008bf098148804e0805c0f00c69c803c0801025006dd4806e08075e50149a8805208013eb000fb482b428c7fc033c0805a5b002314803015b69c0046080417b0009a8805a0800955002b8c80560800853002bd882580808065005b78819e034664002a08000df010a1880040803bd7001350804e54609c00065611f8000c301dd0001408082810002a88028054a38001e08048b9004524804401a8cc00c020eacc015612c2d8000a08002410091748042080035f047eb0802c3a48480028085094d000048801e0593ac00120800d8d002238808c459f7003166f831c00180d170c00ba0800e17038400803c8484d802342689e000a4043b08007221474400100807597005f34803e6fa1a800180eb228000408003350c9ba080182bfad0011608011270081c480a8080509300932c81803c2dc4006a,
  0x806a2b0005788064080161b031830800c080071315c19880441219700064110f58003c0c9270000c0807e67017058801e08148e7000b6480500800a8b15071c80520802ecd035f28803050f148000c08000950d92c0803c08000f119a178805408005c908007370026a10084337098001208003f52937e4803c080078bc41dcc800c1ac91c0096261b28006c086edfd00012080060802b4f0056ac800814de84001c080004307b96c801e080281b002a30810877c640000e080263f02cce4802e08000ad015c7880ec08001a578ec9081f20800b9b01d8c4822608016f900a5c0800608009230021b4800e6cd7d800903733a801320802d3b00130c800a0800607007e0080380800fa30da81080ba080050b0416548282080160f002ab88046045ef40060080003506f36c80200811ca70002e4802a084167d0000f8801c0800029080026b08f701000812d570007c02f028000808009e3008ea8809a550a3400300af3a40012,
  0x34f68002002e1080034b6b0b000083788e0000c187e5800843747800004080159b000b28810a08037d500119c868203f2a00080080decd0002e0801e07a80400180808c53007a9c80ba08016db000e808048080d9d30011308004080444500127880145501c00088060db000443ea3b8004c31d610001808c2f69000060801a081483100163c802408015d721b68c80300801b5500aa6c801009e7fc00bc15286c001008bb0c003256b29800220a18a2900000c800608000430668b880248b6710000e4440f40034080115f05922c80200800cb50013e4801608008c300ba608042080e7cd001a04800e08001010245c080d60817aef00059480ce0804b0d000308827c08044a501630080ea2488cc005a0813ccd001138807208435d100004c815608001a308270880fc3e7d1000ac06b20800f608040eb007ddc80aa4b4cb800cc15e8400024,
  0x208a4002a08005cb023c58804888cf38001a08004cf06871c80dc081147100066c82e4080050bd58ac480160831117000168800e057f3400d008165b500011480120800071068bc880260800b470375748066029e0000a8080576d00197081b00854cb500005081364ddc6c00180800125023f0480600804a0302952c804802312401160807621001298803a134f6400360597480026099c9e1000014800a022128006c0801c8103d920800e842d5c0010186b4c0032080014b02bd80800c0a29b8008208001af00b61c802c337f0403c6106a80003a08225490004d4801484445c007808032290014bc8070080458f000b0481f20802da900129081381d1b400078080041900c210808008000b3036130804c165f78003808002e7071a98808ebe9a640042080188f01e13880200375c800120808f2d0003a480423528400030080570b01ed60806608ae66d00002c805e,
  0xaed54004206e578005208029e30165b480b0230fec03c4080014b0528548024446f3400380dc6fc0012193fa000103f9b400060070e000056149d94006608005bf1df968801610a754019a0800edb6028488088080016f32be78806e080326305585c8046028050004e0800b2300167480b00ab50c001c0800233080043f0245c5002a0801ad70fc4988014080510b02c00080300734e000120802543057b5c805e32c0400134024d480238080c28004e1566b4011007f06c02260804ccd03a020800e0803a030018bc80247489fc005480d61400ee08068c50002b881341a94100054044038005accd8740040080a937004674808c082c9090006dc80a2084248b000208804007b9d800060801343012714800e0821ce5000170800408003590ae8e880a2080243d0b5be480301d8bb4000e384878000a080174100108c818c,
  0x800095080014b36916100224b09fc00180800925056dfc800c0800e87008b74801e0821547000168804a129a5400181dd14c000c80960c000c08054c500f274801608002ab03e2c8801404eb50016c0423a803720804d0500201c8170a43d740142080187f03fb10800808781610000208018bcfd500028a1f46000260800b6501e85c806c08000ef0b8e14801e0800223089d80802450c2a800420803a79000eec81b005e9dc0052080011901b330809e5852e4008808058a90221348006080cbc300121880260e0a2c002e9353100036a9cb9c0048080023b030e048062213bb0001c08026c30dd388804e0a1653f00000c80ec08011c5013ce4812c0c36463000004804608021fb000c60822e5ff70c008c0804369000a9c81ae3a9590001e084bd190003b4806008351350000848050080472f0132bc800608033a308ac6880060800335032bf48084081663700043c805808043eb0004ec802c,
  0x1a44400820805f5d025db8801208466e100015c806e0808e730027b8803a550dac000c53d1a40008192224001608109c900231080a2080059f0087e480ec0bbcc4003a0808321004f80809208001eb43393c81182c46e400321406c800cc08e140700001083c008057d300085081b00804bbf027dd0826e0804e1900117c802601b008000c0d5c10001c08037f70175988002080432500182c801c0a45ec001e0800c311edf20805c08092b900288880104057f80020080058f516148800408012cd004a40807e080112d0015cc803c02ae7c0030092745300002480660835e0006c080f89f000198808604d744001607da30003803a660000c0831477000358802408001a500d940809a141f9c01040845b2100007c801c072f9c02fa0be63800bc25b02002ce0801147326b2c81aa0428d0000801e9a00042c55c3c0018083d24900004c80c6,
  0x5d162c001e0fb34001c408b1cd90000888046577f44017c08015830b626480ba080061f087dc080e408000e392c9c8801608030670004ec846a070468003c553e80003a08004ff70c7c4801802de1c0044080011b0861dc801c08007e1700344803c0800a491529ac802c0336c4000a0805cdd003708803c080006108000a7166ec1000c080293f03ff18802c055fd000b4080062b16fe58801e080490304171480360801a4d029e4080e208003e5109314801a0aeb68001008000df2fe9c88026021ea4000430d3d400a21ccbf00056c4273c015c08082150124dc802208c05800122c6f6400d20805d4f003a208090054300040208037f303080482f00802f6f00235c801228000052e6c7880180807f33001dc8805a0c21fdb00000480f60806fcd0025588034047940000c08c8b990000188014999280001c1b54d80014aac1a00078a2865000060877e490001ac8024,
  0x3318b401860801dc5003de082ba080644301706c82140806fcb006f54807a080068315505080a80813951003980803416c278001a0800b6f1ea054803c0802e3f004bd4820208302e30000a8802a0800cf1129d5c800e28a158000c0801ad700122080b871b350007208000a7041db4802004458400184ed10c004608002f9258270804e080152501d4cc800608005930079f880e008021d703a618801c08007370285f0804408151e50008f8800a08013af0194048032428ff000c00800dd50601d0805a08003fb00c83c84ae08000ad03a920832c08243370001188012745ad40028080011902262c802c08005ad06391c802403b3d4006008c1e8900002c800a2603a0004a19df44001e0800b650043f08046dd966400060806b2d01528880a808007570037f8800c080359901a3708008080430f00b8c0801c08016751a76d88066080fde5000f6c80740800bb7008b7c801608000d3016f08803e131d4400160676800102,
  0x80047f0231fc803e161f80004c066a0800140803ec9014140801629f57400a2080653900039080060801c3d000bf4802628f0e800660ed88c00042da38c0018080055d10257c802c082a7df0005bc80160800a8500855080740804997001dd880400808ebd000c1880ea24089400ce09f50800640800fbb009750801a08006c500346c803033dad40036080026901355080d0156d500126082be6b000144801407074400401838c4012e080002f08000530cc1a102dc08027c109b67881903dbb5802b406cce0001802a3d00004080076d009618806608031ed0006e4802c091dec00a60462d8000e266df4000a081a1d1000678808c5670100064080038b0c62e8805602494400041bbb5c001a295000002808008ad00e07080d808000470800233054601001808349000446bf9780006080041901dbfc80180c78d23000004803408089c300066c809c,
  0x352ca4001801e41400ae0cca500030180001d0bdc90800e080086905450c807212253000fc082d56f0002a881c60a515c01140802e970b3c04800e0800bb7055228804c022650000c080018d067698802a08026dd00252c805012ac040004080074f7dd09c8024080e3c5000d1480080802203001024800a1d601000ba09749af00000c8042080574d02713885723902fc0010054d8c0012080229f0a03b0800208022f7004c94801806991400180800acf02babc80301b667400a80800f5b0011cc802a08029f300a6b88004082af590000c08104080295d0028e880a80800b99084a188076031ca400140f2a1c007609bd9fd00001880984d3b1800d65defdc00380801d9901732c8076042930002a082afd90000b4801e0801b25000d208012080037111c88c807e0802bfd014100818e0810be50054148094080107b005eec85b208006230ae2e880320e7d3c004222e350003a,
  0x87488003049bc8801ba0a1b4400f2080c6a9002b10811e06128400543085ec00124f9bd8001408002d764d200804008016af001f8080380a77b000185d99a0002e7038fc000cbe584c00aa08016ed02ebe880d0d810f8049e5ceb3c000c28ffd4000808003b3020b6480480c93bc00ba0a0690000c556e68000a080023b0800709006bdd003002bd7c000e049bc800460804dc90153b4800e0664c000b80803d7b00ff30805c0763d8003005a068024018eba800cc801be000347263a800e608019990011fc801c07779c002423ee3c000208dde9900002880460355d401980800a3119667480e650da6002f40d8e180060080607900f9388070476fe80006c3510c00660800e7533e28080120501b4000e0802bcd000a40800608003fd040b948016100001f74d2b88036,
  0x800137015ea0801e080009701b06c80088299e400f6082b17d0002c88076093f52f00000c800c080045501eb4c801808019810115a4803c084c7f30002ac807e0802c77001440803219c5ac0042065608001808002ef016f888010080028d0b2908804e55568401040800e5d02267c80a608026ef00595880cc07110004da080041b1fc3a482c4080279d0033248086081a8b7000868800a0801bef03840c80600800b4702115c8032080202700098080060801a35000cac804cd7f49c00c269ae2800540809c9d002590801e06fe8400700806139001af4801e0b2ae80012080c3e9000774800e057128001e0802fed06404c8006030df000e8080009708006c5022b01000208f343300001c80de08007610185c080940813d570005b88038981c0800420594bc00d00804f49000a2c8228080511100cccc81b61db458000208003596d198c80940adbbc00200bdd149000004803c080013d013a3c803628ad880048,
  0x3ac36c000a08000df01bb288006080004704aed4802c043d0c008a11ae5000a20b6b3c01ea0a681800860812f71003f14805a08243af000218802802ad68004808005930047b88032080135703febc8004080a291004aac8080084622f0004f480e2029238006601fa0401161daad001300878305000030801a4e41ec0162b3f6480058207a38001808016b5001998801408009a302833080466ff69c004208024410230a080800823a5b0003e08016080ea7d004e0c805c1df76400d06cdb6c003208006d90035488012086d85f0000ac802e08003d71a69888018079c08002a083c0cb00003c802a08002691f3020804e080103919baa480807db6dc00820800071127b0083440800251456a5881c808000d32b79d881f80bf5a8001803b82800880810237000d68801a08032b30247fc801208005d501d7a0802e080044f003894805a065610009008ab700048,
  0x8009f505f2f0802208009890f6c6c802408003cb09c2048020080061f00440c8048080248500079c800a0806dcd00036084e008001670b3e2080de07ab74002a2b5ab00026028d24001e0800de72b73a88012085c48f000064806477cd24005c080016101292c806c08391d50001f4804601b300000808012df00e090802a08005655e2bbc805a08003d7004768805e0801c4b004f5c807e080016f45ebb080c2086599f00011c801809d1c5b00001c8036180cd0001e08050b700edac80667911c8000a601b2400c808760a3000044804008096d30002ac8090084a3a100045c80380801a17000ea482c851f2ac00622f1d000010080ed55001560801a03cbcc00340800b3f0050acc0420462c0009808083410009b08130080266f00db3080ec0806ebf00561880300342e800602eae48001205535400c4096011700000c8038087bf130000ac805e78ac20015808a35000dc0846a8021e,
  0x37aff40092810d8800406e635800064d1dd40012092d55f00001880380806817000638802208005bf019c14800646918800c204aaf4001208007730147d0801876e04000180800a6f2539d08022080004f0b9c04818e0801d5d02fad080761fd2d40018bcbfd4017408009d900c30c847a046fc800bc230e40005a39e4f400180806d6100761c80587277ac0012032ef800321359ec006608002a100cd28801e597ff400660802803001390804c080159100b808804a270a3c004c435924008408003df01b4a480080800f290204dc8082536730001e080283f0006fc80020edfd0004e020ce400100801b470012e480ec080024b22c23480762c09d0014c08e9459000028803608012730072f4804208009ad860df881ba083397100057c804e080045d00f9d88104080215b10135080365c4e9c005e0811fcf00295880386ea6280054,
  0x8f085900003080cc6afe18005c08040b7000980800410a2c8000c080004708001e718c36100bc1265a800ba2bb14c013c028c44003e0800b6f0062808012080045d27ea5c8018023f8400421d42c800900a671800d608008c31651a4804a08001850121b8800c08015b50014b0809a13ab5c003c0800c91008d3c84e8026edc002e0801c1906e988803608020ff001cbc800e04f3f000280800551012a80800e080088300aed48106032808001407163000b2080f08f003a1480fc080038f00b4248042080173308c55080320dd0540016080236b000840802402ae2800203d3df800486812480006080434f007d44807802eb7400160802eeb0aed80803eb0bfb40078080f02b0005fc827608004a30e12d881e60717d401da07a9f8000c0816baf0007f0802821bdc000cc086e380068080a153000aa8810c080074b00924080840223680006,
  0x808ee7011be4809009a899f00001c803ca3d2f400f05f5934002208000c51da5d0801e4544dc007e067668007208004c1080076d0055ed000c08003d700d44c80f0188cac010e057f6002c64a363c02680e7234008a080081501e990802008086d70016d0801c0304c80048120a980012080274d03c2ac8020080062b3ae4cc8030080059904490c80786144a400d25ac9500222bc6dc400e4082b74000a057db000140806113001358801608017e10222fc801a080003508000830dd4c9007005ba2800a204baec00380c56fc00542ab3bc008255db68002437b3600044ad579800700816da100016880980858f1900018880d0080050312f7c881f802bf680086080144500d744807c08036ad01103481a4080067900b91c80de90aef000800821c0700011080700801ecb001ad080260800aa923e0fc80b409105400300801f4b0180c48076,
  0x17465c00a2080082701251881d8080006b068478871a416fc400306826bc005a0806be10100e0802c043a98003a08020e7009fe48002061310003012e8d00082cbd4bc001a0832a770000e8804c11b0e00008080021d014950804c042348002a08000d312b9ac8026740308001e0227ec00464fd6d0000c0800259658d5880f00308b800800801db70b05e880ae02b16c002a0800c5f001a3886300f90e800be0801aab002b748090139f8c0026082c9150000a080042e75f80008cf81f8001608053f302685c8056040f10001c318df800660801d3904428c803e13fb10001c036678002a41a4bc007e06ce8800180811a250004688044bddf3000c6091f54000c062714001601dfa0000c77f7a8001e0800151a302848006c939c000960813dc90001a48090082d9950000848014,
  0x8cb60900005480bc08016bd001604806618f788001c3e28f00006140394001e080011586c1788024158040001e080006508001b70672cd0060080109d01f20c800c0805c87003744801e40e6300012080010d0139d48072081eb7d0000d88024080017b07c1a0802a01e71400b6402b6000f0021400004208031b1004f24801808008e10085b4802808256f9000a4482e20803bcb024ca881b82e0318018c0a6bd1b00001080220801cc900501c806001bd4400360bf340006262503402940210d4005a08000ad0800101015861000408002f51a43d880141c64900004717d080054235bc0005a729b0400069ccf000024096c753000018801e080148d0b747480363b69700068be89400024173398003608018d900446c80420807b5f0006088070054c180012080553d01da84801e191988000c08000a708000b39bedd1003c080143b00a0c8800c080526d000c608062,
  0x81370b0000f480167c0b780014197620003616610c001c0804a8700072c80c6080023900b6d0864e0803e0f008ae482e205e3b0000808000710800493037b41002808038cf0059108030082791f0005108002087ea0100006480125306a800181cc13800240800935306af0801808000ef080035f03ea41008857e6100060456ed00024049728002c0800b7b267a108004057ee800320800841016bc4800a08001d3080077300eaf1000e230b0c000c0b0d4400220803ec500187880680809199000218806608007b50052cc80100806c550088a4806e33824000ee0800d1f00e8a480f202d500007801b17003420802615008d4c818c076d2c03900e91ac00120800115035e3080280d61a0002021b4a0003408002b3120a08800e134b7c000408002f502a744802a8250c000620801ca307bf64800c3c44ec006a080bb1f0078f0809640a39400a82d9ce40024,
  0x2c6a8002809eb68004808006fb008ce8810a080069db37a7c80be08007576aadd884da0780540014348a6c0052586ab80038080268101191880520217bc00de09c768003085d418001a050e04003c0d980400100800ce300225c806c080e47100264c8080119cd4000c03544c002a0802849001d08803c080856300b71080360800b8d0032bc800c9283e40018085ec0300013c802808009fd1adc6c80140808a79000304803c1d88ac00540800aed00a6c480700a7cc400da08213fd00149081b4080026923950885a00800b510a5a98808a0a401c001a080413505440080420234ac00780488cc003c08f27c005408008bd034c1c80360800be101d300800c087248d0000388028934e480006080026b0780b480260800f53005cc0809c04746800363b186c000a08006ad079278802a1c70dc00502d9f740012065150001e,
  0x2bf07401c40c57c4003608070330198e08012046bc400280800d8d02af5480b0080986f007fb480040804627007104805083e0c4004e0800761002e188090081a07b0015f88046032094000608000a33e8d7080181d136000360800abd2008bc8090080147103d4c48050080092b17090c8034b10a2c0006186000000801a290002e08041cb02ce8c80bc0801cb503a61c808a8f333805dcbe2e90019e0f39f4007209fa731000010807c0856680006149304012608129e3000720800c0649c80018080371b007458801408002810627108018d99c40005a0bc81c0006080188f00ad80800a06cb1c003c0fffe400240801d2100d68c8054080076102438480542bf3ec007a0818c7d000f8880220800af3012eac802408002bd9f8dfc80420805123000438801201d784001e172458003204d48c009c0800aa92cc2dc806a0a36380188,
  0x80abf10001ec803608005f3342de080420a3bb40012083589d000048802408001fd05b5f0802408387370000d88060080060d0d0728800e08006a31e75f4805449955c002e08035ef000f18806008041b702b908800208023e3000a9c804c02b9140024080004304613480380e342c0058080048b02175cc042030e40001808012b31122f08024080317f00526880f678b8ec000208000b507757882141b4a7002d608021f50d481480bc55ddc40036b0dbe0002e080db2500081c806e11a1b800840ff3200130da4d80000633f324003001b45c002c08051d30005bc80060818efb000130800402791800ba080094f1be97c80b60e9ae800fa083f05f00029480c0080011507c56c80261767b800123ad5b400520800035088a408020b20a0000240800137080059f012999001608001af12440480ae038550003202fcb4004008007c35c4d2c855a08c4ed10000688082,
  0x5fb950007808b74000440850581000088802a080087100849480a203d3a00094195708009e02b72400245d26fc022ec76558038e02339400da08540800480fb998004e704a7c000a08020a11090c8801808011a70027788024080040f010d1080124f2984002a08016e100fe88806e25b50c004e08445690002e082260805a13009a8c816eaa2f68003633768c003e08007c9006ef0801c55afe8000e1b8a7c004c027b04000e25a13800300820d2b0004d8802a28f87c001609b8f8001a080da0b00017c8058080010d080018d0e465500020800a6180b9c0801c0800aab0050e880320b0344000a0441f0005408021b30065588038026d580174080139f063f1080307e8270019220506c0432080074b1d7a5882ac7ba85000040836c910005e880020587ec001cc47454008a080026532c5088036,
  0x80005318b85c8096080033d016d28800c0800de70833a0802434cbd80006080292100c5c4802608001af00928080422f3b34000a08000c508000c702a229006e0833e6b0002248004080263f00174c801a0804bbb01951080040d5738005016f1780010823f68000e0872fa300016c8048083e1010005a480581fd94c00600800e3500e97c8096080215b029ac0802a0800097704cac80200801517092fbc8016131700006008304000e40800cb300da88805a0848a8100045c81041ab4b402f29e749801ce0e96dc03f00800bcf53a3b4801208000890314e8800e080a289000854801034efcc001408028ed000bcc80181de2c4008208262c900066080080802467000ad08042088a13f0000c4802203cee80026080022300805c804e08006471e63e080240801505037b888042082b8d9000a64803c8a0fac001c1b7fa400480402cc001408013d5341d7c80640435e4002a0800fa10857708030,
  0x8009a9080218824c67a150024c08002b30eee08801c02268000c008000bf01c20080028cd874015408004632a0a7480081d009c001217272000700802773007440802a097f2330000248024080029300fe64818c16acdc00c295894800401272180044080010f080025706b801001801d03000f4080013d23fe088018090e3650000188096099045700000c80320271a80336081aa2900011c832a08b9b2d00003880221d100c001a08028d90050b0805ea27194002ca968dc00107cd25c003608003130133b0802a307c5c00380bf02c00700801f510049148012080006b213018800e01fdb4000469ddc400200831c610002bc80661a4bf800c6080460900277482dc1aed8c000a080141b365700800608003a90179648006080d9b5002dd8805a082f40500014480502f9e0400180db9ec000408000fb08003fb045a2d007e088d6ef00012080b62a58dc05c8,
  0x80326f01f50c803e56191000d008231b500009080fc08001c10195d880780800d1300eaa8801a01a644005a05de80006601aac406ba0800305383fc0804c14d22800480802f5100073880840d82d00032080003b0498c48012080792b0035c88016080150b00ac8c802c5eae7c0066082cda10002f88016080c005000204804e0800aed001590801408048590185d880400800e6b00286880a8080017b0101888014080135706be3080de0813bc1000bd480460d62780042052cec0008080121d008d34800a0806073027d2080ce025394001c0669e4016a04f378006c08419e30000e080a015f660012c126828003c080384b003990805605ecdc0064ab9dec000e6ccd4000460883e130000e4801a03418002be4e17cc0102080006105c000804c080163900b4a8805a0f336c00060887e800360206c4007e384b40000e080acf1001714801e,
  0x8009d901fdb080124ecd7c005a08057b50170a880348ef17000681871c0006a08003add1d86480200800a131ed2ac80a808116bf00035c80340c51240008100002508000610b96cd001e02307800820c4eb40054080010104710c808a080069d027f7880260803551000a64801202f728013c156d800234ca102800366efea406ae11835000200802d1f0238108006082d0a7000244804608c434b000078802c0815623002ae0800408006f70d10588014067510001808000e301dbc0801208003c7004a9c801e0800059080006d1b026140660807dbf002bc4802808005116f3714806252eb80007217205400120800469012f5880160800107469a1c8012080452b005f5880020804e3d0003f4804c05e7f401b80800617180d94801e080390100c3a080040800b23049068800817aed8006a095a271000024801402765c005401d6cc00340b3ff4000e08002c502b5e0804c080591b01b978804e,
  0x495b5c002808013df2f525480c2080015101c7b0808809dec0004a0f675402fa02ff68000a02982c065c8d5b54001cc389940002054bb0001603a4f4003c08000e308003c701641d00120800dab671ce8802a0805cdd00069c80129e3250005a080077903e3c4800803352c001c0868f4b0000248050080085f80fec4808402c2f400120801609068618805e0803541000e34805a0baa08001a080be9f00092c8004080224f000fcc804e07d820000c08037df0004f8805a0800d3d01b71480084e70dc0028080fcc500218480080390dc0018080505300adcc80340806b2300096c805408feec00320800043212380852c5d736802fa0a61de500000c801444dc6400126b246800060c2284002a082250d000b1880220d31ac004e080065500ed78806e15a19c004208001370fc8f880520850e4500012c802a5f3a30002a094f4b900000c8056,
  0x63aabc0054080483d00043c80ac01aacc00200476b400460800139080026b043b31007a084296100028c81680809f6100136c800490228c0048080036d3ee2fc803208008270041f08244080a6d500b92882fa049194002602a3c800040ca2c00026080393d04a75c804e7f90180018080055d007b68804c08218b70000f0801204d7b4001a028468005e0800095040c8c80a40804efb0005fc8292080030100b310820008029f3010ab0800a08006b902d23480060803d21008c10800c0c3ca8002c056380003c08008e123dc58801c600390007a05a32c004208043cf02af5882880a53f6f000008818c080830b000430806408001d3042fd880241bc060001808031c70109b08012025b5400060800eb907b3c080200802c39000c808040060c0000140846da10001e8803a03a7f400302590a40054080e09f001cec80180801c8b000dec802a2af55800621eb4bc0078,
  0x804b49002278841a0803e2f027314801c466b0c004e0f9420003e08004a9676c3480280800125080033b00ce35002a8b31400018d87770003c171c48006802bb080088080043f0800509003be9006e13ff1c00a208041f300039880de08020b916ae3c8070081237f0049748140080017501c594801c08109e70000fc80600543b4001e5a99d80096ca140c005c0803139008f84808408006d90a027c81182e04f400420800eed001638801401e200019678dbcc00546eaffc00fe08000970800125030b31017e02b1f4004e09a90800e4080386f0264308008087de6100004080180802e790024b0801c0800305005e38802008013f3001588803c08331070000e080580804f4901437081d6d0d84c0054,
]

theorem S0 : RSFrame.seg 52999976000000 52999976998520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410005055414104551404554045454510415551455555151415455445541545555555455554511551555555155451555555551555555555455555555551515515514551551555551555555555555555455551555555555555555555554555555555455555555451555555555555555515555514555555555555555555551555555555555555555555555555455555555555555555555555555555555555555554455555555555555555555555555554551555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999975991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52999976000000 52999977000000 52999976998520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410005055414104551404554045454510415551455555151415455445541545555555455554511551555555155451555555551555555555455555555551515515514551551555551555555555555555455551555555555555555555554555555555455555555451555555555555555515555514555555555555555555551555555555555555555555555555455555555555555555555555555555555555555554455555555555555555555555555554551555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999976 * 1000000 ≤ n → n < 52999977 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999976000000 52999975991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999976 <= b) (hhi : b < 52999977) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999976 52999977 RSData.cov b hb hlo hhi
