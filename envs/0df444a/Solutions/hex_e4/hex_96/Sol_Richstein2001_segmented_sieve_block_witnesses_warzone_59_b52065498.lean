-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065498
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:16:22.385137+00:00
-- url     : https://prove2.me/submissions/7a8687ed-8e59-44ae-995c-55def6c7894d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065498. Every even n in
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
  0x801af311808c802c0801de100106c80400814fad0000cc807a464dd00036030cec0040031fbc00660802737002508800c0800ce500d9e0803e32b534002e02bea8004a07915c001e07b2380018084bdb70000b880ae0806ef301d31480281f70040104080af4300162481de080122902b72881e80a19d43000008853415d4200048080013336f0508030080017f05d2f0804008003a9004d70801e2773a4000877c96c000a0800d1f005310801a08010b101795480700883a9d0000b48068223a54002208230a7000b5880600811c770001f8801410f4c0004c3be908001e0801741002c4c802c0801543001abc8028080011924dbe4805406e5a400020800335c8fd98801e406514008e62f940010408004b100a1a8806408000e3013b9080320800d8d05605c801615daa0002c08089230030b88022931d4c00d208017f308c6a0800c07dfe80090b0b1581638,
  0x80490d00e0588030084a735000258803008e1b57000048809c0801bf7003540812624d62c002a0800f952dd7a0801e08002bd1c875c806c3fbc94004a0c37b8006617d2cc0040080078b00294c80840800a7f099bc48252020880022208001eb2dd50c80480817d4d00069c803e080694900515080180800f0d01f00080062e5cdc004e080395b0195f880de08051a300185c8270080179506299c80600803a5101954480ee4d11200026080001f44daf4800a08047c30003c0801e08004550182f4802c1df534002e08006a305c8508008080094f0019c080280804133038490803c0913615000018801a08015970080e480600800d8b002b848034231b34003c08020c50227c480560f80f8001e080a3af00272c81ea4d557802ca0730bc03e608003d7b66a98801208005f300509c80480da2dc003a525a20002a080874700c77480720800f3100a3f8803c0212d00026064534000a092fd0008a,
  0x8007510fbd608030080004708002f503ba010042122afc004208030bf01fab880da03998c0084a332ac001602bd70004e080403f00b9648012080a24300897080240800a4901ba38801402476001de07a5a4003c08012230654e4807a08034d3013a7880400816a950000a8801e083862f0006b481c2baf8b800a4023bd001d80800305006d80817c2913b8001003d5180048080780700e4d88002081ff0100050c80060dd9c8003c08015f702d410803a0804bdf035bbc803c08005ab1d610c805c02164c0054796c0c008a06a970003a1000a4019a0c1598000a1ed1c4001270f7d0001e0391bc0014080076d005edc8022080722f002748804808000c710cd58801aac556c0534080b791001ccc8132080068309ab6880f408006d900baf0819a062e54002a07d3f800100800089080009d028ed9002008001853dec38800601f27c001e0859f450001c08004,
  0x800955965f3c804608008e9021c78800c084a5e100039080200801eef0007708058054720002408022db05f808802a0808ecf005334800208000e90197c0800c08001fd028b08806a16a6ac00300cc93c002a080977f0005a08030080080f05f4c080a208051a10110948090080022d08002a503f8ad049202a798000815ecd8003a080010d080013d0345e5003008001df00840c802a0816d2f0007808012080015106cb94801e050ee00050084ee4d00038080ac0801f0d00eda8801418b000001820ab90004c05cf58003e0801247059cb48024083630500007c8016ce85d8000c08000830297308044080057700764880900801fbb06f57880180c0f9801ec0fa280010268128402b2080092511888881da0820bf10000748030027cf400f0360e84000a8c9d30004808003550a9080804e0800bb7012cb4802c080116300d1e4809a08028c103e38880540804b6d007a10801e32f184003c08df12d00006c804e,
  0x1b0b4002c029d7c000c080f8b30046dc80540806e17003d648022080370300cab0808c198058000c7a152000524e4a3400b40809ded00cdec810a03a10000900804dd7017960805208001bb19dde48260085c3bd00009482582e51b40106080009d0270c08240080028d08002ef024541006608088670026c4805a3c39c0005624578c0048080036d00a85c805208026ef007b60803c0807e9b0064f880443e3d20000a11e824002a021be8001e080463d005cdc80300800d8d46cddc80120801e2f000a688020081021700011880180213f8009008005ad00ccf8805a06cacc0006226288001ca6f7d0007e75e0dc001458449406308dc80c000a08a738003c083c151000120807eb30c4c003e08af56b000028801629fd6c003c088162900002480bc0800dff4a2504802a2a11c8020e0800407007b5480420800cb3007e78806e080118d003f4c8024,
  0x80020b080029302f9e9000609e274004e01d5e00026081f96300026c8018080076100da9c80247ef78400120801471026768800601de04004e01ee500016072c24007e080001f2401f88072080048b0f1314807e08000d3062a4883e0029f480016080094931296c801a4c4e8800700b6da8003e080bb5b000e84804c05aa8c00a8080014b010ecc822a08ec1d900001081207458b0019c3e2de8002a47b02c0062713fc000340800dc903dbd88006080018503e2ec8008080b40b00bf4480160800065080011549da91003cbb41a8001403bc900004038508014005c1f8007c053b500090564570001a08010e70e1fbc805a08eb5800160800f53071d548200080022304517c83f0051eb401180805b4b0008ac80180805383001d648042195bb8001202f604005011698c004608098f5000798801ab3003c003a186c00002a,
  0x8004d501baec8014080b8930005d4800c59ad94003c06a43c02a0094244008a0800a61c4a63080041784b8007e036e3400081b59d40016058a700018081ee95000fc080960800e2715816c802636fa780012080577d003c14801c023acc004a1c8688004c0800191080033d00f24100aed77534004e2e2c78000c0813b95003c3080922df5d4000410e504001eba3dc8009e09a36c0018028f84001ea96c60002408015650cdd98807608002f50159e480480804f49030da4802a0210d800147d48e0002e7f815c0002118a00005a080032b040b8c81ba331f68004e092688700003c85f49abd140008083a31b0000ec802a0802285000df0801008000c106bfd080da08c774100001c800cc481b4007003a80c00788fcae400140809f23000194801e620690003c0804b3b001af88042080024b0e318c8046,
  0x21654010409020bf00001c816c08040bd0043ec83f20804fcf011540802e8343b40018080e243000144811a080002b05dc00800c0801b831327f8824e080109d012f0480ee080aa39000c30800208ecac001608011d70525c0804ac388fc0072245c380046080013d00df2c808a080f827000ac8806e0802e7f004f9c802a08002c5080079f006e19008a0d366c001208000d302804080160520bc00140a76d4001e03787003a60d54a400900393840158080035b008b04802e02bab8007a0800ae5226dfc803a080fa9d0010b080500806f1700071080100b3bb0001a0fc81400a804fda40046080ee81001380801a0803517083f14806a6a213801400801cf30715488072080122b02dd04805e0800c890928c8802c0806e81006a008028080055106fa50802a08000b301ae2c81be6656200016080097100366c806054372c001808002bd03fa2c803c08068c5010b54805c0806ebf000a0c852c,
  0x81e33500009880420f800c008208005fb95646081ee05e5d400580a3144500000c8006080230b03e958801a0800da33cdf6c803004abf400121119d000543f1b380100070ff800c20a7984060a08014b10087f0800808006a1009340801e080861700739c800473fe6c00240802c93004eb4805409d740900000c80140800b6f013ab480421c9ca00072080afab0010fc80780d324c003c07a03c00c009695c001255c5b0005245459c00120818eab000468806008000531014a8804208045e300054c802c81443c002a0801e2b003908802a03160c00520800b8d2ace408012083f84b00005480200808d91000d4c811408000fb08001b713685d006408041f3005eec803c080079f00288c8036080b9ef0014b880080b050e9000008802e4fbdec001e0806a07007aa0805c0803e810005c8801c080051100bc10802a080161300102c80142d12d4005e023658004408019970303d08016,
  0x2ab2d40036ce584800540800593081d50804808cc40007209cb6c700000c80b63306d001a808002930889e082060815b570000bc804201e010001e08018d7001c6c805a08004c71713a0800608017d527a24c8082083b357000270804e082a2b1000ccc801a23a94000040802fed000c488012094b24003e080233301fc1880100800419060588807e080d5490045e48056087d70006408002b300dea8813abf846c0382038f10008008031a9000f50801208025ab0d513480880fc4440026083b3bd0000b0800a082087900084c80a2080102103604880722e4fc400500d5d64007e080056502b49880240a1590009420c4d80084080024b0074408014118d4800300800db70012f8807c3d7f4000120b93ac006c042c9c014a030b700084413958002a0802f810021e4807a84b1e000061400140030083c661000044800408032170290948002,
  0x803143036770801e08341f30005fc802a971800003008044d70028608004083d9150001f8801e0802a8900be748048a9f554018e080034705c950805808013ff006900801808007bb2a4dd080387727200048080b2a9002930802e080027705822480c06148ec001e2bb858000e08000bf08003a90139cd002808001d3080028700876d000e08d2b00010080137b007f50803c0802cdb009438813e080611b00044480987b589c00d810e01401680acd8c03d803143c025208758990001a880220801517000e04801a080021d029f2080dc02a7f8000608004499dc32c803c074a84001208011ef003cc0808c3be0280006080062f2068ac800a44a918000c08007f7003750800808007cd00e320805a080ca69001204802e3e63d00006562b9c006601b1380026080138100c65c810815bf5c000a0804ccd001458801e129f24001e54c930001e0891eb900008480300261840048,
  0x80006d04c3f8814c10f580005e06c39c000610279800360800c7300714c80060fbdc0001208007cf00512480260800d2d097630802a0f1f4c000a04c9f8016a0fa3cc014a16a20002162f689c000a0f06c0000e24740c00520802405003f0080300804ffd0004208032080017f08001eb05d6d5004c0803bcb0012e4802408004e119686c801202d8580006080045d08006ad00516d002a0a2fa800200bc858021a0800779003e94803e0826ee7000a18810e08005cbcf328c802e080030159bad0804a034e4c010e08001b777ec4080c608008cb34f72480d20885e6b00005080cc0804a7d000328801c58bfc00020081606900038080280800cbb02025080240805189003d68800c08056d5000db0803808161830001a0805208097a5000d5c803608000ad08001330c2a91001808b6695000060802a022e84009032769c0014108cc4044208025f9046b00827c0825b47000078804a0800dff00763c8072,
  0x80ad05009de080180857793000090803e08012c100af64802208205ff0006f080365463e4003808220c100014c800a0801d71095e8080300232e0002a0801b730119ac803005e40400241ac52c004808040eb00300c80667d67a80002080775f00091c8006080980b00039881980800f43239a288088080011b022ff8806e04480c0072080c0d3000328805e43c65c00660823b3f00033082480804d9b00bce0836cd53818004004f9c8003e08064f9001cac801862f7ac00be5b632001260385140014080035b3bf9e4800408001c101608c804e0c4ab8005a090dbc008c0803d9700526c809a61d6880036890ed4005408030790221f48038081878d0009ac80d8080346d0012bc80061e20a8003c08000ef019ff0804608000a7080033d04d1fd00b40803d0300443480ea63916801ee2e879400c008086ef00445c835208009059745c880028211040084082bc3d00022480b2,
  0xb180dd00000880c4025800003c080020b01d628811c0ad1d0002278de0c000c08160090000b4800c09b5ec0026315b50001c080016f2cd16880d2080aa8d00018c8138080004f6a550486720800e8701626080d2c37f44000e1fca60003a08004ff0362c4801a08006bb740308800c051220001e2dbaf4001208011fb00c680807e912004004e0803d8500ff0880660731840054081b4af0000ac804208045af03f6d0801e080008b08000e309aad500100800acf0240548098051344002e0808f53003c48803608005f32083148056080a907001d30805408040f9057e08800c1fba7000400803fbf01ac10802c15b218000608001eb03debc801810141c001008000d3054e04802c08001b7015494800609432800040d3e30007e0502a400420800a9f008910803042de30045e0800a392a06ac81ae08392a500007882d203075400160801499004b48804470aa400070,
  0x43a50800500800115199df880fc080389901111085100802bcd0479b081ae08066e300624c80326d3c90000c232918001c08023a701a7008098c3e51000849e5208000a41f9f401020800515009e70800295330c002408097930015c4801e08cc3800b81646b8000c0800cfb003360803c020bc80044c65560003a88b24c002a09ee38000c08009fd0113408042081e9250001a4812c0800265006fcc800c529e84000c3bf07c00960805beb005cb8801a9e4a1c00700811c1d000114809c0d61c401583a4a74031e24adb003cc0813643000158802808009a90289c880080805e7300be28803a01d124001408001df00bef4802e08008230091208024229cc80026080c99d002dbc800c730ba4001c09d22f100000c801a1cb14800100801b4f002f58807a0802203002744807e0df708005408031b1003790801019b1500074,
  0x4f77000380803979000500801e08023dd003b9c8072080ff49000160801e08025cd0007f48036045ae80048080060703c6b8802a0804c7900a1bc80300ae16400f00223e400de080016706660880ac080002b080010f065101008c080136d323eb8801ed6690c0018349e3400280806697004f5c803c0c9fb4002cc79bbc000c3e017c00040c4b24001e0800089072c00803e37b784001208001eb0575e0800441af48007e080016f082194801808c70c00420e3c58015e95113c05b0122a5400540800985006ccc80200800455004b8c800a24c57001ce78a6ec00481ec54c00382f1a0c005e08003e5095148802c472ee0009c17fc18001c08037a3000930804406f06800640800059080007f202561001e08038c500099c802c159c8c001805711c000c0801f510bce6c8052080026500e52080020840e5b0000a48012185ea80058,
  0x80160f075cb480060394680014045bf00034559f98000c13b8d0007ec0addc00320801087009bf080160a4ef8300000c80202df6d4001c08136fd001f8c80aa0a31f910000088016080bc770002dc80740830a2b000064800a080010f11eef0805a96038400cc0815c650005f480140800e9b000f5c80280808483004aac801e344df000360801f39000e94805408004930342fc802a080001108001fda67a7900dac7fdec00f608016d90edea8806408011e70a17008036080298700234c831208019b100111084f808005c9048a8080e403dae800ba8e971c000808182470000c4800685da9800180800151925d98803c08001618d2d80800a0800a57003b1c80a208000b501af588038086c0d3000028802a08001eb08002a502f3d500300930d3b00001480580800eb902c5d480180824613000204801a162bb00036080227313cad48012080c49d001220801208ff2c00361368d001f60800eef00141c80f608001b70eedb88144,
  0xd1ae6800061160bc0078080690d00f944829e0808563000390840a6711ec014202c2380014081c919000ef0803a026604005c0802eeb03a474801201fee0025689cc04003c3d70340002124168000a0801e07032d6c801a0800f4d00913080485f72600004080371b003f1880380809b1d00110880180806cf500b948800a3d628400060800bcf0b5338807a08c8f4000c08003f500a984801c080d5c100054c803202d4d0001608059b1012e04801408012712707e480f00842d6d00007c80120800dfd00ace880f65d0a24017408081bb001b4485ee080df87003c0880600f858800d2080c42d0002ec800a08009f70036f080300806857003d50804208006f100f9b480664bec4000180800f950026108018080f70f0001208024080022d2e3b48801808000970741d8800c08029d5015f908048080002f08001eb165541003c0806b93000d08802a0985ec002408024b500ec7c802ad469b8002a,
  0x63180006e940b1c007608001cd08007cd00cd39003e0b734ff000004800a0fc25800240800cb9435120803016a88000060802fe7020f04801e0801a0500391880600e56c8010e90e64c00fe080064d2c756081bc08030bf00b0f88150816748007e0800ceb21979c8102110a68002246e06c0048081f4770012b480900800ce300c5048018080085900453c81160800641003818800408000654e20d0800e08007c305de2c8016c492a800c6080037181e8d4800e0800d031097008172050a0c03c275840800180805f110009f8809c080156b00d0f081a40b6d045000008801c08edee300003080a808214bb0005a0803e08096310003dc80340806947000444805a080015b080016f0d9399000e080026b005b9c80c00800aab006dc4804808009a98c31648016080001d080015d1b5611001a0800e3b05c1ac8022080036d035b68802408051f7001d10802ab63664005a5723880024081732d00042080b6080239503a0348016080078d7c69988050,
  0x78b04002003c89c006408002e3009f5480740800e1700cebc80d80804c4b00039480100800e7d0041dc800e031c600022133bb4002008054fd001acc803078340400fa08004b1a34fe881bc080035f139470801a346c54001e08013f9002e60804c080134f001788807e084c8cd00003c81d60800ce3001ea0808208016f90058d4800204d45800300806d73000758802a08362c004c05a57c001a08016330024c880eebd20dc0012080001f5c8668c0b6082be8900078480a2092af800720800f6704898c805e0800c89004fc8801428cbe001200bda60040e0e285c002e0800e3b0099a8805008018c10809c88028184038002c08009e320f3e08004080011b00db188030081385f000258804e080b1dd002dfc806005826c0018080578900ba6c804872e6c401e82f66cc01aa024188001c080e42b003600800208007eb00367c801205d3280048c103880064,
  0x1227e000ea0809c350007ac802408005ab14a19c800a08ca879000030801808000c708002e70558010012041c9400720802c3900ed488062081fe4700037c803a08001b1080035b02c4c1006c312d980038027c98004608020ff020f7c80260800617158da0806c091aa43000028803c2511b0000a080346d009b64801e16620000180800b7b00b910813e0a8a8c034a08000d308000fb01afc1001e080038b009b6c8082081f00d000180801e34fe8400860800f25018988803cadd5c0004607e51c00420801567009c3080180814b0f00018080c008041ef00c300840a3ad90c001c080038f04f7dc803208015250265f08006231eec000c09f5ec002a0800e59034ca8806c0800065080008b05a501001e08032f90006048070080dded000d74801208001b719104080080804eb50003d0802808000c501dbe0800608022850280a4803c20ff040008b46664015a4dfe98014c08009070a8e8081ae080008b08000c502b23d008a080c6dd001110802a,
  0x221414002a2ba438000408190a30006c080143da1280024020db0001808000ad080015b19ac2100600429e00012088aed700002c80120808663000208800408001b70af2f08008080012500da00804e0802335057fbc804e080107b000dd8803c92227000840b9d98013601cc8c006c086a6a90000fc8038316fe4003c02e8040022080008b02cec88066080083302f10c808c080035f01870480360273b8027408000a7035e2082d80800241080051100749100940802c410297a8803e09ca8b7000014801e080005908006cd03b15100ae080b28b00547c804608076b5001ea880561709e4004008002e30c32c4800608010f3069c3080684a012000fa5d129c0012864708002a080028d0093fc80060818fc100124880440821eb900116080360810a2d000584801c08059b300a4c480c0080065b0f5bbc80060806dcd01daf0800e0803925008c2480340845f910002f482c64d2ea00082080337f00a50c8014cd8cf404aa,
  0x4222740012080013707fe48801202f79c000201dfe00010209340002401f1e8004e08c5d7900002480bc0747ac003c08009431351dc80120805e21004bf8800a0b907c0060080204d0015fc80180260c400060808f650024a8800e0345a400540f8b04006a08109f700066080c001c020031a0800de51047ec81a2d9f6f8003e07881400dc0802da900071480320986b750000108244ca08a8003614d3b400360861ebf000030801a03a52c013686ea100054080ade70009a880140331c00052080b4350002c4800e080b03f0005808018598090002814e5000008116cf0001e12659c0096025e68008e0800779397df482c4078d5c0030057fcc005c167bb4001208060230009b88070080850d00025881b01be358033c0800b15001590810808068090007e0803c818c58001e08e9ec0008,
  0x80107303386c801e0812d73001600809c2a08180082024f6c00069fb2f8002ac71d54001208004cf17afc0802a07e9840014035a14002a08003a901447080f40800a3900ca98801a0800175080024b00d185000402b404000c1697ac00440894ec0064080025708002690105fd002408003f5022b5480cc080022d4077b4817657306800161dd56401f40800e5903b2dc83e40801b8300c7c480ac0800371012f9c80f22da100002208003d1990954800208006f700c008801c0800a63034980802c08145800d0082425f000438805407692000080937f0001610caf40030080f9cd002d248006080e801001218808c0823fbf00052080f6224a7c00b80aded400360818b530008b88014052430008490dbf8005408000650800151054681033008098cf00c860832a07827400122fc3c8001c802d7000ea080db9100033c8008080046300d924801c929c1c0054,
  0x494a0015008141c5000180804208001bb967e54805c0800133417b54802e13a838006808007edb6d6e8805208437ed0000fc8026080be15004a08804e95dea4000cb29b2c000a23aa20003008007555dfc00807a08006c504d674802a08003cb021c88801e0321ec00280801a4d00449484280801675003c44800c080041b0145dc8036080fdb70001288018631e680022082ca1d0006b4800806028402b6080062f003bb8810a083d579000604800a08000250800043081241000e0315dc006408000a705d5948044181a84011819c584008408044f900458480e4084bf3b00027c801a0849f4f000160804808016eb00145080460806b270003fc8008080013d1352b4800408001371a13cc800838c444003a08001f717c568812c01c47000e602d72400040885a450000cc8044a39a6c003a0afd40000ea7feac008ad036d0003608cefad00003480be21f67800500a280804e6,
  0x933ccc00ae080189d0f6930801e0832f210002f4801a0b8a20012a13f47c00480ed504007801d0ac001eb6c7f00030a12650001208002b360d4ac80e408058bd00270c811c08014d5002adc800c0bb3540042502fd00048080ff8f0000e0807008019db000fc080920823c0500080c80460818d0006e0fd3f4003005caac0082080051b07e3f081c4a79108016c08048070010b0803010173000a80804e0500294080d4111b48020405075000f008b8dd10000b08078080037108003c7015bc100522ec7dc000e08990e900008081fe26936c006c080082302bbdc801608000a701ae80803c0e9088002432d840000c08011e7004c98806c082ddeb0004b08078471c60001808c5fdd00003080120757d4000c094902700000c800825bc94002e0a6548000219fc94007003b7b4003c081908b00018c836c0802a2f00f8dc805a,
  0x800a990bb6ac800cd8ec5c008808047870206c48006080083f0420c08008080280308497080340800ffb0340688056080470f004f9c81ce0801931005300804e08016d3000d0c800a080a5e900de308098087a7850000e0800c68cb18001c080048b69b850804e08001b103a7dc803208476b3000230800c0801945016bb8802408e8cdf0000108004080b07b004bd880300800d21009768808a030aa40096081095d001668803c0800095080025104773100e608019fd001034836008872770000bc80120826c1b0000a080286cce10002abe0914007e1a2800001a08011fb00164c8004080529300372c806001ca4c006c01e93c002a080028102c02881140801675000c3081b208029a702f5f481d208004070216d8806208173ff00036480280e29d4003e080510b0211d88022068e4401220803a8700257081c808003b3092900803007766000223fd71c003086cf04018e0802969007e20814206c5ac00140800641d6c5048004,
  0xb2432001f6080089f0c284480ea036ae001500801b9106db00803e0381d4004e08454bd0003e8801808018e50e766882f4080366b001bd082a61b1c24000602dcb8004e0804643002b5480060800b6f015ad0806a0831b8900009c804e16e8a0001208020290034bc8002038618008e082362d0000fc803007944c00121bf91800320802be701859c805a0fc580008208001750800425016405006e08000e30602208094080017b45c0d880ea080049315ae9c80f22455c0009a0804541033954803c18998402a8080744101642481ec080051101c2648004b4255c0018127b0c000c56b8b4003e07eb20003cc1eed800d20b80b4002e0801df9009c788078080031d006ac880360add3c009c10c3bc01288277bc002e0804f630333d88014083dec1000140800a081024006e080cc2b0004108064080bbcf00223881ee9bf20404544157dc0008,
  0x292380006081ef400ae080040f5f3460801e10000131c461c80660d5e28001e05112c00180946140042080fe5f0004688080237ea800a8609f28000c0536000028058650003208016250b9224801608040a90106e080080c2a7000466591fc0032081aef1001b20800c211d18004e0b9bb400580806571001dc4801e41f2800078080b311002490810471b1c803a60a6f8c028877f4e4029408035b70009fc80120810693005460800e380aac005a08007eb006230802e08000711fac3480080800ae5001a9c806408725810000e48056085cb01000070800603b0240046080096b0e26f880540875ba500009080080803659000620801c08022ed1008d8801887b1d8008cca3e20000608031ed008cb480340808e15000d8c804ea25fd0007808001075d2820801e0804e1700092480200800b29001e1c801c08030670005dc800808062ad000364801e,
  0x2289400186c8dbc003008008150a294c801e0820c450001a0806a08018e50ad4fc801e6fc45000f6081ccdb000084803c08022f70461dc801a0d83380070080037712f828803226756c005a08041ab023480802408c455300005880180800e172d1a08802a01fe4c001e082b0bd000088801808046b10020988022080025f0aa82c814a5fee3002421d37c4011a0801bd114114882bc0801a170015c080bc09389c5000028804e08134830038e480160800083c68400802608005f31987548006162158000403efa000d208003554fb5ac80240801c13014bbc8044517ed401b4080bcd50014ac800c08000ad49c35c80020801a11007a48802a088e040012080061f83e8b0804e03463400400800281009264803c08017f500626480120800287042e5880447f9f9000641422d801b804044804740d403001f8080006d2e4020801c0801ca502b938801a05746c005401e0c40082,
  0x80028d0128688028080018d1a72288032093c56500001480ea08ecd3b0000208004080bbf900076880188494f8000c080443b01ca108018527b20005a03003c00b604498000d6080eb610014f480ce080010d07a828814e05d15c0308d1c37400a8082f8bd00049481800801b3b004c4c80160c5af0003208003fb507cd480580803775001434805c08862af00010c806a0805a7f0022b0804408004271f050880a008033c10010c8804a0800133064354800a058500001208005fb007b0c80c00219b4002002014c0018081f83b000074800a04b8b8003208009851fb50c802a069460002a74946400d00800859021c3c810e080204d0011d0823c0802dc70008f880b41febb00046143f94029406294c00de080007108000979af141018c080a27d00016880080a60729000008807e080b4c7003f7480461c12b0003205a8b400064609600048083527f000130800601a024000c,
  0x3862800481843c8000e17c31400ac080312d0459848176080033d014a68800410d22000240800c2f01cf088014021170002278a6d4003608000890800139031e01005a0802849026b4480b008001bb00a00485741ce27c0042080102b029b80800c6d408800484582c8000e08262a90005ec80228d6fd8022208000adb1ff3c803e05a7a8000c882aa000480526d0000a08006a39ae9848014409c2400463b3c28006c08003a101d7f0802621b68c00a23832600042080354100068c801e02bc6000a2080a4c30014b480d20e913800221ff17c005a1a7b40003c311bc8033208337a50001b4813e3703e8003a08068450003548036080317f0013c8808c038dd0010e04785401921f489000460aab62d00000c80325c62c0000a6255b400d26514c8001808000ef05e3388090080036d08005ab005da90008,
  0x4fd88004e08003fb00e04c806c04f29c003608010a30c3c488080041fc80174052660013609381c00060428b80006099b93b00000c807226041800ba080059f03498c80380802ba90027c4828e938a6801080b437db00000880342dc3000030080006d08001fd0be0e1000c0800125014118800e23083c000a080486d00d4e8801844a7680072081dbbb00009c802a080024101aaf0820c070ad800240805ba3000ad0805e0805a0d002124808c2867ec0046080013705acf081a0134b900184080c509005508803208008a503ed7c803a04fdd0013401c7080114081d72b000080804e080041b5d0a4c8154080151106bd84805608016550c7c708024407ac8002801fed800c603dadc003203cda801020801565003a34800c175ccc001c08003ad00a1f4802a0800a81008ee08008080046300e510804e0810efb00046c800a0800c5b0097208002080015101acfc8142,
  0xe724c0072749a9000660802033054f24832415635400060803c65013290802a2cd984002416454400aa08001eb67cc00810e081350700034480282d83c400a23d88d0000e0802af100bddc80ba08238090008c080dc1ea39802300566f8002a08056890007dc801666040800080803ba50006888006080520902acac800c1203a4001ca9e41400487a504400140954ac00960801c81004588802a19597c007e41c16800225ae2ec0012350160001808026c9080eb082420820a8900034c835404c95401180800923a49a24803629d0a8004815439800720813a410001ec802408016eb00d494800e36e77000240866dc1000028808e200a3c000cb8c2b4001a0837b1f0000a08028080049d1981b0804a084bb470002d480f60800065055eb080121d39bc01b0088f54002a07b0880012080e54b0047cc8016,
  0x18f88801940800a3900b30080f612c1fc00160800b511922888012080016700da7c80b40bd564007808003f5025bb4809c08001f7031cd4802c08003470044cc8084080163901096480220f9630002c0807d1b002c68804808000d3011ff88028027fd8004808002399270a8800208006f762e53480d016ba4403c808001d3009fc48018c730b4000a08003f1009b10804a080006b08000950aac85003602b5d00076080007f03e5bc802a08001fd08127080de0806c8f0006b480c60800e1d04e2e8806c2ec890035614649400360818757000128805441d77000160fba84006c48d98c002608068690152208048092890001208019a90ac3dc81da0425a8012006a8080034080089f0048f0803c0801b41002e088008710008006c08012af0050f08004080337302f08880320a0a2400581b2034004408013450af83480660800115047000800a039084009c086f76d00015c8060,
  0x80f0d9002db8803c08003c7042d70812008001df01627080240d7b88002ad99dec00ea0800377cc778084960801a170054fc802a08009850555008062057934001e08000bf080033b069201000c08009f5141e78800c0de190006a21acbc001813bd2c00800804eb3001a2c801c1eef940042080026501f6b08026080c72d008d8c80300800b5d008444801c0fcc84000c080184d03816c801e08293c300025880aa080067912d5f480304908d400542e1344000602f810002a0806251011e54802808000976c7e24801809f0b0100000c80140801a1100325c81d2080026b1dc130806e3c79f4002a0803b23000b2080ca1dd2ac00560829759000be080160800d7900668480267e8a880058080122900931884a0080b5ab001228801c08028d505a3c080260804a39000bbc804009732c005c0801ca30eba24801e080061f071500803004c6a0004c24d008002414124000380502300094,
  0x3b4ac001c081301900213c8020080029312730c801610d4f0001e0808d01005c7c80420deff0002c0bed18004c080124700c9c080206000002a2c920c04e0805567029fbc801e3be2e8006a153ffc02060800f0b082408802a097a9c500001c831684c0a8004e930ccc0006047ee0005004f28000600a4d4003ac3458b8001a08038e301f57c803c1b4b44001e08004d54de18080520ec9c400240800c1103c4d4808c01ced400a008a5ffd00008480180801c8d005b8c80c808010791c4f8c81780805beb007d94808c03115c00720985ec900001080ca08004cf164f9480780800bc301040480b408039910160d4804e080055d003468803e9ee57c007e089298f000050806605483c008408003f5013c0c80ee080018d1f0e6080120800083080013d030d2d006c229b84007208000c5024c00809208010fd0107a480e808203330001a481560811999000660804e080c7fd000834800e,
  0x801ad50134e8806659d00c007a080013d345488801e8d5f4400400892d4f0000248006100003d811fb0803c3ad0e8006e0800223037c64810008004a955f17c8036082e5d9000090800e080c3d300079c801e0face80070a2172800da08002410203a485b84b8bdc002451950c0046080033d0379e080200800f17029ea080180800bb700b050807e058f84005208001a34fccb080623dd5c400120800301253cd8800a288d74005a0e00a0005c080103d008a98802801c09800ae0915e40056080159702fad0802297c6bc00063525000018080147506e49080722167ec00140219ac001608013af001068806e080f3fb00670c80161abe30001a08010030054bc807c032d5400f60ccd6800780800d810274c885880800a810c8598801a6073540112080030100a7a0803c08000e92b3008804a0810c330019ac803c08695110000a4805e0800089080017f02ee610026,
  0x823623000750805674efc4002e0800d8b12c43880900804b6d0018188014097840017a08006551ca66c8070082702f00017480545c5d7c0020100005915de34800c0801a7d001cc4802a030a1801506a74f801bc080263f06b480829201f0d400aa080120d45b408802e0800449009f54804808000df08001b10deef5006c080685d001a9481a00857b4b00005c80a8103ba4000a084a05300036080b01fe040000687fdc4005e0d2468002a5fccc400120800fad0057008042792b64008c0bdcec002407261400220800f7f0188e8800e080011507a084800c0e46c4000c257dd4001c080cc61000ce48048080009d1e79d4802608174b5002788805e0804945005634817012c04c01f2029978010207c57c02a00800c8948100c81bc136544002e08dae000189904b000240801e7103c7f8801e0881b8f0000b480c838ded4005e0b03a00024,
  0x801051044a488018080016156f3588060081192f000258802c08000d302b810800a09aee2300000c80300808f9900075c8032218cd8000a222e04003208012b900ea80801e081d53900050c80f022b2a4020804dc34008c927ddc006004f73c0006020b30000408004c10054a880060800abd06447c8012091c393000018807803db78006c08001756f2070802608001910092b4805a080603700a630808e14229c01742928fc047caeabdc0094080042513b50480188dcd5c005008000a30ac844800ca3ec7c004208005511f1260808208019b500891c80fc0808f45000a44810408017e9009cac800c08016250042bc801e080d4f90003f8805e08050b7013bfc80d4081af650000dc8018080371b000d9c805a08004cd0041c0804644f79c00260842a930003b8802a0802c810022e4802e043698008ad61784002a0278d0002002e97000760803925013434805c0822ffd000e14802e,
  0x19f7f80016080079f004df4800608002e33617708068d0d9c000a013c380005c228ec800124f696c00300fd30400d208a9ba70000a0802a0bb6cc00ca02fad8007403f2f000de1418e4015c09ce4d5000014812408381cd000624803c0801b830a7e5c804408002ef2c185c803608ea48001260122c003c0800c0b043f3c800a137058024e081aac023808325c7000654801eda6790000c08003df09f37880d40801edd01bc708006064834001c0800d5500996c8018080092f00acec800c1d879400aa0801a2d003790825cd809d8019228887c001e08302dd0009d8808a0805c89002214802c0801ca507174c80420817d290000b8803c0800a9f0c68b08042081de850000a48004080118d004bcc8002084d00007c02ea28000e08002cf07675c800c080074f005e2481800818eab0003ec803603227804322c7b84001e4651280058,
  0x49f0e00038d9ddd0002a080161b005294800c08005e70a76cc801014bc14001a162850000451f7080038080f1ed000728809005234800700801bf707b6d8817608b83cf00002c81260800db700430082d40553c802b408003d1105550805a0807bd3001f34800408069c100039c806e08002dd08ab98802a32718400360800e3b05612880185a9898000408001bb0d0fe0801208005950077c4801e08002c50d4d0080322f65ac0126080026b08002ab0312b100404c82d0005a0802fe700060c800608069a3010f50803c08027950007c880060800233080048100f6cd02c476ac0400420800c6d743e80801ea1415c00360aada80020a62ef80018080094f08bf288078193f28007209be7c0040084137b000174805c0801fbb0033bc8060080637100a744810e134480006408006a109409881160708d403d008025010801e480780a2c5dd00000c800e081ffc10003a0800401a1d80008,
  0x69e9401aa08324a700043885a03949c8000c080315d0005408002ab8404001e50f900006c03c9b8001208004ff17cf3c801c080199700347480c00801727031bb4807a0800b4720e6288016080a00d0001ec81768e69c00048080092300b9508036080a5e3003004801c080022305f2d48050919954001e0802c09008a50803a0800dd504b924802c0813b3d0001e4803a08ce2db000090801a33ed7c008808002ab71cc4c804a4c581800481e8ea801085851b80036243374005a08000e9152e78810e08002a500eaac8004180001f891bdc807407b09400340800359080071f008b7500fe08047a5000a888190080097700517880c608000c108001cd17778d02427d29b800de1e7f4c002e1304a000cc095658000608029f30138fc801e081447300264080186a9c5000660e5af40024080014b454f5c802c08020fb01810480d65536c8009643194c002a080004f08000f11235b9000c,
  0x81205b001998804808c6e8008c080305500a6a080d00800209058ec080660800a3107710c804208000df080073701905100360802fcf0022448036080157d00d7588032080078b008d1c8034080003b04464c81700a98ec009a0800e5d0c4f08827e01de0c037208007cd28f1788024080153d004c10805e08005cb0058bc8044080146b07f97c807208016451215288040d9edf8003808001f7080034700c45900580471480012085d08f00003c801e570828005c085bf2100007080120800cc704368480460801a4d00c300802a0486cc002608003556153a080543849b8001c060780001a08439c1000544803c11fe9c002a01e280004008001f3161a0080322b5a0400760f6c30002a0812a870001bc803c181e5400ae0800aa9038ad880500806a3d011ca8800c080008b09ae7080540899d0d000038802208009250b32ec80421e822000260b9489d00000480a201d050003c08039790070b880b20841b010002648084,
  0x35c7d8005008002650082a8801c0f9cc0000614fcdc009c080003d08000c5cda21500620810e8f000188801c14b68000a801d4900050033cd000ac0800d79007ff8827818e78801ea08007c90a27a4805697fe88023a080047f03ebf4812608044bd00065881ae0815035001a4c80140800b2d001eac801208001f3009ce0800c045ba800c4080032b0a8b40800c08817d5000078800c056df0003c08004cd01bc78803008002ab080035b009ee9001208012af0533dc804808001332f3a3c80787eed0c00020802e010b24508024b0d5c8005201dfc40032080013d382fc080e40828e19000088805e08003fb0978cc80c608189cb0013b0802acba2340048650e2c00a40807e2b0001fc80de0a958803e8080bd8b000ac8807a0800a1f02f2f48268081059d00150c8014091d62300004480060800071045700801208002c5008554800c50fda4001c08019db000f0c80aa0800fbb4803988012080041b0044d48106,
  0x81f9630002a080625c185400185fd3dc0012213f5800d2059d14006402dc540042644208003e08001df037f648118643f5c013a78a418002208000e30f528c808c0801e25003164844e0800a6f95f4c0806813b6b00286080022301566c800e080a7e3008348805405ac2000fc08721ed00002880161264ec00300881d6f00012c803608010c100dfb0801e0ab0b4001801eccc003c0c25bc0042697f68006c080396b00c75080020802e0706a8d48006af2260000c6793b8004808155c30001d8802808002b308004ff007b19005a08005d5084ad480a4082c5d90002748156080011b013c40c10e0809c9d0005b4851608028db006508800c02bea0001e026fcc001c08014e701de4480240800fbb007eb4805a737b5000424202f4000e0800029644d7081e403067800a86032b80062103c6c00160800509333b28800e07b92c000a,
  0x802eeb000ccc80066575580006080041b14bdc4800e080e683002ff08040082770005a08014990020c4809c0800517003b6480ba0cc15000960511bc04aa01af10022202ecd401b008003f102325c80620801f8500cb98801e0b6954001804c72400061b9950000c47f788006a215514000208000472ee500801c080130701b708801423f62000041760e8006c08043690003c0803e3e04ec00064661d80022020c640030081814f00030c802c317c6c003a0801d4b055008802408009f542bb8080f26ed9bc030c14a6a403840800eb90ae434800a4d0b98001403a0c0001c354b8800b401bae0000e060ecc003a0800cb34fb0f0803c21478800125c09ac004268ee90000e0cc8ebf000004805e238d58015c080a7bf0001e0802a04620c001a01f89800285589180054,
  0x8024d906ea3c801885c7c40026035968001c450ab0001448a918001e0800d87002a1c80340198cc00260800fb5004a38801618219c0038080014b057af4800a08004a9046e48803812b5a8000a0801a3f0d4b2c80440803b03002e348064080420700d0448026080013301ea78828217489c028808030290208b4826a080319100da00807c0803e29004968800c0c231000604afb50000c080164f274d58803e08000ef74f4ec80a684a5300012daae340060081d6f3000204806c0f8f1c002a0801835000fc0800608017b3055884806e0800d2100318880180800a750075e881000801efd0271c880360801a7d02eadc8012080051b0042a8801408002950f2f5080280839b2900066080200800c07054620802e08001afc134dc80263ba1e8002e0804fa5001f74801808002dd0c41dc80383a6cb4001c0e970c008a8e2150002a07fee400560669100042093436900002c8004,
  0x8000e9112300802e08013bb0a3e0c804a080019108001b1019f71002a080ea710051f4805e08036bb042f00800639e34c0108899244001a39d370004808e140d0000208078080016103df10801001b510000e06596c005a32b4c00094291af8003608035710005c4801a17c6680082100026900a8fc800201a530005208028510030e48128080624b0028dc82e608011a72e3ef08320027ef00006080018d080042d0230d5002a080289702cab08016080b38100be7480080f41b4000c0799fc0076081fb31000870800208763e70000ec804201ae4800a607a2d400120afcc8001a080474b00139481724a5440002408117370001f8803808003f501a97880121bba140046080127900109880865688c400a608014a101b600810408020a112b4b8807008002230c28f882e8080033505aeb8806e137fd402081191b40044080c37f005b84801e080478900d53882a40800377007dd08066,
  0x68a3c000e9e0230001c027c1800b60802b4f00140c801c081154500030c800c3c306c00e41a1e7c005a01a9a000bc080049d08c3a880460b45c400960821e8900021080680765e000420598b40022169de800b408039910445b0800608006490170dc815e24d13800960807fc9000ee480a20836bb1000118805a080075700355c807015aca4002a080222104e990804208e56c0008081189d00031c814a0800a57001b88818a08105850000e4818c0814083002d8480fe298c00005a2b36540034080351701062c803c080e00300084c808c099f4400d00813c0d0000cc805cd3864c004606909000121f79c401680806bef018e7c822810bcb400380e7f2c000c04b8440012080050b00de80803a076344009616cc20007a080029301a2ac80644138a4011a0269700254080690b00a0e8815408003fd06c1e08050,
  0x8025f7003f0c8012080404300b118803208000a33bd02c80dcc11ea4004208027b3000d688024081514500069080620803feb049a14807008000df01674c801444f1ec002a08000fb036b30808423bad802ec08021e906195081f408000ad03fff8800608e35ed00002c8018080bf4d00020c803a08002bd08004b1006f19001808024a10656e8801e08056710294cc80183aa1fc016435f9fc0054080b13100317c8016080264b0583e0801e063c5400202161fc003a74d330029602758c02f40d1c840010605cf4007e0800611125700819a0800595003afc8052080010d192e588020240ef8001c8777d00026067cdc000c080025f0a4cbc805a081f9510001d8801e0802ec107f2a480160801fd302e2f08060080023b20b4d08020033bb000100800d1f05db708072050acc003e5a26b000d8080560b00550083e226d3b4004408002d703ad24801c0800821001e3c807807c0740030,
  0x801b2f011a3880480800e3502b928803c19498000280802683002bb0801802c7000048080003508000670d2691014c122e48035a080024b022b1480463069480030089b03b000018803849c38800460281340008080e46d000b448030080055d0b1db480cc45d37c011402920c0018080098f7958fc800a0800e5900826880183ae5b8003c0818c490001208066083660b00012c80a8080047f3670ec820c210b5c001c268e3c001e080009d7c22e880180800239519c4880120c3c9c00262c8468001212c3a402141a589c002673e44003302635a0003008001a50f9b8080340e5fc8004e082fb4f0003e4801e101f40001a080033500af0480100d4cdc001208bf2f100001880da0814155000334801808004c102ae0c801c08004bd0682bc805c02ea0c00b8131f0400780803d91000b94815e0e0d28016c080017f46ad0080bc0908ff70000288046,
  0x80011b012d20808008000b5080011904a921001cd0921800188b0f98003c222780003e08363f500004c805808f1fc009c15d20c01ec0800337029d2482480e14040082080058104f8f08068125e60002408004c704113880460815bb90007a480561488e0005a08000e52a0f94812c02b7b4030a205d40009808018c7039df080643c12480002177184002a08000c108000e502d171001c15e65800062b3d6400680802a6b0102ec805808001f7067c8c8018080090504adcc803c0807969001adc8024080b9ef002f1c801226c4780014019a900004080122900d12880240802ce9003ae080560837637000044805a41bc40004c0824727000258801804006800bc2746000100080a17d003000802c080038f00a628807e09cc74006a080101f00a33880180801549004c38814408000170f9d2080081192700094805a8801220ab1dc00d6080316109934881b8,
  0x8047340022080baaf004ed8800c0805135001a4080300800eb74876208032376dfc0004063ec4001e72c4680030b2987800482fc928001e3babac000c08095f9010f5c801407c73c0082080001f0ad718803c02ae700050088a607000130804001a610000202dc94000a180000578ac38800c06708000065841cc0006084949b0002b8807e5d6f24017a080018512b86880f00801a7d0e8458814c2e1800007608013df114bc4802008009ef218fcc809034e4e400cc04f1540042080085f0117c880bab929f4003002af740018080cdf700103480520a91d0005a1a832c00780941ac012c08025730724bc8242080524b0212b080120808c8100224c80167bd560003e08005e71c53948042153e20003c08007090094488018084c495000428800a0a0883700000c805ab37c300012639954003e2493100058,
  0x8010c1012ba4800a080003b03ca98803e0320b400160800053bb3890803c03724800249398d0001a080021d7a27e4804208015f7002d288076080443f002844800e1bf410003008cf7db000050809408a1680132080061783e64480740805e1b000c9481cc04511400c2093a8ed000020840eb781d40076959fe8007208298d500027c8060080abf5008d5481400801c7300314c802a06c4a0006668a14c0022019950001a0816e5b0003448004080008b080026b01cefd00480800b47018c54803616cea800360805c4b0007ec801408076f1005204801808002b30302fc803cafd1dc00160800e1701f47080321058e4005e091b300042189054005a08002950881b8802408009d9bd53d080de08270bb0001ec8122081856900025082640800095080052f01e30900640803edb0018c080300817c570008a08048080024100b430801e13845c003002b37401be23bcb80342774ddc000c,
  0x80a9eb0004c88026081ec7f00179c803408017b9000f54800e080043f078808801e08002ef0649e480d6259da00102084b89b00003c8026080c0f1000350802402b768005408027770010a080540507c8001c080002b080002f06aa41009e6a23bc003407c6140030026ed400ce64222000dc0ff2b800aa08000a719d1a4811408231bf000154805418829400120e95a0055808000613d7e30808406500800240c0d6000042e1bf8003c0e30a000600800209c6b160809608317c5000324805a08009a902160080d8080a0f100a77080bc026a58005802bdb8002a078b9400261cd8d8000a0227f4000e08002ef38eb38806a080051122eb4c800c0801f0d10d81482d213a0a8001c4299f0009205ffec04420b59f80146084a101000164801c0a78b3f00000c8008082a22d00094c80a061c2cc00260810b95000218801608009fd50e68c8008,
  0x16b8e80006080015d01ae8c805a0810283001428805c7ff78000ac08007e1027e88806e0803c890044548172080363b0179b880080803bb900d8988078080160f1cbce880b20804b6d0023dc80e40a0fbc04be0801b371544c0801608047bf004d64804a08001d30b7500802e0da7cc009211af80004664d3040002028930000c08032150135688004248f70004256fb5c001e0802263001e90802408012d100cdc8817416cb600026080d01300017c805a08014cb0b2ca0803c081358000401eea0002c15e7b8006a396f540074081baaf00026c807008000a305f3dc80d47640140268080094d0169a480f00801e0b13bec480140819a890003348030cbba5c00100de534004202488800020811de500014c803c42c08c007e10f1f0015a49ab14001408007d3322d9c82bc0801a110b79cc80ea080009703b2f8803c08002a50058b0801a119f5c0082,
  0x27dabc0034080098f0b9e44809208077e9001268800609bf0c001007074c0072c0e778003c0800f4f0019b08042025a1c002a1069f80050081982b000d888016080026b404964801e0a8270001208002ab2b2bdc80ce31a590002808c27d90000608024080e9ef0005b8803c08001a33f786080180920c4300003080c21e64c4003c0806f0d0008a4804c0801607006b3480504f079c00de08000c1013240800a0ef31c003c080363700120c8014080fe1d000154837c082e4dd0001d4822201b9300018080019102376080483d6fb0000608003d700b4b480300802eb7001704806e0800dc7038098802e5b07c402660f8e60000c01be68009057efc80012048f8c009c08008cb6b8d8c803c0571240072db54d0001c08000c70800265096e890014544570000a08049df0015548054135cfc002c52e08c000c08001c901ff54807008009f7008e148066,
  0x80059308dc3c807897d184002c080227502db44806a08009d9010488c14408104bd000420803c08003dfaf35a880060801b370acc44801408001a508001d301f17500060ae9d1700000881000800f312101388002085d13700010c803c20dafc0052092c403000018833c083fd8500021081c8080000d151a40c27808000fb1139b080280800061041a0080680596b000180277000010d0eae000504a30c000280804d65000750804e23aa44001224ddd000200823959000070805808024d709f9c0803e1d53cc004808000a30231648030080b3c5001094802a06758001ae080013900e4b4801a01b49000de16931c02e20827bb3000550814a0802c57068c2c800a2b0cc8005a080062f0f9d44808629df98026a0ca55c00643d436400122b72f800320634fc0016080ef9b006408804208003df03ba6c803605d25800600d09c8005408113db000360806004a820003e,
  0x804fb7008dc08036192054004808074dd00227480fe1dcf4801080806e4501d22881c20e835403480de5ec00480834bd7000104803a08007cd098e2080600808047004da08006080161b0017ac801e0333d8000208016b500158c802e08008dd0a8e28809608000890300cc8066042540001e0800e8f0239c48020370db4004e080c6cd002af8802852de38000c080051b00c240800618fbac000c08018a7001374800c080b0fb006cb4804408001a32484d480467e9c30002c080042d00ef9880405eab38000608005d5009d5c802408002934688f48078209e140014080624100033480160800a8501ea80808409204e100001880921089ac01aea608d8028a08fd21d000014800c05a70c003c5be95c004c7f959c00860e05f000e8462ae0001a08db89500001480e4080dd53000cd480340814ea50006548080080011508001b100fb7500060591700046d920cc0090,
  0x223008000e0876eb50000948040080003b15fda480020800ef9024158800462e290001808053fb000f6080661d7cfc001201e750007e06d6d4006808000491e97dc81ea0805d6d003510814c0801159005e88802a08011e7028fe4802e7012680002d52a140030ba888400240800c5b009c8c80300800b650164d48016080050b007a7080a80826eab000600802a42d7ac0018080095f1286648066027330003609629fd0000248024082d74b00021c8068045eec01d291ca5800d2080065b02d30c845808199f900010c800c07e1fc009a0813991000108800e081b1cd000a94801e080006d039890803a0b97e400200856d07000254801e0349a000fc0806b9f018b9880f64c59dc0030080bdef001f4c80f6a1d430001c04642800380b64980004031440000c0848ff7000318803627f0b4000601c0b00018d5f300000c04db980054,
  0x80006708005b30279c1002c08121f7000148805808003b3080055d005539004208005fb003d148098225d6c024c08230b100037c80c00801bc500382c800a73a8980054050010006009ebb00030080074ba77f3080eaaa64cc00d2266b68002a0fa2840036080080f001ed8800e98773c0060b7de040156080b98d000550809423b968004808090b90009d8800c080010708001991a8501004e080025f00b78481266774a800320ff7ac004208000c1080011b051d1100120969a400640800101080010f0891250048601a1c005a588900002a031194005008024190b677c812c1fc12c017a080092b08b240805208371c500027c809c08056890004a48084b67e3400728c422800a8294018009e045e0c00340f0c54000c6ab0fc0006b45be000da01d17c01c608003f10316e082cc080004f0519f880520803d730030fc80680800d3f001ba4801008000950288fc801e,
  0x8003a1673cfc802808016d322ae5c80360800a570e8ed8842c0800241080034700f63100080800ec3001b80803608008e901027c80120f53f0003a08007b502414480725428f80210183a380056080033b1e762480660800059186a00800c69e0680024080913d0050e08036080c85700830c8016176fe8013e080026b0066b48006951480011c080016708007ed010c59004204990c008808013270db66c80600800841543774808402e83c006e0800a750035f0806a13b51c0236daa79003700800a81b96850806c9160f80020081ad3b0000f880541508f00040d5ddd000260800eb70cb96c8016080004f1644d8800c08202000080800757011ed0800c3aa7f80076081cc0d00009c81dc0800565007cb481c2933d10004808007d389fbc0800a08901c00260260e00018025970006c0800223080060d00e67900162e7dfc006c080096b01719c80c820c81c004e3166280034,
  0x800fd90103d480ba080856f003e708168080218502a78081aa0801acf007ecc80de81a2f0007e057c6c00fc0801951009ccc80020801a6b17c5b8803a0801357000b7c80443b5cdc00280800287080061100af2d001408013eb0063bc803608000250800373072959002e0808465010d94800e08142bb0013a0800c080017508001df024b39004e086ab130000bc803c08029c300119c807e06854801ea080045d010a1c8020a349cc0054081cfb500007c800a0800905067e488038272a68015412c4b00026080092b012ff4801841bfac038a0801181004480818c0a58a1b000008802e0804e1d000b7c804a080a2d7000958800a06351c00140801f9706aec4803c647564001008008f982fc44804e0232c80036235644000608005ad007410804808009430f8700805c0802fab0011c880340807b3b0008a08024080499700ac08802a098f39d00000c80bc08066f50118b481a82ca75c00060235500086080ba17003dc480580cf7440008,
  0x80183500651c8036426798003201af2400761503d80062c520b400160815e1b001518800c0800fef0295b080325d33a4003a2587f800bc08023bf00a22080060b9e340072060f50002a08006b928fa14800c521c6c002a0379d0014a080003b0800095a4c2e543481d809c009008091450003dc809adb6738009616be04002408000a701ddb480600a429cf00000c80180ef0f4002a2187c0003e1ea5ac012a0278d000d476808800b4080774101456082464b5c5c004e0800b23004fa8803a080075105d69c80020826099000ac080423b6ecc00160802afb034710800e080487901e5ec800408027b90071f4805409ce50b00000c800602809800420800137080016f2209750008265d0c0052037980008a0817603000f5481980800989003b4c8032080011b0800259027a89003a7cc6a4007a082ca43000730810c0819b0b000a988140add898000a,
  0x20bd04014008da72b000064801c08064c101d9c480140805cc90053cc804c0800ac1056cc4811679091000de080011b02732c80580870fc001e0800c2500883881140800dd55041e081500800301238500801808434dd0005108020080a70000a08101f500056480146755d4004e08100b70011d88336052c4c0316080dcbd0001e0806e052364000a23ded00020036af00070080033d0abab0800605c5bc00c835a21400843f1604001ea2cf50005850b68000a414f1c800f08f3288000a080060d011e448054080823f0013d480140231ac000a8e4b20002c036b680178048f78008c080782b0007008046080011500e9f4803c08002e301ed748054a5258c00140819397000304801008069170003b4800e7f47100010080010f080016f04c5f102220cf8f401280800f310125fc813004fa34009c0800acf0a14b4824e1eea88012a,
  0x8004e10cb6d8805e080310902bd64805a080cabb000a9880065f427c0044082ebd70000748004943ee4004210e2e8001a082d7310009f480460777a800060800b030964ec803c12224400320806a67017f20803602f69c002e080625f0136c8842c800940012e03fb2400180802807004ff4803ac48540007e033f9c00de080b6390009d88080081fe1d0001788018292c1800940802e5b00537082ac080082905cbf88018371628002ca560b0004203d1d4002a080011923d868805208282f70001d4809e080003b080010f05b1f90076085bcc10002c4806e080043f0e07d0804c080b76d006498803808085db007288801209b0bc003c080060d2ce2ac80180801ab1003e74805208018fd0220c8804a08fd45900002c807c08461f30000fc829608d7f11000020801e2574dc001c080069d10bf3c803c0ee254009601bb5800327de7d4001212278000541f49c800e2,
  0x8026590022ec80a80e4f6c009608001cd018d508038dbc5c0003c080076118039882680614b8005a080187f07aa6c800808551050000ec80040800cf100ccb48042081fd8f000108803c080673f020d30800608057a902f1548008080cd250014d4803c266fb400643443ac001e046308009c192360007e161b14008a0800c5b1d87d08006080014b027cb4804a080188f02f470804c0832d1300055880500800241077c488048036bc80430080ddc500541880560422a4000a4fd95800203c01b8000408002090192008006020ae400a80579e400209028c40018080bd5f0006bc803c083a9b10001348252080b9a1003e38819e1f90840030081933100044c80ac080913300b99480120800463196e00801202e44c008c49b304001685b3a8004808054fd008298806c029e5000080ce9e000340801813099318803c08069c10003c0800e74636c0006,
  0x7cd40001a662e34005808114b900023480540803f0d0065c4802612a68800960800a21213e3c82b008000ad08000df016b3d007490283400300800029102d1c804608005c900271880140809b17007a60806c4e56d800ae080071f16780c85aa080ba790002e8801e29d30c0012370c9800420b51ac001408046f900113c800a0de1f8001a0800cb9007754808a1e4e5000240800053080013706a649000c05ec90000a062f34000c03e3f4000c38ce7400ba0824c5900034880020801e4f00db7c80822916f0000c0bff28000e393a840040089e98d00008480a2080178d0eb4b88006080013702d0b4807208000f100f37880300800241238ab88042080017b00c264806605d5e8003e2202340102084fa4b0000c880960ab11c012408004a30233dc81280809ebf0016348156cf99c802d407f860005001f28000220800061080033b056305003208275c5000ba88016,
  0x80336b00580c807603ea0000ba7fdfac0012080012508003ad057bb90060080359b01906880c201d9cc025008011054955048162045cc0036608104bf001614805c080028100664480960802881013e70803012a810002e083e61700009c801207647000320c4bcc10000048024072dac0022080098f0221408024080122b002c5880604c1478002c081e2ef0008608006080452b0075a48028ad694c002408002a100bf048032110b48003604be44002808116510023c4804208001c953149880026aca2402ce9bd7c800c208011fb0d14f481c6080c55f0002288464083575b000560801e1000043d454ec80580823e2d00056480b4080007f02259c80140867a4001608052c7001ed8800ca255e0008a0800119518064803c17861400300220ec00084e0664000a08007610054f08014020e780024056a2000580801b3100d0b0802002c57000dc0800ceb7c6098803c,
  0x66128c00542e564c00dc08025430914f481e60800617019500823a0812f2b000ce4835608f0600006036d1c004e1a15d80064140fd0001449580800dc615c90001e085b6c012e8887b8000c062fe0001e02f5ac000c1dc27c0064080151703029480240807fcd0005dc800e02f0e000220814b850025a48054080059900543c8012080006d08000a7882cf1005c08057d10200688042bd12a4010016965c00ce3225f8007006481801b80cd19800f008e7980544080026b29ff408048080067902d8d0802a08051cb03372c805a080254f04d6b880564fa63c0018080a18d000164801e0806a4b00df30805808023dd002fa0800808047350023f080221f389c00aa0801f4b022c28801e080becf0069ac8040080024b7b89ac800c080252700e8bc805c0972bc0012bb7a3800720afe0400280824ee90001bc802c08570230000ac8048,
  0x801c130360e8804c080035b023340803c0801cf3005ec8803608023c509a9bc80180800dab1fb21c8026145fa0002209d2e400060800805021750802a0804429045e1c8002080079d1be6388024292930017e0800dcd6fd8b480060800371500bf880960800095080013701dd2500b0080010f0507ac8028080025f01095c801e02fd30001a1d338c00b43beffc00dc0804cfd0024cc806c3cbafc0002080077314e42080160805c4700123c803e0800c5f001ac8816caeac2003800801a23000ce08442d0ea2c0032083dc870005a8800401ba5000200810111004d308016080079d07eef4800270444000d008000a702f5e080147b8708004241ef84001e0803b5f006688800c0803dc100046080040f24d8001e04cfec005a08351d700019880380800287d78e08801c08018430c2a00801e080375d00044480500800d0f00250480160804dcf000d98800c08479e7000120805604bf1c005e080783d0021788026,
  0x80b3c50007f8800208d86ef00001c80640812ed70000cc801e08000c50800119025c21001a5ff9bc005e3280b000020804db10009f4806c01f594003a0800a8b00ae608014080037100f0c88052202b54004e0873b5f00016881700812db500065880605eacc8006a08004c107040482e208006c5005d00835622dfa40010709b2400540802c930190448014075ba4004c64a3c4009c03a89c004e0800a1f0087488008021ea8000408008dd0040e08012024a5c005a7a93b800201e3808004c07bcf0000c05d798006e080521900f8a48006241430000c086d505000028819e4c190c01c80a975400c008080cb00293c80060801a5121344080460246b400180800b0300366c801a0f1a3000040edbb8004e06f66c049a087c7a700003881ec08002b33b5f608012c2edb40004080010d0311ac80380800acf03b4c4804c070884004a,
  0x8654530001108088080b9a700b280803e1edd2c00d043bc24001808065a5000ad480d87f4f6401a0080521b02ea3c80dc0800a7b001f44831e0801b8314bad080843308e800060800d21053d54812608025810006f0803202802400760804b77001e60802608005a7002864805a055460002a04c94c00600812dbb000b9c802408044fb000d9480360828487000338802408516910001f080400801c3d00e9108002094d2c00ea08004430a39b8811228410c00740801273178994803008027b3032e348196080149f054120808408014cb03abd8800203e8e4001203133000180800b9b264d40801e36c68c00600800515011e04801c025cbc005a0802263001278802a0688bc019e1a101804ac088fa73000050803c01fb08003008008ad02b9b880180f4ca800520d9c1400060421f8003c08007510d0d4080180a44300054353d18002a088d4c0096,
  0x80086901f398805408019db0026a0805cab5908013208001f308004bd008ee5004608414a9000528805408000b3126b70804a08001510319f4832a0aa01801601036c8000e08089d100055c801c08055c9001a94802a0802a130824408054080024108002e70083e9003e01bbd4009a0800a85166d2881040821fb300142081f008002651db50080e408056390015d8802a08011832d7b0c800e08007cf26e1a8806408002570c5a00801e54cc6c004a0800f670549b0804608001b702dc3c801a035e70004e08002ef01f5bc800a080bcd50062408110080f8d7000a60804c0a20a800441fb380001e03cb8c02d00835b2500043480f40688d4009608370d5000090800c080004908000830e73a90092d2f2e40004328ac4016403145c01545ff424000e05dc4000360d61bc00281af79c000c080060d01449c8018080013d02121c801a026228002a02612c002a080143313cf6080a02659200008,
  0x8002e302d0d0806a126ec4001808039a702f19c8062031e98005403f44000642f383800ae080006d089694813a080836f00054883120c19f4001e07d858002216d5a401460a5d58006408bbebb000030803e0800b03098e048046084236b000168804e1ee07c001a01ebd80010080510d011c88810401f13000b20801da704cc14800c28b05400d45995f400160800f7f1815608056080073700fa64804608005b3b06b98808a03f0b4002a080013700f3c0802a0296ac04f4d927f402321e07e0005008ae4bd0000808070080036d0a01a0803c080283f0eab58800e08003290341ec805208002872bb0d880185c8608002607da1c001201e6b800460800053080006d26a00d007a886178001c98841000621528840006080a5a3000740806008f48000fc0823b7b000658801208001612b53a48094039e64003808070ab00c4648022,
  0x800b651b0f94800408017a50280ec801a0802d3b0070a8802a081673900040c8028156b7c000208000df08000e905b7010010080003d08002e30418210032080063d0583f4803407e18c002408075e500207c819a02b10800100cb5680060080016f19e67880a408078e50011f0810c0800be168a558804e45a34401020ab1c801d608010bb0095b4802e080274d0d7fd0806e6f07e4009c080c38500238c814208009fd0048d88014080768501459080160805e3901d0f4801ec0ef2800d20800c5f10e9e48018080046900a34480380807a690032bc809c04d24c0082019c08000e70944400220823081000a38807409f94001b60808c9f002ccc81020801979003bb080a2db8a4c042608002810800283041d410010281220001e080066500cabc80903c33fc00181d2b84000c0800133a3212c800e08000a301a8a0804008000bf08003f1022261002a03b8bc004a0800949009c28801c0800871022d4080324b14540096,
  0x8003b909dd8882286495d8001e4613c40012080416b000858803808cb189000088801e0200740024080062f00431c800c07edcc009c02af7c0096080c04700030880341a4a50000e0813f6100013c803008041ef00079c801c0820fb10000b4804e0804ab1002040812808383f9000070806406ebc804be080b11f000a5480d60818875002700807a131af4006002fc9c005e0215d0001413fd1800766d661400420802add0541f88002080062b005ce480b8511b3c0006080004f08000b511c269405a08749ed0000b4800e0800a6f0027f880100bd1c8001808013ff00de78801a30783400760356b8000eb9ba8c0048029c5400581bb0dc01100801edd087e5c81002811e400de45ea00008c080819b0049d880060801c8b0632bc805e5a11a0014008019a9001de083a260d73c02fe11dea00020080dde90019a0800408032e9000888801a,
  0x80a11b00102c803e0801e3d040750803008005cb003610802a0896cc00c4a844c400fe0800125093a2880940f4bf000201080d002aa08a24670000e4803205358800284a8818001a78841c00960800de5202268810c86037004d00801c450066d080221985640036080531d017d00802c038698004c70cad0002a0807bb3005604800899650c0004080614b00165c803246ffc0009c2e60b8007e045ee400040e019c0234080011b438894805008003b901f5748016080d397002bb0800e08008cb1079fc805a0800335ae770080460800e1d00156c805056c29400420a3850000a0806b23000264800817adc4002405d9ac004808006d3006c348054098f2c001e0801b6b001a5080420808eaf00071c8034080085f0419f480020805171012f80803c081b14f0003c880820386f4001408005cf03df1c80b808000710c1a7c80b408035a102409c8276,
  0x3a5080094081572d000ea0801e0801ddb0526bc80120800337007f8081040800f0b007288805a1191bc014a080004906be90824c07080800a2080006521226c821c08a4f2100008c801c0800503003abc801e6ea948000c080004f0e6190801e7a8974001e08296c30000788036d71b040024094df40054987654002606cb50005814b2c000ae9044f40026080e7dd0003c8802a05d784002208079f7000480807a273814006605ecc0000a4daf54003008041090059c4814c0817c590010fc81b6aa822801ae080247f0038048002080253100762880160c89ac002c080a1ab00032c802e080009d08000e3021f79013a0813f8700027480240464a40078080102b071d4c801c0800d810877d481a608242090002d8807c080031d175ce080d40cbea80192730714001008004eb0166ec802a0801d4102a8a08012080010f02e2b4802a2009b8000c1269300012,
  0x80018502483480420800607009798801a09675a5000014800427d11c001e096046b000030809c0317b801766647b403a6081c7d1000ae0809027dc80004e03b484004e080058f1da9a880c00b7f48004a19c9340030080032b03441480060e15080040080978700193880020809a1b0006ec80760a3158006e083a19300007c804607df10009e080bb430029a480840800da30055e481cc085207f00033c80020805215012d30807e080169f09e4bc8058080a3a900e3ac80480817cdb00021c80020800d0300a1f08028084408f000180850a0800be905b6ec8006220c20000e02bdec0030654e9c0018080808d00962c809c05eb1400be0800ffb001e0080260a0864007005490c001208021950012f0808c04023800642c7ab0009889de60003403a4b800062aa734001a0807b01004b888004080694f0018f0800c0800871114978804408036d10042708024,
  0x512070003c08005bf0a9308802a083010f000054804408767c002a080076100275880161b276c003c027c9c010e0800593052518839c08118210009308018080acf1001080804208030790a0854800e01f760001208021af001c84803a0800dcd004368805c10ab30004e3bed44000408000bf152ab480320c8548005a7f97cc007e020048005243ffbc002a080b65f0086a080980800cf700a5d0807e01d90c000c08f0a400061275d0000c35edc8012408002f90081f082ae1b8414001824a2a4006c080014b080033702b96d015c0815ae70008148054392b0c00de6f32f0009c1c3b5800b4472d90000a0888ae10000b480300a6946100000c802c155b3c003408009c74b4fd4800e48b2c000880eedd00036082bfd5000114803c04a4cc010a08012cd0fe728801280b5d400160e683800720800cb5001a94803c,
  0x80006708000fb0692ed00060fb560004c1a9ef80078043908001e0806cc701a58c803699ff30001e0810b9b00018c8054081774f000174808c023b6400d8080032908006fd006e2d00c40804ac5015da48014137b2400400801a510062dc80182b4e5c003804043c00520801b2f0f69f0800c36f5e8031e080035903726c8018085b5bb0000848042080033b074fb8802008001c90134688196bf7dd4008608002ab08371080521d98d403d808d15e5000024801a0284a800300800e271f21e8805a01b7dc00120a6310004e08012731ad014806a7f9b600044217f1800481305680042673bbc000c08096c1000b84800608002d70128208022bd9d8c0012080e6d5000348805a086f20900003c804a08006ad2ae5f0815a080058f0746948062080135d03b638807008451610000788062bbe86c000608001e75b0e8881d408000df08001610158e100a6085598100027c80960804e1d000b88800c,
  0x445bc002a08048130003608050080023b08007130066410028080061f021f90805608005510544ac801208002cf13202080040b39b800120807907001d4c8014082711f000424802a14e0a800120805b790030ac801802f81c005a08022750c4490807c9802f80002083c0c00400802a8301925480140801a7b001f3c835a080480b001e8885fa0b078c009608b56c700006880064790fc0084080efb30049fc800a046f5000120c87fc000e08015b514e270804c22c2d80066080015d00ac4480362ec440001e08001a3ac70f4806008112e500021c800808004c1025d84802445a1d4003a0800af100c078801215273c00c80806377000514814808017cb1ba77c80aa18e5a000b8037770027e01e514000409d958500000c805a09e1180078080013708001b7038719006c06d05000920800d5522075c840296e27800068d1e7c000c038ccc001e08005294adcb8801e,
  0x809a4b0057ec80ac080cac300281480da0a53d001380c87800028080003d66a170802034bfb0005a080187d15a0b480280805e1b011f34806623eb6000260e963c003a08003b3136aa080c60811ba500039c812209e0ad50000108004080477d00199880660895140068080040f024efc81120cd7e800921287f401a40be4fc02b60800779600e1080080a05a00040080e1710011a0803c458a480006080006702934cc02a2995680044080262700230080640801df50cac3880d2465f3c0032082c34700019080127b6e54000c47032400c60806c670018b88006080ae8b009ddc804008007eb004dc480b6cf0490002867ce60004a07f40c0054475a74008821b43c0008022ff4011898a63c02c408001eb022c2c839002250c01a408006c5093e4c8012080043f02058080320816897000604802a0800c0b010aa88006047cb40004,
  0x20dfc001408090df00fe2c8076080007f0492008062080315d00089c80781bf97401e4080064900d98c82ae035788002805ebd8003e0800ad965776480280fe4fc001e08030670285f0801808000d3074a608186a7e4040030052cbc0042025290006808001150a6d20803408010af535b78816e08000e50120fc801407876c003c080065b00d804801212b7580018074be80052083e3390004bc825408004690db61483460802b31005df08056082044d0003bc804c36bb2c001e08003290168f0802a08586c10000fc80f80801145007abc803c0800a7f00445c80368b0d98007c2a3990023404b978001208091f30006cc800e08011a73831b880240800529004c4080360810e8b004b4480120800ffb0034f0801e08006472f4d34807e802598007c080425b000a80800cb5db680024081ca690001e080440c9c2800ca0800071047bbc822a0801dd712ebd081cc08003f512d8a8800e,
  0x8b648002808ac393000018803608350e700044480060800d3f001e90804248f60c004417a75400b84a91cc008a100002984bca0806e1ac674001e08000ad080015d015ce900a008002d71042f8801205f7b401040820a5b0002a480701e33cc0270080043f00eafc83aa08002a1048ae8806a37434c0290080803f007e448006c046a8001e069154001e7ded30001c080069d0756d8802a0803fe9002c4c801408005274e2834801c08006cd00e88c805a2b19d0001408002f975a2e8800615973400460509d000260801a0301eb3c801208000c1067fc08066080022d079a8c80ac6349ec005014e6f4014808000ef080026500ecad0132080040900c40883540800269009ba0808a0302c40020089bfc002a080aa6b0018c88046080048b052adc800833e974001e0834b5500046080360806e4500ed8c816c09f30c009c0834e550002f480260837ce1000058805a0d03b40028,
  0x39c56c00040800ef9003d5c802608002f500606880465c1c3c000808000c1080024b017b0500dc08003fb03fa2c800c345fe4001e080003b1b1f20801408acdbf000028802a081d70b0012bc804c081140700011480060807a4b000c0080ce087d03b00008c80120800c8309694082fe0383640546076ff8001401a990001c0800b93017118803e080a4ed00d4a480183cfd9c005408047830031548082080064702130080140801087009ed8804e0859267000104800a08003050bba588044080b8bd0001a0800407462800560c5f2400060255e0003a08065f300036c80200800a1f00991c809a096431b000018803c08003e5016380803208934790000c4802808062e900072c800e0803f6500509080700647100072be60bc03da085be95000068802208012310046bc800e0800aa9001a4881d43494f002ac080abb9002e88803a080ba0d0033e48056080080f11dce880040800f4f337f50802008004c70c8c908018080065b0064c08024,
  0x801ad502eea880367c7a0c004e02cf10001808096ef00d7408012083940f00011480380802983000acc80062ffea000121661d4004ca9326c0078080028d517404807a08000593ba1008508080020b01d0d080f209ec3c014808185f900126c801a022d380046081fe4f0001bc803829516c00180804b850135dc801808025970041a4800a093fdc3000018803c080055700c96080720d98cc001e08005cf045e4080027e96ac00720847227000338800a1c071c0084087d83700012c80cc2de1e4004a2de770007208078bf001f0c804e1152100070456750001e73937400320805b010002908046080c659000e348264066e940012088d463000048874606d08400060801b7f001400803a0800427004314800c08004e1007fbc800e0802b13029be8803c080062f2665a080baaf2a6c00220802d710023b8802408008e10659a0800e0800755002e3c8040532bfc0014,
  0x801625016e488080b57138005243bf6c000c416124001891b65400021ad80800767d3964004a08001373f227880a0080356f051bb880380960680204080007f5144e083a80801a7b050ff0838e0801ef701890c8036b779980126081183d0000e4803e08075970044c080b206e04c000c0b3e5c000205c0c0003a1b5544004a01bf880010080094d0bc688800c08000a70800581042001001408022310d64d88012080142101165c80220800eb938b770800806f2e0001c18b2f8003e03bdc4001c0800a812df9248062082fa370002f0804c0800b99027ac88086082be6d0002ec840804702c022e08918af0000e08046032394000e085f18002825e438008a08007c900279c80200803f6702ef84802e365ce801d6d17d3c014a02d088004008008db01b85880140804717002b10802e0811eed00162c8006a8472800125138040006,
  0xa5d4840006029188000c01d1a00028067c50000e0801a0503c22c8114348244005a1051a80016080628d021f6c80420800335011e38800c0800dc9002fd0803e080187100106c801208008290036b0801c800da8001a0802ff5000a0c806a082538d0000f0808a01b5c4008ca46d74007c087e9b3000084806608116dd0001808074159848020a0d32ec003c084550500022c820408000ef02f984830608244b70009f8801608000350c3954800608afc00084301b48003c08000b548384080480802d07000750804e080277701808480442952ac001e08007c332d8908016080085d004674800c0802221058f2c801808009f761d37c802c335f8c020e08005ab0053b880020800a8534dd3480520813537001ec0801e043f74000828e0ec00220bdb100006088aeab00003c80020808cad005060801608330610000fc8036031de800680de758004608009c70802d480d2,
  0x3d5c94003403d7c400080b83ac0016977eb000262e0394003a04cef000260bc27e900000480701bf59400668f3a78008cc9b960019098a48003a21a3ea4001a33429800ae4f6d2c0016080014b08003b3036781000e3c77bc015008003d1b4b8dc814e0802c0900091881a6080207705eb648058601074000c035b74000e08053f3003718804001d5080014080085107fbd08054104d3800160800b5d3caecc8032080bc77000308800a01b41400180aed5c002c081aa6700208480581f60bc00860805147001240800602830c002a08002870363a0805808005d59ae39080269805ac002a0804f8101b85080b808007ed310860807e08028bd00099c800848b48c00b402c8fc002408015490b114c80dc2e277405dc0801e4d01509c8026038cf80046024624001ab0b5c8000608002cf03b954806c,
  0x8218b10000ac800c080050300b1ec801c08018d10b39dc80020800ce3003bc08100097a40013803bcd000200316d0005403c1a800a008014cb01e738822801c90801c4080046905ae90811e120bf40036ab9ee800d4082ab3b00008080583b4f30002a3d128c00860809acf00187080220800059027cb480b00dc43c00040842517000444803e71ba68001c5e431000242d475800208d57e8001e0752ec000c03494c00a80800443688ae480dc1df93400c214238800940813c1500288080327b20740070080246709729c80140800e3b05fbdc808210aa30000608000bf518a24833c29efd4050008002d714aeb4801808077a7001214800a080013708008ad00f0a9002a0800b6f0097bc801a0800449078dc0803002cf200034080005904acb8804a0805999000afc8018085bf6f00010c807208025730008f0800a08007b501f1c4800647b6b0000e,
  0x804e5f02b6288016047cac008cd6036c00540801241001d848012080020911c918805212d134001a081b6e90002808028b2629000126d97ac00360802ee70029a0809e08019a300169480c601e2180046094480900000c81800c37a401a609f2000406094068700000c80ae0800101080014b0169c9000c0800013a4cb80803c080b08d0003488026080f0bb00101c803c08052e500182c801008004cf0033b480a40857269000074805a0802ff90015e880287c57980056080a0f300031c803608001c101e9408034ba1b48004e21ee8c0038080e93b00010c800608003f1008fc080ae0493ac00300382e4001c08067e5007d64834808002510800517010375007801a8740032097a63b000028803c0ec27001080814a170000e080120810a110011cc805a0d055800060851bb90002a4800408002e700ab6c8042080170f000db0802a0a5a1400c80800751156134800c0e5f5400a8642c4c0048,
  0x81bcf500010c801008002dd0a955480fc0800493030174806e08000ad080014b1a270105e80803191002a50822e080f38f0056cc807009f3d8900000c80121a1f30001208011ab003fcc801a08012fd0446f8800a092b7d700000c80060800053036948800c080064d3ae24080aa08551ff0000ec800c0221bc007e08000c5080013d19aca900040927f0000e23d62c0024080156b101c6c801e313930004003d350016410fc28002e8e23e4000c275f940026080001f0e3fa8802208024a101ea5c800ecc15b8000408004a9003cc08042080158f0ceb8c801a0a87580184200000769900080380803d9d0088f08064082de7d00085886da0804679012e9c800a08012b5003900802a080025f00b214804206e3e8001e0800e4b02d384805a081e151001ab8800ebc3f24000a0800b89003558802603b60c005208000df4426c8800e08053fb00156480420bd638007c080a837001980803e0804ffd02713c801e080317f000b688030,
  0x80009504908080a4080002907cbe8800a08001f300a194803c080906d000504802a0824b0f000108801a0c46e4012a023fd00036080795d00023480204ef824007608002c5005fe8806e10823c0048201b14005408018c1002f7480049bf46c000208006cd007448801c12fea00002176684004608023830ef670801208000c5080012501da85005608722ad0000808004080dc3f0026588008079888001808065f3003028803c08103370002c080a8027e30003408004d5130ed880508d9d78005e062ff4012601dbe001c472cb98014e10000078d2cac80e004402c01f6080009d0acdd0805a33e4b4008008a7c2f000074819c08008bf00498c802c0800313169ab4801e081fa110000b080780800cc703032080220906840060134e8c009008000a708002b309d795001a08069bb000a88804208016eb07195c8058cc6ffc00080809199001b44800a3ac4100018080001f08000490c26410026,
  0x2ef8d8003c090ba000981d737000fa080026b12380480aa2222d80172044d9c0186d4e81802040822681000510816e08005bf5a753c80060815ae1002148801408018710c72e08012af048c005208088a5000618801e1dc69400e00909940018064fac006003617c00180802a7309311c804207f048002e01a70c004e08ba40014a12a6bc00fe080029500ebd0801c3dcae800a409a5601000010805a0f3b3c00420eb89800303b0a5800e26de8ac021808f8040180085fedf00004c8010832584003663da8801460809f43005e24807c08053150003cc80300800c610793d48002080388f031cd0801e0803c65000914802208b46bb000030808c08004bd156298802a3eabfc01020800d3d03cd408004080254b002c2880c008118510004688258973d2800861972ac019c1be3c40206080141b154e6880dc,
  0x8754c0030080085f004c5c836802a4fc0076080877f0106b083440b1a8750000088010082789b0000a88054685800002c0caf78001003760800140f106000181165f000520998d6900000c8036731a6000326a9954000a0802203000858805c08015bb0108b080284606e00090080199707c980803c08000a319df588044085643100008080249bd2d8004808000d3052828801808387f10001488004080030500ddd0806e093b5400a608008db024e5880b00807b17003b3881300802e03091278800616443c0036130230000808006fd004700804c08090df0052c8816415376002a6273cf4012a08000e52ee000806e080db67000c4480cc3f3c1400b4080051135e00c80180bf0d850000048022080e80f0007b0803008001f30456f0802c02d77800600885f6f00002880281224d800b4080078bc0918080120807a5f0103bc801e08004cd0082e0804208008f515aefc8042,
  0x80303b09c78c8236086230001c16d268000640ccec002c082d65f000094806a080074f069a808020021ac0000a2000005cb97b4806e0800c5b3f2e10808409d348000688826c001608182a50008708054080327b0004688006080045d02ee3c808601d2f0014e0800ae70051248066056ce800205efac8004c08043270029d080720840cb700018c80c6080139f03a020816a0b48bc01fe08004bd0f43908046080224f05d45c800648322800fea63d5400845223c4009c4c0964021ca149c400220808215003d8080060802b69005c1c8002109010002e080f2b900036c807e0802b6d001ff88006395cc4007a082656d000068805802a918002a0bc69400020803c1102a250804c367068003c080020904830080ea1f5ec400a80ceb5c0020080189b0697c48082090318005a080268300114c80180800bb901194c801402176c0010,
  0x477600044077378001608009f7003a44806007d064001e08033f107d370804a08011d70029b480640801cf900a6748006054ee8005a080ae67000ce48026175dd8000c0890300030080052900967080280802a6d001500801e041d2400180801381234ec4803808037d5015d9480ca080061709a650800833ad800004080139d002628804208048b9019d0480e00801eef12b1bc803c08113510024d482560842da30002d082a608001010168cc8452d634200040045ea0000639476400060818a75000ac880200c5ed8002a08000a708000ad0bc105401808018130ab86c80040800137080033501635d001eb827800024c2ae88000e8ed39c00780f888400060801b05003da080b8083dd3b00021080800827851000230803463fac80038c05098004677876400420803ae10247388086080173308c63c80526459d8002a106f2c01fa0800b1579acb0820403a23802b6,
  0x4515c0056083512b0002688034c6edf000120801d53188754803e08003fd2927f08012080157f00380c805a081e769000ef8800c025300003a0b33ac0108080006108000e519d9f50056080035f00de108028550680000e0813f400c03bc33c007e1ca72800540808ca70089c08196054894001215f03000360240e4003808056d500863c83ae4af85801f208017d500230c80400f476400a8024e6400180804c930010bc8006b861b8000808000ad2a0e38800c02ba20006408002d700bb08801808002bd02f0288014080038b010780801e0802543003d3c800a2347500044080bd59008468802423d0e0002a08014e300a244803c08822c70000dc8082042db0003608001f704cd04805a0641d00144019e78086c0800f7f15e71080241118180028139368000e081283900038c80120a9f12f000008803408265f90001b080740800f430036888004,
  0x80254b00f0d080280801c8b0870c08006080271701cdf480682465d4003c0801c33000e0c8040080683f000594807a457f1800b8080121f00a0f8802c6e96300096038c8c01ce08d84cf00002880c0080026900dfd880163824dc054208174550002f8801606f114001e080130d00cab0809208001a308001af081825000608069b30003e0800408076f1004248801a0801543029534800608000615381a880184e4b68003acf31d400ba080017b0126c0803c0298f8001806e2c8005c02cae0000a9cc2c4007e330bd00002080076d087be4801608000bf02d060801808009a930c270801e41bdac005a0804d2f001c80807a081120d0008fc824408030fd03dcd4803e06ee1800169291840056081ad43000af0807602d954005045958c05d408004bd01269c808401adcc000c08001cf32c2bc8026080006110000a7024911001e080033700536c805a080098903d6608028080ef2f0005108096,
  0x8250e70002e4810808a265b0000748006d492c0001c083bdd9000108806608453b30004ec80360803c5301fad0801e081133b00251481160b58e8007e080215f04c59480ac39c72c00b40800ad9211344800c9c786c0032bc2db0062808018670022208018080052f140f10804e35ce74003208004190079908072ceeaa4000632cbc0007c042048002608011ef155764801cb24544000220b3c0001e6a17a4001003f9fc007a080553d00037080360842aab000524800a01cd10016202eb24019a080051b00528880220858ce700017480127354b00014080188f01b1488052449b2c000808000970482248124083bdb30003cc80e408024d700ede4803e590db80028090efe300001881ec384c000162080273500287481aa0803be300a8788018086f58005c083597d000500800c06ae08016811ac68005808006ad101f58800207b10c002a,
  0x8d74c025c028a7c000821640c003a080038f17e3b08020088b657000050808e838cbc0008080007f19713481720ae600003e01ee8c00060827b990009988016080069d112e0c807a0443d800b408009e3049eb0804e08010b1000dfc800448b5740012020f280006afa4e4006897f60c000c844c64000a149ca000aa080184311cdc481f008013ed05a99c813e093d3ed000030801e0bb68c0096235ba800060800e750bc6ac802626a4f0001e19546c00280803ebf000864802608034d3027358801e08011c50031c4856204dec8008c0804ed700db408016080142f077a9c802a94e840003e08021dd004b34802e080a6cf0006188018080038b02101880143b0390003c08004d502706880d2080bdb300061c806a42702000020800f2501018c80162310f000241308a8000e2b379c0006080015d010b80802a080120d23866480a8,
  0x801bbf0e3944802a08009a301243080480807e9b0031a080de04c6dc006a081f537000e1080a408000ad036208803008002f5009548803008002d77dbb08807c080ade700039080121b630c001a357658007e0803b7103a754803a080009d9243a8801e080667d00023480020801253001358802408006796c82c0807c0801b65023d18812808015410d45a883dc2418c0026608000a306bf8480160801115001ff880602847180068080050b098d88801c08000476af20080260806e2900896c816208001e7080025102a43100780801aff02fe00801035f520003c059da8000208003fb09208480940803437000d5c804a0806c830073888012088c5150000448016037548001209d134100000c805a080010f0f888081460801b9d036064802e0564a80042c6618c000c02def4000c0b987400c608006cd00fa98805c15dbe000c40801e2b0460c8822a08155b9000d04816265d800010608000c50800347018ead00e40346740050,
  0x649a0c042a08000c7012dc880080802f29000ab8805a08073bd0009dc810221c19000a21e63d401e61163c0001608002dd00a974802c049dbc001ed39d000028041f7000a808007e10c47a0804408d4e3900002880180803cf10005488040080033700d3f8801e137a24002a04fd5800de08f327500005480661573500036080a64b00894c804208000a7268260803008003b300aa4082e402d78802a00802c090027c8801e0800a3900b23c800a08008bf00f768803001a11800060519cc002c058424003c079fac007072ecc400240800d2b11b14c804e0826437000df8800c081d23f0000f08080080bf0002a02e39c00220381d8001e08010af0015fc800e8277a000c0da7be000960800853002b0c84d81e83040054080007f5e935c8144080018d0487d4819e275a4800e4d79d30001403c2f80004080159b001aa0800e,
  0x2800003a080ccc04aac61a8002808061ff004ab8803c0804963002e5080da08008bd07d21c80183c2b54007e251cf0001e0989e1100001480be3e17c801c401add00232049dc4001a15b648001e08173170017d4801608017b9001170803c080866300211880740856ab50000708126080c6cd003074808866ff3c002008000595c803c801c080017b08003d7027edd0042080a85f00c4f8803c080026b014ac0806099c00000447af8580022210c24001e0818dcd0005888056041aac00661d2180017e150ccc05060443080090446e88003426ff10000608001a5080040900e485007210000c507560080120800fa30016d4801e37a3a000c608006650470f4805a0800a391ce4e080180800925018210804208a5bad0000b4800208031ff00eff880e40a96a0003a08002e30de99c8036080002508005bf0678010002085ec870000348006080aced00a4b0802a08105230030a4802ad4520800ae,
  0x8c7ced00002480480800067080011b1a31b5005001d02400ac8beb04004e031a10008408e6080096080009508000b5219bdd02b833b22c000e0d8b50000c080a0b500add8805833feb8003e1a725c00780801a930009bc8204393cbc02fa027ca000300800443582a00808449b338001c080006747bbc080123893dc00243850d4001808078bf0070ec8020bc97c401ec41cedc001c46a334004e08004c11002a88054090b1a900003080120805b9700747c8026b0882000960804a6b000ff4809a0873c1f0000c0802408295990000a88096083d69300006c805c08017ff00251c805e228708007201d9f40018080023301497c805614df6800100e6058001e080022d0090e4806c0e8c8c0096080050958a988806608010e700660c828408005db28ebd481b42c610c000822d74400340309b400440801087002884802405e7440064,
  0x8072a300075c806c0802db3009ef4802a89b0680018080006726f298805010ab78002e081af8d0002ac801e080003b096360801a0803d9d00051480480800191406fac801e03d420000605b79c0040580cd40012053f70007a0468c4026e22c6200224080010d02414881ce08d401b00001c800a080632f001578820c08001910c1c1080723690f40076082482f0003c080180800e090abcf0805a9ce9f40036080ef71000cf0802408008ad00f1088018080008904c3f8801a082262700100c807c0a8ba4300000c800208082b50074188102080251900149c806412693c00540dab8c008aad46c0001e03044400261bba58000c050aa000841436c801d40e759002380800c113e958080540fe8c8000808080d70007a8800a0801ddb05a7bc80200278840034080545f0009e480141bd5bc005e083a1350000d8803608005db002a9c80024b57280022,
  0x6fbdc80018d81868009604a48c0010080abc10004ec801408055270003ac809a1311c0006807499008040801993004a3880ea084fb8b0000ac801209ac30001c0801faf0071e8801408018d9009790807c08000b30b2788803c1a38200038080015d080016f09641100042d15d800500237380006150f7c0066096590002408031090035d8800a0800a8100414c802a0800025080008b144d8100025ab6cc000c0801b47007b44800408010790041ac801808698bd00005480c00230f40006080007f419e20800c498b28006002b3c8002c080160f00b2f080280810765001e608066082b03f000b4c803c691efc000602a2100002080269b0185b48006083dc330000408022098082900000c803004e0fc02481f186c0646080004908000e35b68010020c18bc000060283f4000c0800b2314512c80160800af10292b08006080013701425c803e085b8670000288082080003b0722048018,
  0x4ed26400cc080157f004154825008010031505c483f004a3f40242185dd000b44d2df800340c216000063045fc00b0080027713bbec80181f0c54003c6f7d14000a2638f8003e0800ae7473984803a0803c1f00a3388024086517d000180801201e8dc004e080016799f0c0800e080109d003bbc805a9695f000240896ed70000288018119438003c08056ff001300800a024e34002412d2840002080348b0008e080a602316c00ea09be8002f00ac6a00046080147500543c804e2f6028004208006b901a2ec838a01c4a001d408011e7005628803213378c002a02a880005e0807f19002874800c0809a550001a4803c08000e308cdfc803e299638006c0804121018a6080300801a4d000b80800c66af5800162d05f40038d3876c0036080534b001ba0801c659118008a08325c10002f4800e08005f30230a88030,
  0x5052801c20803cd1001c84808a08026ad04be8082280865a23000050801607ad240020080d20d004cdc800a100009509075080600fe970002a082bb2b0001ec8044080009d020d148084080f40d0002ec801c1aedac0012081dc0b0007b0805006be10000a2602a400240810b13000aec80180ec67c001e080079f001f98805002e40800820829c2900084c817604f6b8021a090c7ed00003c851e46fca8008ac0b44c00820c8f70000220bcb4007c46095c002408001d30b4744804824915c000808004a301e3d4801808114df0024ac802808058d500174c800608022ed022ec0802a0800abd002b2c802608021dd0a136080287b2cd000189433e0001409c9be90000088018080085102b0288004324fc00062080015d08004d501453d000c03904c0082080118d08aae08038044b90000c08afe13000028800a03a6740054081d9b30007d4802408028210013748044,
  0x80032b010880803c0803bc30038d8805a0819aef000cc4802401df240012084fe8001e0803761009034802808035ef000504800e080011b08001a300e0c1002a3d2134005a0700780004c7deb0004a4e1a0c0024080016701da44806a52a280000608018eb00d764800208006bb4e87b0800c6dd21800a80800373d52108806c0824b000540849e0100003880c4080001d53ac00800e080025108f5b4811e08009a33848e8807a080f67900022c83a8080014b080094d00d725002e0801d8902065880300800443076308809e0540c400360805ca7002900804e5834e4004c5e869c003c0806cf500351c81a6087f4530000288016024ccc001204882800260801867006d348066763ae0000a08565af00012c80902c14d4009008020ed00e58c8018080152500593480b61848d002e208006411b92cc811a081cb3b0001888028c2ecf8001202334c00200801fe10014d480dc08001bb027804801a,
  0x802a1d00f6e880600809caf0001b88028080b9d1000168806e072cf4001c2aef34000c26fd5400120802f2702df18803608002811020248056d7797001240801e4f0037c8805488dbe000381d06f0004838ff2000600800a1300a72081ce144434007208006ad019a2080f008000e308000fb213d0104320800449020dc48034080042d0042548032037870000a081826f0001a4802a080015b0800161140c89003c0b8cb000380802ce1008080809c3d86080022080e23d0077ac804808000131b65ac80361ff788000e0813cbb0005bc804004251c002a0800d870033488054026df000605c0c70001e0800be10f8d0c80120800959002f1080320818f050024bc80c408003df211f44801e0800133285c18800e59a62c004e05cd5000480a6ba00048093fed100001080462915dc07fe08c3ee300007880180806a690202988024080150b008070801e03555c0044084e7570001b48006,
  0x8052c02d0968d9c013e1ed980008408004634247b8801a58396c00180800f5b007874801240fab0000a08000670800107047a5500080802507006b14802e3ba5d0001814bbc001320a8c6c01da08001f302dfd8804808000350800161066199001e08013bb253dac800208025cd00b548804e0220c4001e0848e6f0002808066b3ef94001e08005cb01229880fcc43180009c100000d080005978746900cc1b56b0023a0800b9b001c0480c6083a2950000b08058080009d58f200809816d8f001600800c5b54c150802c03b848000a0800b99001c8c800c08025190012848008084757f000034802a080dbeb004c18802808009fd1d81e88002023aac00280803191000da480c00871771000054803016cbfc02a808041cb00047c8046a9cc0800aa0801159010cc4819003510c01560922a8500001882940a3080000e140aa400783fd37c0016080d65d000168805c9ec0b00084,
  0x8001b7026304803c08001eb0c8ab480480802cff0008c48026019d4801cc080002508001370e6731003008026ef083910800c06727800143cc850003c0800833002af88004080085900a170801a02568400220803cc7005238806803a37800a203a624001c0817a3700027c803e110d5000160805db90189cc80f09801b40062080006d0f0c80805401a2b8004008183f50004988020134f48001e07c04c003008493c100004c803c024ae4000c0801ebb008c8c80122fb82800461752fc04fa080669b0008c8804c352cb000860528a400061ca93800480800b99004808804e07bf4400040800a8b002c7c807e080011508007cd00cca9005c01a95000b4109f2800126a19440016080004908006b9051d39001e1d4a5c000c08000a7080019109267d001208004cf007f80800c080246b01b1f8803c08006a30ca7d080240800b1b026ad880d4080013d46e100804e6955ac01e4,
  0x80001f08000e91aec0900500806fe3003098800408000ef07e9c080380801543223c10800a0801115056acc817430000030800065598b25412208088190001d0806a080051b7a705480860800d81001fd0802408149b70002788088913a28003c17da2001460807a5f00080c81b6030158014408005ab009260801608004cf0800683005365005010000c1018f9480ea0d6e40001e02152402040836bdd000184803c08001d301673c804c080052f48a6d4804849acf40006080095f1cce30800c0800097046848800820025800280962b8005a08078dd000774800c01bc9c004a01c92800100800b5728cff880120818fc10001ec808424fcfc002a080675b009b58800c0805b8701a9408006081736b0022ec8086065d0802ca02c044004c16dc040012080328d007fc8804e080019102ba3480960805315000690806e0821a8b00053c802a08006df04f520801c323d1800300272e8000606c48c013a9a74880016,
  0x4658000d2082ad9f00005c81de08003a1ae5460809e08c0cb9000064801203db40000a033dbc007208002a52933b88048080341b00a5a880080895e6900003880520808cdd000dec806e08005a7031388801c08019a90043b08350080091d0142d0801c0de88800b00801cf30012f880280827b7b000648803850c468003a0d8c24001a5bacb0032808051a7003180808cdc0bc80024080181d0009a08072080364d001424801608000c50be5308042080577700102c805c080040f02a9bc80640801b730b748c813887f90c00500803ae5002cd4808a0801aff18126880580800e87000f788048a9edc8009e0d046c020a0a59b8016e043a24000a08006fb16db0880ae08013af007704802a081d143000468800e080289f014344802408058f10016f4818a080010d02ba40800e3aaefc01cc2d267c00fcc391440204082b67f00012c809e12a3d0000c0938c49000028801e080011502722c800a,
  0x1ea5400180798ac009c6608540016080202d12fcf0801408024b5000b18807208008ef00739c8072080452b0003a08052080002f08004a3094945000c076a1c00140554cc007e029f00005274f5a4001809428b300000c806201d018002a08086750002b4802e78ff7800863bf2dc002e08001a300fff0808408a16e1000018806ec9919c000ad32fd8002653fb9c005a08003cb799988803604e35c002e39fb70001805a120006206733c008a080179b1f137883c00805135035c7880160810c7900101484ac081d071000964802e04e888003808030c70004d8803a086da5d000024805a0803b5f0523b08038080006d034820807c080018d08003c7012dc9001a1d5ec4001e080329f00e158801c04a580001a06d37c0022130ff800240800455032340809201cbdc0042080e08f0011f8804008005db002898801e0801c8d00f63c8030c8334c003e,
  0x2a5d800e803508800120803373008184805a143670001e080035f04cfec800c51753c005abfad08008a8b1fac001e38d7f80008080025900f89880220800f5b0942848074124e0400280800e57047b4484da08001d30852d8808c080acd9006ac0832a16ff7c00b40805c770021c4802e0573d8003c01ffb0003854c8c00006080493700404c80220bff100062d28b340024081f6ab000dc48024080057700286c803aab025800a808000c101abf8800e080040f1ccff480300800c950912a4802e0800047628380800c08001516b1d6880720c882c0050081133300037c80c4059574000c21624c0002084cf3f000040805a15ddfc005e07fb90001a0804ab10006bc80229732a80110080094d0037288018297698000a19914c004e5511d800d82ce5780510215bf8035a0800b890079bc801a0818721000560801e,
  0x8009fd00ac28800c082e9b5000320801209b6bc024ac077e8004a0800805004b4c802a0800115097cc0801c5cb788001a9785a400b2080024b0800305006751000c0801297000e58801802c5c8004a0800c9d002fec801c0802e1900092480d2080041b202038806c62ffa0001a0804c1500e8548042080044f041f78801208022e5002d7c800a0cd530000242bfbc00b41c67cc001e080296f08d0b8800a07380c002a0800043035ee080240a0ae8006e08031b10004fc800a0800eb1033b88803e080261504bdfc820a019a18030c08019cf0044808096080a27d0074d4833c091dea7000014806c0800bcb105974800a2405d0001e0504540002136370003a031cbc00200813f2b001d248012080160f000bc8808e08001c108001d301eb7d005401d2d4006082404c003e0801b25001fa88016080322904d6648024053994001e080146f03b6288014313300005808004cdbd7bf0811c,
  0x5463c00900800e8f001bcc80600598bc026c08b9e03000014801c080f87700048c8084080079d0dcd348156590e68015c08002590dbc9080f80801073081d008054080db110026a88028d9981800620808eeb000424805a08151c30007d080341fd8680074080b16500c140801e080029370f2a480a20800a674531c080400800b894ea7408032aa681c00060808e8d00f91080a8080040900d880813c080007157d51880c201a86c023e77d2b80012a66b8400120c2ac0003e09428c0054080205f01432c80be0803f8b008e20808a08004b108108482586b0de400de0800529006ba0800602fdb4012208029d700217080040208f80024080000b080006d20d00100300800683002be0801a7d8a3c00060800bdd04b6e080780803929049570803a0800599109c8c8032080004f082fd8801808063b3004f5880240806f9b00026080480829165000370807008040eb005bb085700801e8900495080086459400024,
  0x800c075b30d480560807385002608802a2ea8c4003407da5405a202b8c80004246cf0005408000350583c8802a5179d40030086a1e30000e4801e08260a10001f8801208051c10023dc800c0805cd7014f4c801a0243e8000405d240000c0804643030918801a32debc000ad6bd20003c06c7c8000e3f60940010a8b6dc00c0080058102478c8032076018006008005b305ac98805e08000835918f4803e080011b013850805e080d34b0003e4800c0809a0f000b7c802ab44428010a08004070bfdd4808e0839cef00007880a4080092b01e590816e080041b00580c80ee0805a5b00e65880e0587b5801600807fcf000558800895cff80010258dc800920b6f8c0010080fc410013748030080298300825c8056081bbef0008f8801e0868b21000044804e01d4a00016080319f0028ec801e1af80800060bfff400200868a0d00014c803a08004070800e88096,
  0x80162507ced480220808fb9000cc0806c24568800620839c6d00042480722322400018080129700a4f08034080034701060880146c4d00001608007130045cc80561d8228002808f4cb700001883021ef9ac000608005ad02a458807c0805179000930802c080009d08000e305c5d9001e07b1cc005a0805083005c488058044b38001208058b500851480b41a65a401bc02febc0048080076102490c839e1103c80052080039705fb5c80141e74140006080da9f007ab0803c2122b80042080332b000554802e083226f0008e88072080017bd016f4801e29fef800080800ac15d0b7880340807e730042c0804a561064005e08000ef17e77080020801645132c1c801008013d900c9cc802027ec24000c08107a5001d548040b4c6b4003208078d3010750812c071648004808092f3002288828203c4dc001c2e94c40050023654007c08003470914ac8006085c57500007880a2,
  0x800281016cd4803608150350014588038080024b00db68801c080006709f78081320801b4f0077f48006032010001a080015b00f26c8012a013680016080013d2f1f8480267924c0009621c484001805885c005208028df0a9a40801a08242e10001f480480800d3d0b5334803043a134003614975000640855d800383687380118080035b094818803e0aa6e401504cb5ec02ac0821dbb00084482380802a5f000a148078080003d08000471f6b0d00861a86e800220800971001b548020080650b00107c8034080d0e7000c8480300818d310002948048031adc0098170f3c008808002c503779480aa0800199034558803a0229bc007a0232300034025bd800f242ec9c0018088175b00004c801008012bf002b8c805601d998002217cd54006c02712c007a080106908f69880820800b51002574818208001a3027fb0833405b9c8008c086415f0001908096,
  0x800ed100642c80c8023524009a2000007226128803c0800ffb01a5b0801a0800af11dfbe480e20b39e8004e29484c02be08001af0cde6081ec03d3080002029c24001808223ed001244802a66b5c00096080427300051480d20801d4102f17080040801b23002178801ecdec0c00da0804a6b0221f8803a08000b501d22c80840d6ecc001a0df058004208fffef00004c8054379c4c008459045c00720833d030001f0804008259000202e117000a808001eb009be080600580a000f002498000e201d13c003208000d3016378805809a4719000018805008008590a7938808208003a902acb4815e080137b001418800a08001fd009e7c806002a504003c08037f7030a8c8044080004308002330b04ad006c0e593400222e2468007e4019c405a036faec00500806c7700579480128236a8002208011470b880c80200219f4006c04b4040034,
  0x801e2f004a7c806e082b8070001108030080101f00787080340802627008928800e01fa1400420739e800e43a29e000580804f6d000a50822a0800e2106b1dc802808009e3003204800e08065ff01d0908022023d540128057524009a081a1d1000ee882540247400064080015d3fe8f8800e0818f2f002204800a0800cbb0013f8800608005a706fbdc82c0081d95d00011c80be0800d55145d408020023b00007e0751fc000a080035904a3d080f808005ad00b200800aa3ed5c00321456e80018080248502105882f408020a10022f080180808e25000440800aa8818400023730780010080832900061880b408059ff01ed20801e215a84003003444c003ec2d23802440802047078000800e0ccb637000004803a0800773006990800c0800e5d09cb28800e080d6850003c480101054ec002c08024c50007c481a807850400086dd6d400480a13d4001e0bcb480016,
  0x8000c708003350138a9006898f2a8002208001c10311f480780861afb00009c80ba0800be101179080120c1164004e080a5a3001770805c08003550336c88042080087122bbb4802447b154007e08bbcb7000050828e0cd2c2500000480580805d6d000684805c080f1fd000aac800a0800337697578808a33348c05f6119fc80004080db3b001e9080201899b00012d196fc003a2ee34800300800b894af8988042080006b02283c802c51f28c00164d0fd000301429b00018166c80003e08a450f00003480180d1954000aa3e3c0005c0426f800180d8e0800220f6dd400144a005c001e080052703c130802a082a68300094c802208004eb00dd88802601f4e4006057b42c004c0d0fa400b4080055dab2a9c803618bca0006005aba000360801633033924830e3cb428001e080b263001d74800c0800c0b09a79c800615291800a6,
  0x90a88000a1eab540048025914002404d37c00020800137ae35a88052025554002002563c003a892e3000060fc54c000269d700005808000fb00e49080240814855000d68801808e126300004880d8080024b028d588012478d64003c080157f042834806e1540d000640802c2f0793c880420800425bdf93c809c0811cb30001ec800e08fb06f0000108016c7356c000c087f78f00006c8024086b6d700002480060800133019608803c0801fb50015008164aac968012008031430022588006048df4007c56ad8c009c0800da3112eb480180815cd70007d4807e080005908000b303a231001e0822ffd0000e4803608c196d000018801808001390193f8802a08487c00da0e0590010208023f300adfc82082db69400020803805074d58831e0800c89011d6481ec08059f50006dc806a0801ab11a4ed0802405d0a8001408009f752cb40802808006f1033b1080120801da500ebec8012,
  0x8007c90819e880220800035080008305406d0012351ed000260b971c000a022fb00018080044f0417c0803608313bd000054800c08007eb4fab8c802a080147100a428801a274094003408003f1020ae4815e080062f0464b080120800f5900fbec8004080115f011004806e08001cf1a11b88016d31afc037ec56760002a0868bd900003c8252c793f801fe08016151e108c8012080baf1000c1880080600b8005801a2f8002c0801a6900653080c0050650001e080035b01284480760800101019f0880ba08070f900d1ac803c08011f501590c801a0570b8005405f540003cc9ce78002406580000720809f77000254802441e74400100800137023ba4800808057a10005e4806608003590f2eb880fc049ee001c806e4d0036c86f578021c2693c0000608003f5061274801c0800b1b66911481104f685c015c081b0110002cc800c04e5fc0046080545f01d8808014,
  0x4d2ea400841ee0cc00124152e0001c0800bdd0f9ee8801818ffa8003619d07c002aaaad9800021f9d2c03961d9d6803840802077003340813808000c50576b0801c023118000c4ff80000060be38c0054062d6c0024748aac001e0a1f8800425de4e400120503a0001a0801639001cb48082080438b0013c88042080280703f1bc81b60803d79006ca8801e0825c2d00009c803802edb4000608001f301f1c080547753180016021d2c002c076b34004c08000df03bb148030080065b067794802c05b5c4008208062ad0108c080b67bec5c0652080015b080017f07bf91004e080033708005170050dd0008054874000608006ad017c98801c083626f0000c0802006e380002803e970004418bb88003a080016f080051502432500660c202800a8366528005c02cfe0009c07be18007e080153d019d5480ba,
  0x16a0a4025805390c00d2080102501c4008082092ebb500000c80b6081e4f3000d70803408005090607088212095efcf00001c824c083d93100008c810808003590629cc801c08289f900020480200801a3f00203c806a0803e23000c3080300800959002910807e08180bb00033c801e0800db70057d8801e8b179c006008020fb0008ac800e0802fab000860801c08001a5d911188002756364000a0800de7006ab08170080d021000e508058080017f00ca8080a8080074b00231080a208007ed01cc14805008006f7013ed4800a0805597000bb8800ebcb774002e080005908000df0819c1003c02c0880072087d31d0001748134090c6c300004c8030019fdc03040802b3d02519481d40381e40026a09360001e080074f00377c8034155f7c002a0804b85017028809c0908577000030801a35fa1c00d029fa84001e0807ed300d9e08048080457d037e9080080800c610049408042089bc630000ac80369b33f0000c071c1801b6,
  0x801357043cb0807266fd44006008006bb0099fc808c080250700da84818608001cd080037300d9a903e808028d507528880c89ef8b800040d35000056020ecc000a294b40000e1b55dc003c02e624000423b47c001808086a70001bc801a08020e3006ac080420a35dc00d608001e702fd308042046ac4003204e668002202613c003e080241701326880960d5c8c003cccfa9c003a3bd69000fc0801633209ce880840809c7f004a7081f4659878019c0806601007fb083c80800cb98a1520806602573c0078080032b54f334802e08010fd00bce8808a08003df0066b4800c0a4664000e080020968b0c0809c0803775030778808a20971400044dc8d400120ee63800440d9640000a08029bf000a2c8018aa556c00060800859007ef080ec0744e8001208000fb080033702389d000608016f72b31d88004371820003c3ad208010a,
  0x800191112b908096080045508004d5009f55003204e6200042020c3c011e028e60003c080006108002ab1e796900080b3008003608003d143c2ac804e2a0170004e080083f006a3c806008004bd014d648072080048103b27080a60801f49004cd4800e2a9b6800460806ac100237c8032080474b0005f88034980490007816332000e601b9f400fc542e940088080174100141c81920800f532c53f880200800e09039938813e080008b0d663c8154080cd93000f3c806e0c2128001e0800f47377e54801c03309c000c01f7ac00201ac09c00300e2acc003a080a6ab0040c881da08049e50008f480f6109d880086024d1c004606c4b0000c08077710009a8801208c0ca900005480421a7990002c0806fe9001f88800c08059bd0032e0809c080768500633880e408014210024a0802a06c19c00660800d0100688081421836cc01401145740078052d2c002e,
  0x8000c702d660801402255800362be6dc019011fb14030e024a30047808007b50530a080cc0828f61000588803041a078001e06af2c00140809947004fc4801c2b164c007a2d7a080048021a78004208001b708001f30089ed00186f178c002e081e6370000a8804208185ef0002dc800e040dc8003c080357b003aa0802207ab74002603881000340810237000eb88080928ee8001208002b3005fbc8024044104013c0805449012da48012080d3fd0001208014033238002ab63b7c00480e23b407240801cf30007bc80121d146801142ba880004408008290097588012081e41b00008c803c08006f1034cc4801e080bc6f000e608054b66398000a68966400240808143001374801e08009551b44a0804e01af6400140807415010a0c8004aa1f9c003c0ededc0020091b5c005e080014b050a60801a671464005e,
  0x80204d02ad0c8076080164502884880327d5244003004936c005213e5700018059220013a08008e10b3764800c01e1f4006490b2bc000837628c00063552d000240803f5f010d388054080576100608080220801bd9002334805408101ed0009fc804e08028510c7038800c0801391060420800c2b7bc800e40a890001f20802e2d053fac8602c7a1b8002e0802abb000774801a08001af034fa8800c0803023000ef080300801faf0048d0803a08002a50059dc804a815578004e08008e9632144803424834c0038080248500827c801801f21c000a080358f000ed0802a204384001a029518004008000d302ad98810408087170004c0801801e3b000160808c890021fc804e0802803019278802405f10000560802173002e7c802a575600000608082f90003f4808483b06c008408df93900002c807021567c000e080007161ffb8804c41a4500018,
  0x67af1400d2080067f0800841002b7900be0f58ec0056080acf10003b082dc08000a30330688054080f805003b50804008001cd016950801408013430085d88010080085d39e26880d2022b6c0096080949f004a2880740800e5900d1b0801e0800b1119aadc842c11828c00100800335024ad4803c2280b400240ccccc00087365140016080002b08000712166010032762104000a08006a10059888018094788001202d36c0012080157d0973b080a405709800900b4ada9000008805e0296c400c008006f1004d048072060198003c08006850d12b0801e0802dc501af4c8050080ab9d005494802434a89c001023e4ac00983ef9b4000a210ee80008086932b000118801e0800ed50e257c80044e4d4c007e081593b001ba881200c5d1803c208027a701133c8294080475d001874801c121fd400060800095080016701882900a837a358006e08056150009ac8024048fac0018,
  0x9069c00080800ad9001e8c80160800b650f2fa0803e080abc100545c817203d4400300081e2410000c0803008035d50005a080020a15b40010080041b397fa4803ed6e5c00214084fda70000d8839006d0f8001a054f4c001e0800a6f52b3b8802a2bb44c0058080d1810009248008080f193001e5c807e080098566e318803a080194503860480620800409010f4080540800f7f60c538801827a7d80048021ea800360803bd100046c80422c0678001801fdc80042080045d03857c803a08002770381c080fc080008b036c18801ec87954000e08095810001f0801202098c005a2319f8001e0801d9500a774802e08038c500b100803808171130008f0819608034690206ac800808001a350731c8046080013d080014b0cb179002c080568902801081ea06a164018e0803a6d022d80808208000b3082c44805a117588000856ec48000401cf5000261152c40072082aedd0000808012,
  0x80424300035c8118081f00d00056481ce080aefd00018080120812a2d001d4c8152691f78009a05dc6c01fe0817387000828809689fd9c001a0802b4b023b58800c0800095080029305fa5100b80801aad18d020801a048ae40012bc2738002e5978f4007e0800071080008b25fcb10036afbd5c002c03d5bc00c008002650fb98c8028180000b0800047bceb0d00f208000970d475880c4dabd10006e0905fad00001c807e08038ff009fe8807613c6ec00143509d40048043ce4009a08003130993c08236c5cc8c01e4080062f0406a480c80800815225cbc80720da6c8015a080070900f96c802ab40e1000440350f800ae0cf484001c080049d00ee5c80c0080735b00267c806208028df0a22b0801e080089f004204804608025f905eb788050b99308000c0802ea5008770801e08000d308004c103920d005a2db3c0006c080002f0dfd18800c100c90005a7fab3c00942154e4000c,
  0x804643002fc4802003d37c00240800eef00503c8016162cd8000c080001719e000809e036374001208006ad00e920801e0824c2b000334809604a03800480801f9107ae28804c6bd030000e0800a3d0184cc80100843f310001ec8014b920fc001e08015650025f0800a08052db021dd4802023576c00360d1db0000a0800151d366a480380286f400720b10880042080e6810056a4812008000890420dc805a10d0f0067805f9e0001e1d272400760802fab013338800211134400be3190c80014082c8450000d0804c08314e100007880023223ac003408005fb1e9abc803c081f22900053480440813f1900020c80160801931010aa08036081500b000144803e3b4fe8000a08001990112ec808651da98000a08035ef01f4c480389e4db4000401bbdc003c0805f27003c84804214b95000300800373006150801e1612a4002c19f0c40288,
  0x8779e9000054800c090e60b00002480ba08004b100e178805417dd500018050f4000560800b990041848076080026b0c7cc8806c145d70005016b9d0000c0801a35000d18804c080016f07db80805c080059947d17880041914c0003008008291f1e2080420812ea700035480d40803c0100157c8670080352d0086dc804203acb0000808000fb0423408024095bb8009a05d75c00125e5060009e0ea9bc005e08008bd79a53880aa08046c9001ba4801010cb0c00240800455004dc4802c1690ac002a0303400036080032900f2b4801808851f3000044804004908c00a208004930bb6e0803608123d90017048056085cbbd00024883b208179e10000b4851e08000a31524f8808206a7ac000e085948002208003fd18795c800ec863f8002411c0200028083c8d5000330806e029254005a08004275f6200800608a474900007c802208002c50050708018984a80005a,
  0x82fd43000608801008000490800101089dd901680238f8011c0802f0907ad10800a0801cf9000984803007aea40012080931100028881140a8d50000e08004d54b6df480420748f003ba30673c01720800a7b041a488024058650001e9b4a4400a81c725c00420da9a00050080038b08007e1004cc1002820b8f000b616f0940030080a70f000194801801df8c0076083cb3f000078800c049ef0001208003b901566c8008080059506469c8022080132d00c10880146229300064080079f09151880f80804e8b0020f8812627355c028608000b3061bc080200dea0003900800f950012e0821a0810061002f7c8066889ce000120800713013464801a5def48000a09906c0020080076d1c64d4800c0970a7d00001c80522d10980078080ac8b0005888024ce0040001408003f100f938805e08003e504386c8054041a2400c2026170002e080095500abb48018,
  0x80022d060f90800c0800305083cb880ce081057f003af480180800ffb00b69c800608006df107060801608000b508b7f4802c0814ce700025480580bd0b40002085b67f00012880240801feb00da20801c08000ef01870880860802fb3008434804e0724c0010cc10428006e189d34007208588fd0000f880280800727497f58803e03a88c006c7ce9ac00480632840118080a3fd0063fc8030d87074008408061c700813c80420802da9019b18804808180a90000a8809221dd8c004608013570013c8800667632c00744831f400720dfd80006c080749b00b4e880489861b80216136f040268080029301752c81320e34180050080acaf009448808a8ac1240064d7ae64001a05e23800d81a9bb8000a0800dd5002ea4802a0800eb1004350818e0622b40036a8ea28002808002e301a358801411d6b0004e74384c0012080fb17000eb0800c,
  0x8445a9000074802808045c7002244807a0807e7300ab6880669e161c013e0800b2d007fd0803001c51000d82b5280003091c9a0001608013bb01b5c4805a080386f0006c0801a18d10c00ac08018b300e634802608037f100ed58807c13af700030080ad45009030800c6a2f7800380c9bf8000a0800251080038b0120fd00120800b5d23cbb080180a36e00024081342900019880200800565004358816666cef4055a0801afb002848802e0cd9bc006e08373eb0005e0803a09701400062e8960000616811400060a606800121187c4005601b0c8006a07103400c60c1158000208203770002bc801828ad6400b8483b1c002a0800751009f60800c080230b0ee668805c0800d0f016bb080400bb23000321d3f8c0084496aec0054085f84f00002c80466ed030000e087eccd00005c80729c6cd000c008003352a37f083d0,
  0xc89e68009c080016705ded0802a10000ef27ae6c80600800a570467f4810e082d73300012084e80e66b000100808bbb0020d08002080430f0193cc801008008230049bc8054097da1500000c804e080007f080033b01fab9001e08000b5311c1c802620b280004008005a7020a008048080701f006030801808001bb0809408020080016f080051b009b01000c0801877050ae8800a176f1c001a146a20003680855c001642dae8002c09768bb000010813c0e5f980212080413f000a4c8178081047b002634812608021850147d8802c11f4800006080149f00199c804215e69000280800b89013ce08032abf6940076023610002c08380ad00018880d008002dd01cdb8802a080061f1583dc8002080018d542300801c01b078001413f460000c198e780006050b54000a081bfb9001ba880f25088d400d808496c30000f4833a080057705cd6080f88f1ef0016634c77c000e0801f0f0077088036,
  0x80050900a91081c008050a1029a30809208000d304cf94800a081a63900127880140801357042bb08030090822d000010806a03c09c000e01aec0000c0816475000128801c083e4d70001b0803008048310031b080020801ab904078c801e01e11000420800233080038f01726d0066080eadf00028080be080092b0125ac802013d794005a08030cb000c508016080010d017e2c80620807bef000260805a09af0400640800f4340ca1c80f2080002b0800061285bc1007e043ae4020a0805d05028cf084e4502bd8003224221c0078080ecd70012ec8004080001f4b8e8c801819cadc008a52e888001e0800029217c448026071b40000a08001af080030500c9b50006083166700006080141b936800783f35c8003a47ee0c001e6c39d8000808008c3015838811a08006fbb1dda481b6080730d000208801e7662f400b803018c0018044244000c0803983065694801208003370048f0801419c0180010,
  0x8024d70561a883ce19b5d400227dba5800500801169013ec8803ccf457000400801319001410808c0817333000098800a6ef034009830cfd4013c0804be900f99c80664d72d0007e0338f400d4082a845000ab480b8080009511cd5480260800c5b35c450801e08089390097ac804c080145902cdb480a20215e8003e0802a89001624800a0803a6d00670880c0081a6c90001c8818eb16c5c01200800aa90035fc82b208025730648e8801c080033d00501080720804f6d009edc807e080013d02ca3080c20529940048adef4c00100842f6b00003c800202ed68002e085014004808022e111ff94800e55e7f0002408000bf08006df0212c9003c08030a903d9f0801c0800347080062b004ae90018080a64b0003188032081313b0006ac80a80803ae504004c80a028ac94000c080ce7d00156c823613a17001e40807a15013b488038080312d068b188042080391d00086c8076080091d00523880e42268c002a8,
  0x8005650050a0805a0800fb31639748018080425304d16c800603c2d000140ce01800ae037a24001e08000490a925080a808003d11dde60801c0796f80036080089f0280a4800e08ae937000020800c035368003476e720000c0cd5a800140800ec300ca60801e0806cf500082c819008005e7079c2c8086080546b0004b8803408008a5313530805c0805617000458806cb592800004080648d000d68802408016070011d082e49796180052080010d060c6c805a178110024c080046900fd98826408021410019b080260809eb30001cc803631203800542bdc500016040e0c0044dbc5e4005208001b7017fe88026187afc002a080035508005290064790012028bc400ae0a0f4350000088060025c48005e08006f720ab94807a917a3800c4080024106612080120814ccf001014808c08005ad24a68480f099f68c00100a51e9f00000c81da05ad50004a501394012a,
  0x80438d00076c8012080003d08000c1cc2de1001e082bc750002a480241091ec00180800bcb001534802a47aec80118069ca8000ed7be5c00308d4e7c00580801c19032fdc808a0819fab0000a882dc236e5004ec0831319000168800c081e0b30008408044080089f01056880342cde7000080800065080055d07e2c100160805d470124ec800c3628d400c608034c90021f080140802a5f04a7588024080007f089780802808004810390f080321c32ec00360800301080038b00cc21000a083ec450000cc8044ccb3d40048080010f0226248060080688701dcec8006080486d0015f880a628dafc002a044dd800f00800b110078488132035cac000e09a1f8006490fd20002a04f53c004408196bb00112c800608005c90358a880222641bc006208003050f505080040816a51001128800808006cdd595788030080399b0269a8802a0820ed3001024806603440802f209528c0374081b7ed0009dc8076,
  0x39cad4004a9321880006b5d684000a18ef28004a0b96df3000004801008786bb0000e480322f473000760d8f840002024340000a1cd5bc008608022f7001c60803668075c019809590c014208000958b5180817c080e90300017880a0082171b0002b880d4082dc4f0000e082e20800a670602e4806a01e8880068082255f0000e8817408043b5007e508010023730003608002a500a2cc804208002bd6f0cc08012080d0690011dc800c080112d002b5c80120801d3f07f860803c03b928001808011591b21a8801a26eb7c006a53e1100024193ea8004a025c34000a044640004401ff280042060ed400840801d6302425c80120b6798018008006f10431388168080080f0143d882f801c4e800b408594170002a0806008012c10fd9e080922385f40054a487a400705437ec00d208008dd001d1080cc034818001a,
  0xf06a0002408002c5009bf88070081fea9000348800c0c1fe0003008017090855c0801e08140210005dc80327a1b60001e3930dc00280800061080007103186d008a02280000e008008e11eb9c084c00b94c0004a0800ed5000fa4808208008c304627881640800e5900112080067321cc000a08006c5020f40801a08005170a3034805a08514970002a8801c0898e9d000060800c028cf8001419226000160839b2d00024c809808144950023cc81aa08057a1010e50806c0800e4b00b948802e01fb0c002c0803f670453f4801608000f1013128801e0802af1001644800c4e930c00480800239080038b01251d003c0800b1b29541c805a08006cd006eb882a6080033756bc2c80560800419076130802e079c740054a58b5c0006080017b02c9a080b004ba0002440800a1f025d28800c08010f11b8d6080989caa5000ee080011b0800593025dad012008000974e168c8036080993100e4a8803215341c002408ec0e30000148040,
  0x1aa9800102844a800380801237085778805408031a903dde080300800059080035507fc410060081b67d000b80803408000d303b9e8804408082d5001670805e086ec0b00015c81020672f000720c67ec004416546c004809ba95500001c80ba080081502a7608256248dcc0408080034701c2b4806c080036d0800373004d7d006e094270002208010bb007eb4812c0800d2d020e8c801a08014330c32e0801008003f502130080121aa11400260818b29000cd0801804cde000300800551a8c800801008002590130e0801a085084b00010c8042516b9800f408002410540c080260c4a9b5000004801e080266901c4488064080006d0f2310802011243002b208001a50f9fbc82a608011fb002b008138080f50b0003b0801c0800095030f78807e0802479000a5c803e0801de1019be08046080f8cb00146480980800133080023900c6bd003a08043c7000a5080668625b400120db9c000c0080042d004140810408001077d8c488100080060d008268802c,
  0x1a910004e025bfc00ae087fd8004a01f184002e03edd800680c27c800b86c01c8006208002f91204e4802a08000df0892f0802e05af8404e608002770a9de880e408007c3016800803202595400841baedc00345531f4004a2252c8000402c25000200823ffb000110804008000b301d310800e0818d5700011c804e089f0df0000288012080b3770080b4802a0800959064d20802a93f0d4001208000e5080010f2cff390058080349100b3588050082ad800b40953557000010800a08002ab144dd480ae08010a3044100807413d7c8005409cd26f000010807007a7f0004208004c100e48481580800f3119234c830008006d944c14485620d9698000208047dd00115480520757500072080bb27000684803e3c3610002808001c148fe40803243196c000c04a6a4004608017ff0e43a8801a1df57c0082080018d060c0080060895cc50000e4800e,
  0x8002ef099038801208149990017b480be0952cc9000018803c08003d103cc90800c088e480068080011500d8f8800612b53c0040053de400ce0804513002920818c08007ed005bb880e80809a4f000b5880200806b870166d8800a0800c9104a97c801a08bd300016080050b0d8c6c80600a7004000c08077c500120c800208007f706ad9880580ae2b8003008004c1006f48800c035700001222b5f40096166710000620b3140072080042500c3c080de06084c004a080088376e590800a080024b050acc804e0896f610000c08014c8c75800100803a150082f8819401cf90035a083a5e900024480540af4a400580801fe1006bdc802a0800607002f10804a080462700190c8010081bd25000174802408006552b8b1c80080802c690160fc8052080022d08005810099c1006c56e998002008000bf08003d102c30900040c6720004e01e00c003032517c006c38e3a4019408001c9016d6c80fa,
  0x51ad400b0080566b0006d4807806128c0084080c7630036c4800a0802ba9000f0080480cac50000208006652a0ac4804608004bd00342080440b1a1800340800655b2c590800e0808951000c5c8028080c0470038648048107a0c00660801e710cac988014019700005801f950000208000b313282c8082786708003c262a70008c02d63802a4809eb00266080966500084481d2080ed11000c0080fe42f0dc008a01fc70005e25fc2c000e0845bcb0000b880220808411006a8c801a4f3720006408006651c4fe8805a080014b08001cf126a5d00e6080138b015688803c0800dd501832080280800409080047f004c5100de0562d4002a6cfd80001a03dd840004080043f0441fc803e10881800100816bb9000d98802a49629c0032173c50004e0800443124d1480040236dc006c080061707b99c80024bbe3000e208010f1028014824e0802e370156d08324,
  0x803df000240d504800121f7cac002a0800443079b308014329858004608025d90768cc8036200c70001e080049d00ba84804a08011d7002aa080160800923005a3c80124156b000320ee4cc002808038a7041cc480725475a8003025a058001e4a8bfc001208004eb463008802401c6500008142fa00060080c10100076080827e584400ae080686b0004808440080006108002dd076c0100be080041b1ca64c82dc080003d05bd04802a144b88009c080059f0218408018080139f0e8d70803c0812811000588801e67ff8c00061464f0002607c8f4000a12a170000e080048b2472f480c008013d50116448024042dc4005408014d50114748030080f0670011ec80060800dd30d8b48801e0542e4012c031b5c001e08562df0000388054080e4af000380808a6dc07c043c0801b6b00149480f6051f1800bc60b4700064093cf8500001880ae,
  0x8b484012c03d0f400120545f00010,
]

theorem S0 : RSFrame.seg 52065498000000 52065498997754 0x410400000110500114000114100000414410014410104104000000110004010004104000504414410415551504515445555554545555451515451555555555555551545555555555555554555555515551555455455515551555555555555555555555455551551555455555555555555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065497991808 0x0 D0 7648 = true := by decide +kernel

theorem F : RSFrame.finOK 52065498000000 52065499000000 52065498997754 0x410400000110500114000114100000414410014410104104000000110004010004104000504414410415551504515445555554545555451515451555555555555551545555555555555554555555515551555455455515551555555555555555555555455551551555455555555555555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065498 * 1000000 ≤ n → n < 52065499 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065498000000 52065497991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065498 <= b) (hhi : b < 52065499) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065498 52065499 RSData.cov b hb hlo hhi
