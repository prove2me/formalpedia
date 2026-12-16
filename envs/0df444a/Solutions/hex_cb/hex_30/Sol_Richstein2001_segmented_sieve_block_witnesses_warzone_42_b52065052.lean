-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065052
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:02.40061+00:00
-- url     : https://prove2.me/submissions/242009c6-0d20-49fb-8b34-c587786410cd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065052. Every even n in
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
  0x589d14004e080098522eb80801602c13c00260800b935b668880600801a1100114880220800853005f4c803c48456c0056080753b003b208010025bc0003c08002a5080049301a389000c0fe55000440849843000118801e08072c700b2ac815424471c00302d6a8c0006080110b039a98802c2dd300002a0a18ce7000014891208767e7000178800a118bb4003c0d3b24002408012470026048006080065b0a864880300743b8000208014e3003ed480720804dc9003aa080100ad4c0001e36b7b40014080098f505a2480122b6ca800468a63fc001e080728f001050806008006a32cdb10800c083963d000168800c080a379003000804e606e04000e3db2a8004e1b94240016080032901038080320815ae70003648064099a30300000c800808041bd009134802a080684b0008f080180785c00034080f079002238800c08038e10039c080960804e2b00132c80f208aef0159c,
  0x13a42400063276a80014089e47d000020801807d470000c0855d6300005880780807079002128801e080067900644c8046080009dce4c60802604b73400060800287291ea880600801433022d988022a164e4004244790000129c674400f608000df080013703bf7100fc080b015002aa883aa0981ec04120800c41075a80803c080064d230f288018b84418001a07a22400767327c8003201eb0c0054085cc1b0000d480300804f3f0013c4800a0710e8000c08075b900042080aaa92a1c00520f19680026080754d01222c801c080156b003ffc800c0802b990427bc8008156d3c001c08000ad0736ec805cabf914002220914800740a83e0003a08014593016d4828a0c4ef80336080d685005c6c808205bc98008408037a3004aa0802a08000ad5b29b48074496a7400280800aed054024808a21c840009c080026b0653b881d6080149f000af48060,
  0x3b18400360800fd30035d08056080042500730480400800a850406bc862a080006704fdd080208fc7700006140354006408002bd1004c4802c080061f004a14801c08a05610000b480260801229057be0802426b468009c08004630b8f6080d20d000c0022029118015e080031d00b854805e080002f04bcc08020100006503ae80800a080024b01746c8054080003d0729e4801a0bf3b00070055fb000201b41f00042c72734002817855400200804cf100d67c8006b9617000284adc00000c0804135001c9880123f6774005008348170007248060080bbdb0072148064b3afe400180876885000024803e08016e5003d90800c084638033c080013717156083fc08004bd5d0688800a03e4cc0072080359b076b30800e080007f080010d023e55000c080aaef000974803c0801915015554800a0802a5f06789080480801d711a2da08030081d2430003c080660804639003ccc809e08001c9080020b0091790052,
  0xb0af0003ca6a4d801dc080078b1523e0805a708ba4001208028d901365880f00802b4b0019b880525609dc00b6033d2800be02d2f400de09f2a0001e0ae03c0008080849500289c804e080008901ec08806608030a3003be4803a05e5d800da5b3f340084080221b0157ac808e1fa760002604cf7c017206603000a208004eb065c1c802624392000280800949008f70802608003b31211248042080f233000100801c080166f0019388026033e14000c0801f49047f0c800a0800397004d7080380800abd1ce9a08018080110b002b9080849a641805680808d79004f68808408002691f3830804a134a94004e08000a707bce0801e0801c5500640c800c04213c008808013f3003624808c0807cdb00cae4826e03376800c8080051717ee28801005a13800242cbcb0001a0804d950002e480161562d0003808000710a6880802803cab0005a,
  0x816ed90025488046100b3c003808016c3001d0c80580800097029484809e073d2000163c8244002a080040f003ea0804e08000d316ba74807408014711df6ec80220800f4f00433880260800107195f8c8046080015b771780801408007e1070aa8800c0800d0303d840802e080071300282c802a0800f5b0ac53082420800c9517b5448466080064d0f45c08012035b440104080800300197c80a60801aad00b95880360800d8b0013448008080455502b69c8040080425b01670480304bad040042162558007e0800fd90062c48012056448003e49417c000608008697a684080720800c5b011fcc80420800287007dc8800c0800cb3726ec080481327f00030080010d0213b0800c0800f43001f58814a0b083400d608014b100ca688158057bc801485f7dc80116035c74011e1225b000181fc620007408076b5003b7880604e2f78009a1398e400065007a8004a0800641013534800a,
  0x80268f0bcb1480bc08004a900bcfc8016080ea85003fa8808c080b6db00077080f00b69b002a4067a28011c0803745060eb084b6080040708004e100cbed010e09e768000408008dd007140800c08000890c89e8802403b6a0004aaa82c4000a069d08001e0800cb90213e4803c5702f4002408002ab006b1c8014100694000a0800047520800802c0805dd70008c88040b15658000e080152900aed480580fb52c000e3bb9c0003c04e128001c438150002a080da15002f64809c080122b021354805a0f2df0004ad22624001e0800377267b8080a0b5e9c003ec4a0af80006080aa7100266c83b20ae498000c0800a8b280ce08006080a175007be4802406a494005405115c001e3e692800e00806f8002a0326b400be08018eb0dec188056080169f001f7c809a3709c8003808002650f020880720806b9300079c80a0064fbc000e,
  0x80008b080014b4df4c1005c0838d3100027880242757400028080015d05e0b0801210c95c001e080132700b070801808003a906cc60808008023ad04d8a0800a01d40c00024042a8007008043070050b8800608082df000e4c80900a7855700000c802408001fd33f3248054080069d08007cf0029350018019dc4001e2b362000540805fe70012a880200810d89000518809018ba5800780802bcd048388800c0293b000040822a05000c1880c808007790029388054502250022c08006410ce5388114080004308001cf0f69f103c08b317000720801345006534820ccb899c00160800cf7056658800c080362301af10805008003b3039590800c08032990005f8800a0803761009dd4800603496800260d8184007008016690f2cc48026933b00000608015cd00361c8060080008308000972f470d000c129074004c0801c4f009d8c801a0801b3b019630801815f7a0001808005c9005530803a81c054003c81c2ac000c,
  0x8798d1000174810e080017b0140d0807e02c82c024009608f700000c801e336a380074080004711c470803014c690000a7602840074aaa04c0024250c9c00126ad6f800040805ca70004e0801e0fd224003208000b5078880801205bbbc00167949700024080280700d068802008059750002a880a201c9c4026810251c00f03ca59c01500e6dcc01765a486800780819f270003f8809c081167d000400815c080567500d028800a0655d4001a033b0000060800199080045d017c55001c2f427c000808001f305585c8022099a38005a5b5ef4003208047cb000c10801008000c5a557308030954f9000061d0e740006020aa8000c080ace7001260803e11738c00ea08000bf0c5bf080780804255000e20849e0db074003a080cf790070b08488080526d004ea08004a95d38002a08002ab6040ec80446414ac00be,
  0x808351003a38800608009550025a480140804d0500088c80420580c0003002fe60000c08005c90bfc48807c053d300062080254f0e2034800c08007b5004edc809612f6680058029cb8006c0800083113dc0800e0bb8740042080543b01d560805e0802f29000a74827232f50003ba0802405086714802208009850fe7a8800c0f22b0003008008bf00549080184b62a0003282838c001250e498008a041ffc006408176390028bc81b0080064734eedc800c0806db7000f6c8092420920000a080bee5001ecc80201a0fcc0066c0cc80003410f4b8000e06c2bc00360801f970039b0801e13a674007e030c680004080296f0014d0801ea7f034001e0527b800141498900060397db00070080a83b00195080fe080947b000854805e08007c9017a78829a638c6402060b157800e40800083123e50803005df100022,
  0x8007eb00924081340a93da7000008800a05fd9c0036080dc3f0001c8804808ed527000018800605cc4c004e0803ec3001620803e081fcd500033480340807a2d015834805a0976765000018802602272c05c2055b4800900807f15001f98803e03abec000a59d918004831f068000208087bb00e76480103bb35c0018080121f20d78c80c207036000220800551108a44805608009251cf790811203860400120801d7b06be68805006bcd800dc0474f0005c080063d0c92688034914070000e0804be901826c8036080040f00de3880483966f8001e385b64001e602c200030080010d39370080e204a7e40138080010d080015100d50d020a08000e901db98832680cf24000a6a73e8002c16780000b4085c3fb00008880e208095b1000324800c696234005c89dd7c000a08001a3028710806604e8ac0108080146f000d14801e02011800f0,
  0x85c85700003c80b608023ef0608f080dc0d9ab80014923ef002b808002593f1b80832e974cc4004409b410900001480041855440012172710002408349370003a8807e7f53e4000601b8a000080804d81013f90800c08015290194d8802a08045e3000ecc805219440000260801cb7000eb4818c025664000c44dcd40252080169f0036a08028056eb00026080014b15a0b480760c334800540837beb000210800e06451c001608002c508002d700ff790020088d191000068801c08003970764d080909b10300006080697100201c804811028c006208005996f3f10853409dc5800240801b250433c0802208034130025ec808a02fc8800120801c8d1a4f0c801ec71a18003c0362700050a5dc9000a632478c001808026dd0036cc8002080098500433080580804c0d010440800c300000375ef68c0620800fa30ae50c80187ed60c002808013eb00273c8012,
  0x48e6d0000808032c903cce0807c081ab4f00058880440fc620002a0a075c002808084a900e79c804e04236000140805639000f288012080ecdd001a0c800c095e0c00223e1ac800c286aa54000a100001787bb20816a7f3dd40004087ffc006008001250800223013fed001808005db149724803c08000e9055e848068080296f0243d4814a080143b06d3288156ac7254009608001b10721a080044a8ed800380811ef3001c48800c09a2500106084ea7b00005480a808080e7000ad4802008025f700355482c40800dff1c309c8030080037727520480460803f6500a50080180802ff509dbf0803002ee90016a08000e508002a50a578500dc08005ad00f714804a080276b002b308046083632f00006c801e080003d0800101079309000c081eb510000f0806c0801a51004a28801a1be114005a0800b57001a3080be0800481014ea4800e08097370004588064636570000c0788e80090081ef29000df8803608001af01317c8138,
  0x80078b07f60c80160e0688005c080006b0a9250801e28d84c00300cba4c004c084d32100006c8050080042509490c80ae36b7a0005a2286f4001c41481c000c4129bc0026156ad000300924de900001080a0089cf5300009080d4261cb8001c0807a9f003f30806e4b030400c408000e305f3dc8056297980014a08002810d3784822603eee000bcb37118045c08012fd000e308004038358002402ece0000808128150024d08028080052700e94080200800151049b80800a0970ecf00000c8006024360007205c49c00b4075984001a242de0000c08000ef017348805207d6dc00420800c5f01b4e0808a0801e170190bc803808ce64009408013f904971c805608002d700d85881a80800151046b78855a0813d0b000b24821419d85c004266cd080048080047f02cfe880140821b390002e0800a13709400240813c21001d1c802a,
  0x8005b31f5ba880a21134d4000a08005bf003c60801a08109750001c480c43079bc013a08019cf017c908160080047f0235508008084a9590000e0802a17535400483e1f7c002837cc4400f27f617804b495796000320812701000464804c080399b00216c80260802afb004be8802802cc8800c609e034008c083dce700008c802a080a1c5001f10801e08023030014bc8010c3621c003808022bd0f2b1c804e0887d21000098805208071c900321c80961210c80114030570005c0584980016026f94002405760c002c08011ef179cd4818408004c70acfd480240d78a400d4080064701e154803008337a900005c825c3347f403b40801a4d009f9c800e08021c10724b8800408001619a19d08050080458f001c90803c08002cf19a248802e54c4740024034a1c000802fac40006080239506e9f882bc4aac0000c608005150ca98c8038d0c97c0048,
  0x3b8150007e08000c1080075701fd25000a140dc00014080303b00066880460813d9b0003fc8002080a74d00bf3880e808002950148f8809c0801723016f80800e0815f43002cbc801e0bbbb8004608379190001ec805408006cd07cd3480480805a01000474800810000e917ee4c80d2bb49b0016e57da74022c0ea114024c908c6400ce0808cc50002c8803c0802d710007908004030708007a3a280c004608278bf000168802008008272ab4e8803a08000df01b8dc8126208b48006e04751c0036087fda1000100800c0cc4e800960803eef002fbc805a29e7f8001e080238f0cfc748030547f84002808003d7023c3480240814e7300122480e4c7b17405580802fe7041a3c80020802d4d066478802a080b0870077fc802e08006a11d82d8806c0806695006cf0801a0802b3100055480240db2cc005208b876f00003080020800d03013834800408008f91f026c805002429c005a08004190ae910800c,
  0x5bee5400fa0836cad0001b080fe110aa4000619f378000c08024d70007d0803408006170029588002080163d01513c80280815bb100039c80c826575c00e208000490718e0810e0857abd0000b4828e0808021002598832a10f494007e080434f0068888044080300d025150802808000250800065111001001805e71000080802267034e40806c08006d900db6880220801faf0342548044082a88d000154800c10db7c00120805c2f0132e0804008001850817208042080040fa39314801406ece40058cf73d400b00800a7f0022e4802e082494d00016880504010c8001814b138000608012df006be4802a08031ed01cc48802406ecf0003c18cb78001808012bf00894880f608039a1007bdc84240801f39000984800208000895e7d1080360801e950009f48036080821f0010e8808408420730000508040511110000808022ed028b8080165944ec005a080011908002410ce0a100ec20285800cc0a40eb300001080f0,
  0x309680010025b480030b4da58003208049ab002054803c02e1d4005e08008bf02d7e08060293460000c080004708005bf06fb590036c3125400060822ce70000f0803c23ea88004e03eebc001e2a3c0000060801b5902850c804a08003b300656080b808197bf0007b08084045f480024033ea000140803119077768800a0800fad1577dc802a5dd0b0002632ec54010e0800b65260908834c0f50d0009601c974004a080187d189ad0800a08128e30020648032027b08005a08039bf001dbc800a080015b07e1b0805403163800560805a1300befc8016080035b0a0f508426080959f002e1480240422040018080922f001a948038019ff4007008003b90077c4802a605bc800aa0817ba30008248096081e8a5001318802a080040f021efc8022043950007e0802e01000abc80da039b6000c6080073701a6bc805e4b38e8002613aa5c0024,
  0x5c22c00442de0cc0048071a74002435328400c09eac4400700e7bf40104109c6400880805b4b0003fc802008019b500d72481600e7174000e0dffa0009008263ff0005c0808208016af0d556480ba080c9af001458800c0800503097b30803201e1f4045a034368022408354af000250801c0c94c8000808238fd000088805408055510003a0801008000e901b9c0802a0801445001464804e0800097024e7080200800be12521f08022080059500e70c8054b68344005461f86c00120816223000e8880080800b9901485880100800dc92c9e3880445bbc20002a2f5e1400283762cc0072080063d0046388020b69428007808001670761d880040800bb70233a0805608f2d61000014805e22bcd800bcbe678002a61000025155dec81805bdda400f01070ec044a08003710056c08016080067f0541ec805a0801c8d0020a0800608025cd078bf4800e,
  0x80c1e700047080ac08009a3079f08801408673f10001d08076080ee190001ec808c4c3cac007085aff400120801b4f002c58807e78c0b4000e080127301abf080120a8a34005ab7cfc8007c400b6000123e661c007e0800a2101c380800c08007ed002e688054088ec000c208007730026ec819e0800101074800815602df74002ecbd5b8006c0355e0000624addc001e08002a5005d18801a02128c00049dcdac00180805a9500dfbc80420800cb30023e8801208001d302889c800801f0cc003c024784008293019800f0083b7bb0001688122dbc9dc00ac08022030012cc834e0802a9700e160806e0808d0d00063480420800347087ac080420806bbf00427c809a0785e800c608008150064a48078431de400380c9a940036051fb0000a0802965000f9c806208001bb56e8e8809a0800397005cf4809008001611ba14c80d40800ef9000f648004,
  0x80026b00712080be08002393fc83483500800b9b00484c802a3c0730000a080139301aff480260217900004033ac8004801b7f8001ac06ee4001c0804d510268448042081e4db0001988062080139d00128c81061bdc9800120855c370001ec806c080599f01d2a480360808d5f00261080ae08000df08000fb0a0525000e02f49800342589f0003c537be80032080057701e07c801021d55400da08000e50800313010ac1007e0830e650000ec818a080266f05adb08048080187120f760802a080031d00c7d4808c0d9444004219961000be93483c002c0800d130123d480128289080076290bec003c191ed40018080d8a10008f4809e08003010098f8817a2721dc02220800fb55d7030804c651fa8002c080006502eb4080c40800f950016f880262235f4001002676c026618b20001aa0996ac001004266c0002103478001c08016db0d2a508020,
  0x4d1d9400d2041138003c0802063014e40806c0800fa14646788078091618007205edb400420841bc9000410801e087e9c06a80800463005a74801cccd20c001e0bba70001e67d82c009608019c7114e588014081d365000200800a0e9e2c00080800c89352d8480220804c990033a8807e0750e4000c0800fb50ea96c801208007d316d460800c09c1d8900001880124dc04c000808001af080024103c61d003c231dcc0088082f10d0000fc8072080f595000138803c6a7af00140197dd0002a19fa14002a20ff980052080a93900a52480da0bcb90000a08002ef02436c802a08003fb032178800e08003d10130f4800a080986b00e898807e2e0cbc00aa0800b29001598827c019730003a0811da1000264800e023bc0004604bf84000c0623ac000e90fe8000040333a80066494034009603fa8002840800c612724b8800c,
  0x803fad016128805c08080e700fdf08028080014b24b10080380808dd900131080a8020cc000460801eef003984802c083b9350000ec8060080156518d18c80d6080e7610001508014080cb87000bc88046031e3c00922cb288003c0814cf50002608054080247d051998801e080095f002a74819c084fcd500011481d617651800a63cdfd400800410d4000c0805441002f4480340804b4901dd9c80200819e77000494804254d14801ea0816c99001e3c82e8db8f7c009608073f3015c188056080052f9af54c801e08002f5215e308054102698002208019ed008814800e08020e7050338807e02eb6400d608155dd0008a08032080844f0035e480060816f9d000790801808000d3257840806a08000a708001c91cf4ad001803702c00320cb0f80070197838003808064a30003e880340800bf5031b608002080bf7b00a574801e031760000608032cf0043e480040ad45400a86a193400060800d0f034110804a,
  0x75ca00040080055d0049e08002c3e76400100800709336a44801e08002598c2f80800e0803e23001b8c803a080303b016f5080383bff8000a2a083a40028b902bc002c7d01ec0028080260b001074804e08044a1005688800c5448f000140802fd1074ee880120800779003074803a08011270cdf50804a04c90c03f6080154103781083f4797b38027608011a100918c80200802195001444800c022d3c0054094aa400100825d350009fc8008510a940030080224f0006f480040800a9f0080948018032ae4003c0800329535bfc8020080b8c700445c805208092bf00aa88800c08006d30c54c0801408115b100180880880802a73034008804e0849ff1000144814632a620006a34e84c00f805a3dc000608003770520708030040630009406ed4805ee080856d00b36481e2026ae800160831edf000354800c039d2c00060bc3b800080800d693651088040,
  0x79b60000808ef68d000050801608006d300a3bc805a065df0001a0802cb3036004804c035364004a0806c19004bb0802ea761b400180324e4005a080ad5f0009f0800c0800b57012048804e09cea1300000c803e55b2200016080152534b56480a20ecd9000447f31f8000a080020bb9028c8030362d2402a60802b33006b88825401afc000c408028210b77c881ce16d1e4006e08005cb0093408078069010004c2bef18005009a118002a1b42ac00340808ec0024905b4401289cbbf40054887134000c081db5700017c803011c57c0048080201d0036c4800c080007f063b0c806a08054d1000948801a08001f301528c800407686c000611fca0001e080003b0800061aaa445002606ed88017e08001257b59c48018044e7406629f180800e4468b60001203edec007008001190104dc808409aa69500000c801a,
  0x803be3000510801a081136b00068c800a0667f8001e0802e3f014184801208080bd00dc68800608001fd080048b00d55500380801b650359fc80f003867405320801ff3007188801808000e50b0118804212a04400081f3a8c002e0800ceb0d7fe880aa081eb7d0002d48052080074f004a1080180821a00044509518003a0800acf021f0c804a0801357012bf080224f154400c0022074000e0802bfd006f10807c60cdc8002c0802ba50009e08024080149937baa8801e036944005402408c00460802beb00a458800c1e8a90003c08e85c5000018804408023f90013908142c50874034401fff402be08140dd000ea8813e01ec940156028420000c0800d210a54e8802e0812aaf0005dc8018080019903167480560841a89000050801608011a709509480780803d33000cfc8078080017b080064900cccd001e0f14b8001a080376100899c80166faab8006c08026270007b0800c0800f43357618800c,
  0x51b1d8000e18f74c00543648ec001ca4f6dc00727f06f8004a1f559c009c080257300b90c801c080185500147c802a080020903b0a0833e08761c00044b545400360802fe700489081e203dec401c808826610000dc8052091892d0000188050080098f0dda088016080f48b000b9480960886a730000c0802c08037490004b8804c0b9490002408006d34576f881ec080014b0219f080240900180068080973300e548804c080016f047e80800619c0ec0018082494001457643400d603f450009205f1ac003c149ddc00421d4230041408150a30000b8819e2c99b400d8080214f00725c800a098988000605c8bc0006080017f00eb50805a0800d3d819f0c80144094bc007201b310004008000830ade5081fa0800b652fbc2480286b9a9c000e08c17000a208077b3003cdc809a917b08003608116450006fc801e,
  0x80bb5b00042c807e01ef3004c408003135a351881420f506400120c8b80007408006ad0a6258801c0430e00026083952700062c80365e16c8006c0a2a70002408006a307fa988010080078b03a6c880060817585000c6c80d402bd6c003a3b844000720802d3b02a9e4805608007510070d0803c0823ecf0008488034080a97f00963082720957ac0018080526d003ae4810e0b16e001a4080fc73004838802a08006fd1944a480780800a8502d2b48148080033d0071f4802a082dc8b00009080120db59400081cf19c00700806c3500786c8012080bc6f0080e880aa78b5cc003408dedc700002481321437d801b2080017b0242ec800608018f500eac880181600d800160800cc753bc74803c08023a701ff8c80060d35180014071de00082080006d08005d50320dd00260800cf1010150855c0802e070005288030080678500df088098097a1af00002880480206f8004209da84002e,
  0x8003551963f480420716d80012080205f0cfbe4802a0558700096080b39b000d34801c080227302220c80360391800048056cd0000e50015c0174080019106719c81bc1180ac01120800fa70018f081b2080b22d0001dc805202d4c800cc03cb1000060800b930033248008080030500a50480c408003a104784480f2067c7801e48000a000062d2364003208004c700edd0806c080075500bb78801008012fd00f288802408005112096d080321ca44401061563c0005008006cd0029608082083044300063c80f0080f8d700093c8066080591b000390801a357424000a082a28004a13c10c006c0813b1d00016c802a91553800760803ff101a0948096081855f000810805602697400420801c99092120800a06fb64004a08004a9571f88800a1f995c00146d94b400a208d680100002881380804ce70204e881600203b80032080bce100013c801c,
  0x22d07c00f076f014006c08000a30191f481d013da4c04fc08439d500003c8054080377500f36c80061b7ec00048080ac1b000d508012080184d00b0048012a45a5800180409f8000808001f70be8e8801e01ebcc004003e4b4001a08011d714ae38803a0cf6e4000e8f445800b4332ec0007008004d5002e20802c080c0bb0011c8800a1035b4002c01c30c00240800a6700b774802809eac7300000c804208001df04680080e03e69c000220ab701d00000c851c057a4401fe161868001408023dd000aa0801e0801ad7005a8c8072080009514be80803027b620005a28d384006c08002330133e480540ca28c005e1471b000720801c8101fb0c80480800265029fac800e0a2ce00034080020b0b0568803c080112d001a40800208074390012bc8010088cc9300009c80020b402800548eca3000240800061080014b45cc99007608a28b700006c8038,
  0x802c5702b17c804a0800df3001820800cdc196800124452ac00280b88b4001e0802f090015788048082a9f70002b88042080083f00693c803c1b975c00360e3460000e0542240028081167d00345c80a208000650b847080080243a00588080064900301081e6080149900139c80040809f3b003114807e40fec000360a79dc00260800f4f04b0b88028080009d04933880b40801a6b015870808408014b710495880440800f6b01a5c0803408008f9001a888012349ddc00126fecd0000c08005c901a9888008080361106cd188034023880001208003d7033504801208010c9020ef880a411a8900030080469d000b9080460801273039b3480200812b110031f48012081e3b50000a080041d374800180800293040d28802001ca480046b465f40066080689f000f90800c080b03f0046f8806c08003d11b50a080120804be50005dc809608004cf0a4f10801408192af001748803a08014b1001b248018,
  0xad8f3c00060807f87005a408016080097100a6a4802a2feec00078080017f073e90804856a240006208075d1009ebc80dc2449a40326080033b0b7b688018080042718ee18801e18d70c00520800e2f02c86880da0a87cc003c08054fd00f2ec80061a03f000660801da5005ec480cc0800101080025f021555008a235138006c08040eb000e6081ce64264c000640a7280160080018d113e38800e08017412224fc805e0803e410022e0803208039cd008af4801e080abaf000580804008047cb006c00806044f94000240801297002e38803004d1d8000608042dd04d34c800e6a3cd0004c080028710f9f8804819615800ea08bbe37000054805a2eb9c000bc08003f10d5f68801c1efc3007bc0800503009df880260800f7f012dfc802a080521900f84880840828b8f0001f080060804021004bc4804c0fceac003809d0b6f0000148018058114001008016d90026ac804808004bd097efc8024,
  0x8ef81900002080fa1b468c0114080440b00eb8c8152080035f02e8a0802a02dc44005208011fb002538800c8c925001200855057000210802608001af0427ac803608005cb5a8f388036080d39300395c806a0801fe7017208800824c028002408079690004408016080175d005d84828a0800f9504678080a00297c002a6167364016e08662450000488026380a44004e080013914e150806c081702d000308800608058ff0035a48082080833f005928807e08000710800329049c8d002031a4140016079920001a08045a302b7b480580800047080014b0320ad001a3bbc28000a095cf1f00000c8038080efdb00062c81e00853bbb00008c80c043dd9400ee0818ac7000f78805c2a0d100088024960005608022e50013b480d60800cf7412458821825cd18009c118fa0017206974400fc0fd68c00c01093a4001a08000610f43d080040800fa100259880081d5b88009408002510069f08002,
  0x803cb5011c9880282dda8800606df8a8003c080006b0cb700802a08282050002f48038080016f5b1b04809c080062f41f5fc8204080049d00c224837c08006d9006ef4803c08011390f261c80200801ca3012664802402231c002aa1dad0001e0800dd50074b4803a08002a530a20080180459f000140802d89007e88808a08921c00580ee2b400123489c0000208011e70138bc803a48e088002a0804ffd000ec4803c08162c700012c80680814c6f00011c804c080015b08002a1019e9d03680818abb000ff480160802cef0005e8806e080139304e82480040800a3100c9e4801a989b00009a6f4a1c00200848b404120802e9d093528803e02e954002808002b30599948036045990001a268bd400e208000350a1dd88048086852b0000a88002080b15b00070c800a2a969000382ca920008e020d54003c7ace74000608f280003e07547c006c0805d79003cf48006,
  0xb7c4c003a08000ef027e4080441664f800a0660918006c08000c7026be0804203600c01bc6a676400860ed9e804c208001cd043d14803007512400160803c6b02b7288008080ab05000188800a02f0ac00904a0cc4008408022db00368481164d1c10015a09792c00200800737004664801611dd5000140800805aefb1880420815511000134805408001250800335034235003a48cd080048222468004231032c00200804b49000c44802ad8cb0000e802f79000ba0273e400b4080074f752ed48084080235100588c82a001be64003808419e300049c801608008232be1b0805a189dd40222081fca300022881140800d0100cab0801a0807d77002a1c801e06ad600054080128f003238803c0817cb30014c0804e09b1d4001e08895ed000088801e039884004e1a77f0004808018eb01f480803a08004270724d480aa082dfd10002a88018,
  0x8002ab0108cc80aa0babe001d808039cd01917083c8080016100dba0803c257cd800100801bc5006fd8803687eba402300339bc0034083492100005480501c26dc006a08001f3008ca0800c9ede58004208007450065348002080024b08004eb007a8100c6183f74006401ca4c000e4fdfb000480a8f80002e07a724002c080022304caec802243e70800ea080004904373480120802c35007710800c0810439000df8802acb69640060080155f2f46e4804a08003b9a3c310807208035dd00331c803c081b623000784802212cc9000560376840106080023306448881ee0808e91012274822e080144d006c4082b8119ad0000c14d9f8020a08000a325bbe4801208004a9518380801c2d535800060c032400260674f0000c01d0c8001c083b79d0003608030080035f0288c08012080004708003e5062e8d002a056bf800440800241008e4080040692b80002,
  0x8030a905467880500802a5f0071488016080078d002424801408089950003ec803cd1a67402380800503015d7480c807f4cc00ea080018d35bac8801e029ccc007c0837f03000054806613b52800840c97e0003808000fb036e5080b8100000b08001372baa010014b87bb80052080014b0cec4c801208069710050d08008080051121c5008018020fb0000411e698003c08002c507f4d080a408005f3175568802801c30800740802a25003590802e080d18100036c80080800241080085d00716d001e0800ab5001b6881980800c89001f18846821be18003611df9400060901d47000010800a0a05e7d00000c809c0803e65000c24805a080062f00783080c808118c70003e082b05835c0003c08002830ac368800c08002cf07b9f0800e080f02f00628c80047da80400f8ab7e94001208508f1000068800a18acbc005a0800fd129a990808c604538002e080009d054f84801401d8fc00ba180a600016,
  0x8005570157c8808045e03800e40804ea102c51081e4072318010e08fab7d00005480060a08c0001851b370001e09a339300000c80a8463be400060823eeb000108801408096d1004810809c0806dc100068880100809985004218800c084987f0000608002082600f0000f4800608009d923cad0801e5e289c00de0802ba30005a88160080003d5b2648812c5f46c003000800745013d4080262b3f7c004826b5d4005208000716fd440806208000ad02482c8066155e900036081cb730005bc80180800a97055534808a5c3500004e44c9bc000c1cd914000a0801241379f38800808024cd09a7d8800c0f6b30000c216608000c08000b51466e0804c080021d080039701eac9000e352fcc00221d22180038080051b004048804c08006cd008160803e3a963c003a08000470a7fd080147bac7800180800b890013e8803c808520005a0264ac01ea7f7e0802b8,
  0xaf928001c05937000244519680200085f6990000288028080107b00fbb880260ace4c00240800191080026500a055004008162a3001404807208145bd001440803808ddedb0000108004808ae8006046d26800f60800905004eb4802c061e94009a085cb0000c08009712f38f88038081a4fd000c58810c080008b0f6d5080362305d402f63f527800a008026b300124880840800e2f011b50801a08040bd00809c81120801e250196f8801414c2f000100804d6b03af508068025460001c08dc85900007882280804b1f00b68880083218d80022080625f023ed480082bb1fc006c08992bf00008c801c0803833002ba480c201a02000e40800cb9583388800408345190001b08062080cca30001848088766a64016a5a926803221912bc006c080025906c2dc80027310780034080165506b46080320629fc000a08037c90237d8802cc0bb7000108fdf30003c,
  0x800851141f908054080007f041958801e08014b126ab7c801a1d26a8000c088a7670000408084d001080072080006d080009708ded54004081263b00150c8024082e8400c0080032929e80c80bc0912cdf00002c844e071bb0001e0802c090005dc8050080006b02de74802a080017b26e040803c080109306d568803a081aec0212325370014e080098f191f34814a080023b021f00804e080188f00090c80420800c732cfbe080380800ac1004670803a08001eb07bfb480383b5924000a03c28800141d4470004214dbcc015c080e545000434808a080314300a00082340801997007f88802808118130002e880300800445004b48805c08005a7007f9082763799c400f6080158f08d42880fa080269f000a8c80260807a110036e88022080045d01b7bc8060155814002439f12c00b0083e3c001c7623e4001423e72400160801763001c20806c211a58000208009ad0084bc836008029a701f6cc801e,
  0xcec64001e08fabeb00003080241b3ca8000c080065b0790b0808a57fa44003e055d00002e0831f2b000354800613696800120802069000a448012022470004a4fcf9c01800803a0300c58c802e08058f100eb20805008000c10a71408162080062b1a187482fa09c7e802f20803f8b00125480061fbcd80020080d9eb001ad8803c0801c810026e0801e08010a301535c800c081d1cb00034480040802513077bec8018080e747000b348024080055d0a92fc802a0cc588005c080325d01e9808010a928a0003c08000b508001cd014149001a386b54001c0a5ef1900000c804225d298008408049e1000c3080cc0806689001cc8835c0952fbf00002080720d7d44020a08000e9080020901e4d902340800a85007fc0803a0803fd300bbd480240c438c001e0402d80014077c20001001dd0000300801a231309e0808408000df021618803808001330476a8807808004c704d008800426dcf00060,
  0x8005ab0503a0806c0800d21002f88801e0d392c001e76509000020800e713e9f748010081a69300030c804e08030590029708048080146b00b7c0802c0b1cea100000880f00800871002ea8815a080024119e90c801408003730067fc806c0811aaf00063480606f710c005454d4840264adc6cc010e08049df00e038805208023f30052a4803c03b2140048068b2c004e7fdac00012080020b0a8cb4800c080232f000984802a0806ef90003f0801808007eb01a88080180569d0002a78a9440014071824004c0800455011364806c0800223080035502dabd03d40802a550007c4820431f5940006080024b05a5c8800a0800bc310386c800e062968000a0dd85c003c0802077036924804a08002cf09b2e88024b77850000402a7680038084f5e5000068802e08150c10000b480300800ceb0ba72c801ea33620002a030174000c14e4dc003008004cd0b859c804e080783d000cd88006,
  0x80092b1454588014b28dc000a208005110365ec80160800c610191d080e6080139301cd44804c20903400d20802c3902ab58803617dd5c00c87fd594002808003472340fc80080800ae70d00ac808e143e5005f601f5bc00061765a8002208001d30306fc806808021590306d4803a0365100044038d68001008053e9003c18803208074dd00491c80220800517030780802a08033f1067e6c801e02c3d0001208006111ca24480480801543013e0c807808000a315d0ec81040820e2b00071c805409e0a4022c01e30c00500800e6b56a20c808a08142c90000d08006912acc004cb85e34004408082f9000b0c803610fad8000c01bce00040914fa000380826af10006b0800a0807f87000594809c84e34c0036080060d002d48802618844c002e08015d70a8e708036080586f0018cc80020800f43029660801808001cd252ef080225137440272360aa801b4,
  0x7e8040030080093500260480da08602150000a0802a6b983402ce09d5300068080510b00e720809c080a27d000398855c08042d300a77080240810c4b0021a880360841440002080e880040080cd3f0001988018080654d000648806e08024f70b7244807006bd9c009c080060d03ca8c807a08007c300e020801c0220380008034bc8000a0801e3d004044800e121e0800640802135000ba080240b54b8000208c3d400c0080f07700095c801020667c006e2d5228000a080057700375c806e082c41d00017880f40800035131400800608017f5007dc480c06b2efc006e0801a930dbad885d63fe44c01da0737380040a75ae800140808c47000290801008006b906195080840800e7d35e0f88020936b78011a08004a9005cd4806a0801fe10907e080120ccfcc000c080296901e3fc80542e758c000e0800d0f2091e08004036618004208107290006e48096,
  0x802531001a40807a541c2401000ba264007e0800025123750801806ba6000180802e85000570801208184f9000294806881927401e602df5001ea06ec1c024208003c705253880342800005466e908030228690002c083922d0000b8802a081695b0000bc801208014bd0757c0803a3ee644000c01fc2c00080800e59001e8c80480802d89002bf480121539700072796aa40072084856b0000388298022e18018e0219440004074f94000e0800493caca7880100800e5d185898809608004c70d88048030098e5c0014d76c44004ecc7a68000408562310000c080060804223003e1c806608129e3000d6881641ee62000d608000970b5bb4823c38f5c40090080064907b83c8060166bbc00420801085030958801ca1b0e0000208002bd605324801c0869fc50000fc8060080020908002c5017d6d00123d92c0000c080891b0005e8801213767c0048,
  0x8007c9046bec807208900fd000040800408002ef026028803e080146f000afc800621ead000220800751015024801e1370700030081fee300057080060c7adc003c0803161001fd4811a080004706d99880fc08000b39ee02080ce08020e701369c80360802309007568812a12177c0048080007108000f1d2a165000c01debc008c0800bcf03ffa480a033155402720800517ade12081a20802329002514808c032f2c0046052cf8002a08008cb02259c803e08003f595e8f8800c094173100001080540802c870137c8805208048130051cc80c0080121f0073a48170087f3c9000064814208000950356a0802408016b50203588014af0f70003602a5cc00a008026cb001e9c81145d9624006608003590aa910808674893c02d008021e9007a1481da067df0006446fc68006e0a169c00220800dc9073428802a01b98400320800a97001bb08010080052f01b3f0803c08008dd256bd88002068a7c003a,
  0x80151100bee4827040957c00ea0804f8500b750804802e58000180800af153a7908070a1abd0002a4066bc003c094785300000c80600d485c0020080a18d0066948034044844001e080edf5006300806c06178800b408145b70021c08012080030101ef248014414ff400040802b69039a74802a0c6d080008081723d0000e8801008046c90009488042080017f4eabcc80360800dfd0390d88050421f78002216b6fc00120800b6f0fe5b0803010731000a2083d3af000294803608697c900006080ae0808f5300027c820c375d040078080b10700103481fe05be80001c085bd1100016880320387d405640809a7f0001cc801c2f8cec001e080033701972880240800f59002220803c0804c930376c8801e39273c00140f7b04001c340734003013365c002a08002c50248588024080555b0003908006080cfc5000324801803a434001a083db290002e0801e,
  0x555e00030080249b085d8080342177280012020514007802aad400140803dab0282a480600566fc001620733000361b57fc00900909c690000548036a0ed980030080d20d002e68806e0198340052098898002a1e86f40062049f00005808008bd856fb0801808001df4f5ae0800e0803e81001244800a080100f021ff0800ed16314001e02661800ca080132d002dcc80060801fbb0a0c0880bc080010700da80813c02242803aa083acab00004c823208254b1000270817c0800e350038388072080061100308c80100802c41001524809c8e9e3c000c08030bf00fcb4808001bbd4001c1903bc008c2a87740006081f8610001e8803a08010b11da68480260800cb5071db8801c02f4f0001e0801faf05109c800e080013d53b50882d009d897f00000880100810a83004188800e08004558c500480700800cf117b854800e0384800112080033b0141e4814c,
  0x8ee07b00001c80486d013c00400802f7d01d45480e431be34002608f155f000028802a082d80b00098c802e080008908002ef0989e900360a33bc00302fb4940014081cb9b0004c4803c080a6ab0003d4800c01c5f400280800265062634803c085cb37000054801e091e00006c3df9c8032c06cb30012a3b964c0108055be40006c27ae000a2080006106105c80261df150002ab2a09c003c07429c003408232bd0000cc800608006d901059080180805cd70297608024080075700bbf8801202eb8403bc080ada1001cc480181cd5c4000a080061f019a88800e64d63c00300db40c004608233a10000f080080800a990a4ea0801608000e303bc7c800213c690007098a87000126ccf9c00b0554dec00c497bf0c021818a04c004e0802e9d078a48858e0838e0300006480ea3a56c80082080035512ca4480127f12e00020,
  0x339f0000808001bb009680802a080002f0706ac800408006fd07f86c80c641554801460803be3010304800408001a503966c80060cc5b800200800871008d688012080011b0800251018f1d01aa081fac900034080fa0806a070004bc824c7c2b6400a82a984c01e2080098f823420801c0c8208002608034690052f4802408054df01850c807e31eea800b2bbd91c00ba08000437dd600808a08008bf02a87c80300800b47002cc4800807b004001e08022030104c08022080037300cb0480960802da108c2b08020080017508001e703d5b1002e458cc4002608028bb00a22880f6080191b04d32c80603cdd5400480800043483914803408017b3114d2c8134cf445c019c0800a8b51e96483f2084dcb100004081fe01aecc001e3210e8003020d878000a082b963000054808a09330000a80e2110000608125d1001974801e08108f5000108800e0353240016080001d0ed1208050080008b080013d02e1810012,
  0x80410901627480f008005cb00754480e808025070006e480c608007db14dcf0808083c3f000340c4428005408025430118e0801408009f50e6ab880240801d630322d0803c0800971002a5884d208025930423cc806c080080501a3dc800c512004003008003470063fc8008413ad400281d0394005a0818b3f001b3080f0080091d0629d08014132068002808010bb006d3880d418ce900024180000b6dda2880400800ceb2667488002080001f54ca9c8042080049d0fece08012080040f003ddc806008129c700047c802204501800920c5204001e9c732800421382ec0148324b940090696c3c021001ae14003208001c9021ca0801e43b73c0030113c8c002a0800259030a708022080259d0035dc80389c430c0018050b84009003d424015608002d7030e8082325968a4001a0801a4d0012588082080007f08000df05b70500060801087006c1880145c4f700010,
  0x80275f002eb08042b288340074078094000a080326301f6b0803c08021fb02821880680f59c800060803341000ebc805e08030ef0040e0800c080008b080016f14737900da458f8400f608018e50068488394294b4000300800fad0151e0801e0800047080045d0c174d03b608050d5000538802e35b80c009c080076d0220ec80080800af30082f4804808007cd0145b480040802e0300090c801217f8f800420824e09000084805c01d344004e058a800018491cb000300801c1300f4108186080075700413c812c98e054001259efa8002241220c0030082c75500012c800c0800a67001e54801e8c5e3000e608003df0800445003a7d015a660570014cbb71280214080025f0077d0802a092fac100000c8006081b79f0000f0807808001bb186d2080780825caf0002d082000800f5913b4f0804808435650000e0801001a7c0000808092a1000bb08016100001308001610c3c6d006c0801bd702c1cc801e080c15b0052508002,
  0x8000bf0eef2880720805cbf00595c80122198500018080a03900a3a0800409194a300004880244768b0004e080008926985c8012080529d018e70802a0560c4007a5de728009a058be405401ad5340330080bf7b0099b48020087d81f00008c807008014cb025974803e08012b50020d8800630ee5400120834cfd0001e8801008026c30045188024080013308001610111c1006808e9857000010806035c7d0000a3cf4ec00020800a7b0c2ac8800a080150b0e0184805c08402f50000f480228a97f800141407a00064c5b248001a0c4154003c08031ed00061480a608001a3050be08014096a280012080b105000914804808003d100bcfc834c4e7b240008080065303013c8148bd8ae400c8080f0c03422a5618008810510801380852ca3000228803e08044290016f480ba080026545f628805201acc4001e616b78000c0800c11009210800e0d3c6c0022,
  0x3392c006a142b48003209124400283c8cdc00aa0840049000280800a139aac006e082fdd30000508046080044f004524800c02811c00240815a430022bc801e080112d000cd8800c023eb0005a08000650800427025ced002a0bdeb8026a08f4e403a20800097080044503ac510072080d979000b1c80440800fd9049fb48016080010108001071a8099001a0800e950045ec80589e27ac0048102ad4006e08009077f041880220801345000bdc8012080d1950026a08024052db8000c0803b3900f780800e2de5fc007e02ece8000c0802719055c708006080195107da1c802830b55c000e9b2ac80034196f5000620e68e40006080377f0005e080780800841003410802a21fa0c012c0826731000c1c84860805a4d010ee8828e02197c001c080689900030c803c4632b4008a019cc80038021a58006009238e10000288064748920001e08001cf04a4fc8026,
  0x80127d006870801e080060d0028a4800e080c6b3000388800a07851c00961ab0c8003c080007f080010143b4e1003e0cd3940100082132b00099c800813083400340800053082bcc83488a933c016808514c037202f86800aa0806c2b000764802424d36400667dd5c000040835a650005e880680802173028b988042080f58d00448c802408df51900006480220782b800120801f49002f04807402a49400243109cc00280804285029ea480560c8078003a1b381c003208005ab01caf08084131ed8000c090af00060080315d000d30805e0801169007e3c8008047c84000a08070ed00fc308134080163d0024288052080253d0022748170080023b03a27c8252083fc970002e082a00e8e20027002324000705b266000020800223d75fcc802e083ade700018080180800d8d0656708020470a10000405dcd8001469056000361c7624000c,
  0x80035b008f10801a08ff6c00225f2ea8002a0800b1b2af60c8002080085f011980804e8208d40028b94dbc02fa0807e4100072085660eb184005a9504e00088080863f001590800203c9340042199838002a08001eb080028100a1550046022a880002080146f04b7cc802a16345000180270e0002e22e9fc002408002d77e570c805a08008bf0106f8800e03962c003a080215901282880380800e09002a9880ca0801ee3001c5c806c0647dc00a4c1d35c00420d7db0006608943150000dc801c20f37c003c50d38400b608004270ba158809608000a3080014b07c18d032e08008db00e160815c08194db0002e881be081384300021481b0080003b0a7c24807208003d1004a98800a08018431eec1c80140ce56400182ce24c00240800593295064802820f0dc000803d19c004c08002e7018fe4803208003b9b0ac38806a54644400320802ea3004fa080b8,
  0x6584c0016080587300055882f008005cf0b5af8800a080011508001c91446fd005614b4c801ba080692f00b82c83ea080078d005d3080180800623483f60800e4182040042080008908000a37663c1003c0800b23002758806608027b303695c802843dd0c00020836479000188801008013f3003078802ca02b30004808046e50140e0802e085596300003c803208000c10bd2e080700800e7104cb0080260800371311d34800c162f44014a08031db00312880120801b250ea68c805e046a8800300800aab005478804408070c3006a4080166c0c0c008a080336b00870080862851fc025208002dd0057b084c608037750014dc8030025bb400320808eab002b00800c080229f009998802209f0fe700000c80ae0800bb900f738802a08000b501f02c800e02a1b80004da7db0007a080078d6e51a4806c047114004c0803ad5010ecc80543887dc005a08019fd020970809608073bd0001ec8024c263c400f8080027700955c802e,
  0x800851524f94801e1000013a3bc60806c0cae78008aa620fc001208244e7000d50800c0800617356f8880263c9aac0046080028107de20801e1bbe8c002a315510000208024f5016f6480ba082d0fb0007d8800665eff4015a0800c2f03b718802a9ea1a40084080008301b96c801e08000c554d20080180801f0f10adf08090080005923f1f0801a036f8c0226019b300050080008b0d24908022081c4470005ac809608004eb048ae08012080011504e69c803e0800053039c80802a0bd6bc003a08d9a8003e06beac0040226f7400aa080247d000ab883ae08000e301f41481428529a80030100e78003c080092501419080180803805015480803c08436910001f8800e080006d04043c804c080028100d6bc805a08018a7002e2080780800503009f908008026aa0000c38dff80022080722f000a5c801a080120d0529f0804008090170008d08020080010100ea10808e0802173001e248008,
  0x8006b90055688002031d6c00640800e2700c684813808092b90015e480423256c8000e2e3dfc00ac097a4b100000c804e08003053f8e98809c0800edb01abe080020c6bec00120711680024080085900229080220803f0d035364803c081d47900158480183ddd24005c08bcaf500001c803c080028302c17c801e0801f67001328808273e83404b00312e4015c18a73401222bee98003006cb38001801fbc800640800e3502d0608006080179b09d6d4802008157b7000b44808408001eb8e034c804c080004f35c3ac80620802f510041b08060045730002208009c709465c8018080cf3b000774801408010910478e480100851c7d00018c8078885e34004a0477d001a408025cf0070b8808a558994007802a56c00a80800e5900352483ba05cc200198315d300084138818003008001eb115eb8802208005d504a7e48018ca2ad4004808000433202bc8054,
  0x59a79c000608015c5233f08801c08001eb008130801417d688006a08029d500c00c801a196d80003a080416500228c808004234c00ac08009e300690c835c14a3c4010c07c59c02de14e28800d01954c800780800445265968800608379570002ac804a3ca58800465b5e4c001a080333500d5588022080c1cd0014c4805c0801de1000bd48144032bdc007eb498480028080035900a0f88018081a4e30001f88002693c6400160f8718001208032f9003cb4808a06d5f000200842e9500019080460801fd313c82480180871c0b0001d482f610000bf13c53881240800c311265a08036ae79440038080044f237514802e56b5a8006e080011501778c805a0800a7f0024b8801e0a2692b00001485ee0800e7d0010c080160ba57c003008e2aad000024801a08007ed34f900805802b3b0004808041bd011f4080320b73bdf0000048018d8ab140028035db4005a,
  0x28e530026e080d8f500018c807e0a3bd8000208006bbd86bcc8060022c0c0016080155f00a2a8801208000e9080015d21dd3500a408004bd00e8b4800a0800277017f2880260801ca3002f6c80a821e2e400ca0800167010f68802608890d70000c48132082e0930000f880a60801459002e2c828405c794009408020c3023b74803008001616728ac802c0e3a64009008043eb0057f4806008014e702275c805a613d80002eafe114001e0803b800660800107080018d0d15bd001a0804531018598802a08000bf08000e503ec9d000a036d80005036f2e0005e08034ff04028480560800115080011b1ba6e901fe080081500b5f481f25c74b800dc195660003e080064d0041b4802259f820004e08096650013148050262a84001e627e6800340800dff0efdc08384023388001a11191c009a08196490017d080425b6314001e2bdc700030080006d059d908098080009708001330d048100280802441023550809e,
  0x8000e303b64c80cc0802fcf01b47480e6080b875004508801608005c9015a748006080016f0324608062080085f037ea4809a080050b008238802a1ab25401860f7728016e0801b2f03000c80a20801d39003588800208002cf4403d48012080064d00fd0080287f31d000201317100096111b0c0072022b2000428913ec003a5bccf8008c08000f1080013d013b710316080ec7b001d04803e5a3c580006019e4c009a080274d01bb8880301ff99800260800e17001f048052154368008a0e586c011608002390a2298800c080096b02954080583fbfd0001e080e2750004bc800238275000160806f610008dc80b602a3b8001e0804021001fc480722adbe8011a08006ad0168dc832437a05c00281477a4001e0800199026730800e08006536a6e8c80161b0a08000c089adff0000908084c66888001805b8a8023c1b5300001e0800be100170c802a,
  0x801fe1009bc080040793c800781bd008000c080a55b000a50801208003cb011004800e84c410000a01c6bc007e67b1e000540800d1f65b4588048d23558022a030a9c022808002871b55e4801c1e5b74000c080025f03b8bc801408004a900599c805808164c30002ac801a41cf38000a08004ff07086c80140801051120fbc8186020660000a080022300ff9c80680802719000994800a0800481010968801808027e30008b8803c244bc000485c0eb0007e0fe754000e0872499000148818a0805b4b0004a4807808001510dfecc80b604d0a8018a0809851009cb4801e080ff4900307880600827113000e88801808a2ead0000488038080017500f5c882ac13a3200144081f11d00059880ae0808243005c5480e2080007f09dd88814c01bb2000160808641008f4c806c06032400204fd5dc00e40800cb501d90c802808003714010dc8044080864d0005d4800a02a2b80096,
  0xb9ffe4005a0804261037630805e080374500a11c80d2081cba9000150803808065ad000c4081aec30a5c053a08036e9018c30814a08000a708000e345f8f50008080094d3cd0ac804608000b501af40800c0f99780044080618b017b60800c0800065080019109b06900423bc9e40006173cf800401189980020080061f00b248806c08001a50258e080f66410840030080b9150063ac80421039d0004c1a31d800240d42b00020093f68d0000108006396694000c0802e7f004c048018070da4005a080fe9f000b78800a088083d0000e48036102eb8002408035810008a080261a881400700800355c75edc80b4080a331000534820c02a7b4025269521001e60336dc002e5f5b7800060b762400260800dd5048dd080400803b21000ed080140815f8017a32f9ec00ca0806d73002be080ec081c54f0003088186080491f00047c802e027ae000302d1f800020,
  0x8001a300e58c8050080071f00b7bc80540770bc00160800683005df08012080013d078c548002055a98001e1e146c00c4080259700db24801e08550f100007882700800d01096fa88284100004fc0b9c080ac0800c95019de8829c08221a10005b080063d8ba40030080047f1153cc8006099308000c8584a0001c2f57e80038085e28000aa7d17400303c7914009c080685700bb2c800e080472f03d97080280801c990a1160806051f120003603315c001e246e88005c14f2c001d40803373023e788136083190900017481920801efd084708813408000436aaf60812a0a242c021206a1a8006c08004bd1cf130807c11a34800265e4354005808000c1132d8c801e08083d70008a0800608001f7022c5c801e080020b04ad7880320804e0502ef4c8006080144d00db38805a04e41c00ccb2973c00b208233210001c8806c080180700636080085f8a300006,
  0x14f34c00200804393002fec80b208044d70056d0803018b37000321a7124005205242800a20463a40026085afe30002688124044970011622c72400e2080e40b004c80803e28141403c01172cc01620806661007f40804e080e2ff00012480460951e17000018801e02a54c01160800065051c70801e080835300436c802a797720003a08001d301539c802081b6bc000608009d900d760801608001df4914fc8048080022300696c80060c11e8000202b82c00460800059182928806c082a1001561a663401260867adb000048802622e2840046037560000208640d90001dc801c01ee7c006e04fa480046080517900a95c81f219723802ca08018770009b48060a7f97c022a091d2410000108022080a2a90004148054080170900ab3c80389ea874001e0804c8d000928800c028f000036080728f0150bc806c21fa6c013c,
  0x59e38001a083c4400c69dfd9800a608001bb080025900afd50110080035b0c1714801210a9d8005208006491afd9c802a080074b004f8080120800c0700495c805476d934002408007c9039b34802c08178ed00089c8012085e7690002508010035c70000c082c71f000168800e08006f100e75c807c04ef9c003609211800980802e1f07af98856a0811fcf000104821c080d8cd002a94801c0196ec001a08063eb0003b0800a080038f178164801408005ab94f6e4805e1e8dd8002c0c7840001e080238f00b614805a147af000a2080470f035fb4814a05e688000408000a746bc3080ba08024af00203480302e25f40008080353b0064dc800401ae5c002408150f700111c800c0800ab501157480240801a2f012b1c801e0801835053a60801e08000ef011dcc8048197e2c002a16938000200800b570241c0800a0812e7700315c80180201e4001e08007d32e53c08006081cc7b0005ac8030,
  0x44c5dc000a08292010003c0800c02d888000201c15c0006b49718003408123eb000150801204db5c001808002e3b98efc803c0801b73009abc80a403824c004c9fe184013434dc8c02f408003ad00598c85be08030010197d880043a1cd000128af5ac000e080ddfb0011f0805e080042707b774802a080005304ae208030085c72b000180802c2203e8000a081d12f00024c800c0807897002754800e080f01d000220804c08000d3066318801408ad6000040d567800020800dfd36da44801c03770400b028397c00ee0989a0003e08023ad00357480420801ec511e9a0802a086b4df000044801008a9240036080078b03144081528de2e401de08014cb144360801a4c477c006c08001fd00947c84ae080101f018b28800e080ad4500140c801c020f6400320801e0b000ac08030080006b080018d02d4610076080018501a3dc801e08439c10000d880480809ded00f6188030,
  0x5e23080046082829700039c80560a2890000c04125801f808053f3001d1880100800115391098800c080ae6b000150808008001b103c9b0800a080004908008690308f500206fae7c00240d23140004082d40f0002f4800c68862c007206d05000600800f7f118590800e080db67000f9483245fe0940198086ff8f0000dc80700869a990000cc800666eaf0004a0800755005054803a0a46280044083c78b000040825e01af3c01eaaedc5000180803acd0066008018a46df0007408001df1c12888034080002b30c780c0aa08018370737e4800a0801bef001ab8800e081bb81001a448030080268f06a37c813c349c14002406101400380802c930954ac801802ee3400585e0ee40404080017fb7758c8058019fbc000663d27800380804ac5004c188004080073704659080320808bf7003a24803626998002ac080010d026d0881ae080014b00ca8c806608023830015008056,
  0x8449f90003fc8032081393f000280805e02a72c00120844429000060802a080051700b1b4807e0800581009c908018055020000802c030004cd96398000c0320a000129e658c000c08019ab001cd480860800a97013118800a2a5fac007e08004634e3798805c03ff5000a6080004908004250d176d0188081c71b0000dc84e001bc2c006464d78400a4081dd5f0005d4801602f478007e13d01c005c080094f77786c80103c7b24001e0801c5518f13880060b745c00867b01d00006081bd0d000ed4803a03855000120d68e4002c1cdcb40030088d3b900002c800a08047a50174608038080076da9ead080462b638c007a01a810008202c84400b46fa3ec00e01495dc00d0080028da1529c829c1c2d8400220800a5700a7e8801eb723dc00080e0d74010269138800ee0ca9ec01c80800e571e0aec8062,
  0x8296cc000ca58ee4003015832c001e03f67000180800e1d01be8080880809d15009cf0800c1788d8004808000e3019bd880845ebcc0015e0800c6d01f6ac817807df6404da163c20015c080007108000df035779005c4a6ad0008a080230900394480360806c970042108018080c42d000440802a0605cc0058386bbc000608002930062d0800808002770062e0801c080009d0800191018d0900120bf3ac006e080e1290005f880240e17600030080023b0824c0804209cb2c001e0800137010d80800619f09c00420801ad5026890801e08050d501cf0c802804f59c000c228e94003e033c1000be1fcdc4012808010513992fc846208039af046cc08028080015d1f2f9080f60a2011d00000c805a080184d00a2f0806e27e55400fc080015d2c8d14803c080037700689c801808002a101501c805a09090ab0000208024222ab8000ad4196c00ea7ea8300006,
  0x8356570001a48014021e6c0022080bf390003788006080026b1325f480681ebf44009001e23c0240095d5c00040be47c000c2cc1e400c2080438b003c38800a0935f1900000c803002ba4c0024180000dca8624802c03a70c001c08000c5081b64801202cc880024b1bd600036186f54001e080005304048880606d79e8003c01fd40001808000b308003050215d10006083caf90000e4806208086a7007840804e0b0c8400400818f350008f4800e36f5a800340800841b89f20802c080329f0019d880d6093877f00000c811c0bcbf87000004806c08003f11815dc80ca7d4a68034e0bf67c00180808365012a4480e426316c0080080834d013f3c80284ed26c000c080b98300056480aa22e09800520cf5dc004e208938005c08016f922d4708030083df1500041080a87422800006080b4b5001814802e0fcaf8006e0804c7901c73c806c,
  0x80041b13895c806608007c309dee0801c2939880006080025f08002cf022e6d002608011453b9c908142113dcc007e01db50003c08013eb0034f8801208009a31baac4805a0800d85688d4080cc4c0ae80258081aec10013f881e8608d08010892774800640800047080009703f8d1006e0800239080029501cccd0054083d601000284802a0800de50091788004081f825000450802608060ad0077fc805808001c10c293480c0080291101058480060e16d8000e08002e7005fe48024080017505df9480e20800dc7001440802c080007f01c4188040080038f005f588012084c9790000b4803c080b3cb00b52c804e74ee30010a0b384c001004c374000e0800c7700b7a0800a12e06400e4080229d0092c4815e0800529c525e8805208d7603000054800e080059322b878801e01d58401f8be40bc048008000c53a7bb4804c080258d0042cc802a0801597015cf0802a01bedc001e08000c108001250f006100304a2080003e08018ad00d6ac8010,
  0xc87b17000004802a082a1210000688040053658000c1aa180000202159c0024080008902f17c80f40801d7b007b3c82c4080085d95b6a4833c14b1c4002401eaec001e042ca800e008007e1003a1880240f2140002808031270084f080b006b21000040809ea1004908800e7bc38c001805f804001208000d3019438800c08024c50d4d80809c08004090753b88112080020b01fe0c801403869c005208021f505ec98802c0d130000280800515030510804ab6315c06ba8027480120054238001008002651382b8801808034ff000c48803c43c9e0002a08005cf119394803c06783c001a0800239051d60803608e6a8900001c802ea3ecd8005a3961ec002c8e46b40010081a309000834800e023150000a120414006c0c9e0400201a73940054078a0c0004080bd9500024c805a0800d2106000080c004fc80004a,
  0x8099ad007a5480480808335000b1480720846d000c008005db06ae50806c078ce80004080139f01b6f0800214af94002402ba840094049074006e080051700af4081c2080a6930009f480ca08003fb01e078807a21b75c002ed74ca800180800683022398801e0a2d8c700000c803e38d2f00022091734002c1f20c40084ad25d400061174c00016083c3f50005ac8008022ed4002a0803df30019908024148348004608099cd00072c803e080321d024fe080960806cb300071c81020800f5b1bff50834208003c703346c800a086371900004880061fb48c0042031de8000e0802fa5011fcc8046080137b00d32080b0080006108002691ee801003c05ef18003a2c82fc0012273030000c080419300e7a880d403f0500088080092f37a820801e08001b70e112c80660703080096bbdcf4008074f7ac001603e4c000563814340054,
  0x2df3c003c08001750800377030e9500260801dc500c6888022c6f7a40044171ed404622c1a8800dccfafe0004e064f8c0012080a0ab0011a0807208022bd001bfc809c08002510c41dc800608000ef08002a10b94a902660801a2302308480100c4b9c004e988ad00042080f1ed000264800608000df080010d129d210032051c8c004e08043f10174a08010080145900a08080a208004630032dc801e08001332f7600804ec290dc002c080fd6f000c348028080c8cf0001448002080580f005a3880040800125080033b014851003208033f1017384801006bd540044080326f00099480660800f0b1065988030b3d098002a096784003c080f7730005a480d630e40000fc0806ef300796883b40801021001aa080020808189000e9c803601c4500030080299b0192b080ba0bb8f400282abc1c01ec5394cc01860800151035d1880b40e394000a428de18004608003d10074ac800e081239d0011b08036,
  0xb97c3800cc08276b5000f2080580800b7b01c3b08170082728300019083be01d01c00200803119004664800c081dfd1000214800c0800f590017548030088aeab00002c80101041e4002a0800a49083310808409eec8002001d54800940800463345ea0803e0804c93002a04808a080169f0027d0806414fb38002a0c65c40042177870002c90515802580800f311d52c8807882fa48027c080009d024f4081ec08047dd007ce8800a080098f64afac801208004cf03def0801e08000611f0734800208005abb022d08016102e4c000eaf5428002e0e808c012008045ef024abc807880328c0080aa835400220800313080044500a549003c2b6b6000420b456400300239ac008409900c00544f2ef400380213f4000406852c0014080075500202c800608018b3006c208016033abc008409f18db00000c801208236ed0007c8803808003fb02c2488016,
  0x49066c002808e7aab000024806e0d9088010e9f41e400c0080351d0006a480520856b630000a8808408030d10090f08026082b0ff0000f4801608001cf2135e8800608004194a87c48072180e280038080099b8fd068801c9c56a00084086c68f00007880180815b8007808017b3001ae8801a0849c6f000424803c080098900481c80d00800b3f022644810a082b29d00018881020c3c26100000482a60801fb5000ed88046482de401200821e8900009c8176080071f267fd0804608001cf0103d48062080078b04bc80801608083a7000b6480240818a9100018c801a3724a8006a0834b9100029481e2080084104a540808208004d5004ecc805004d144002a080d82f000b48800a0800737002bec801a09e200003a0bed94003e0816589000d7080169b507400c60801a1706baa8800e09c154900001c80dc0807dad000c3c8150080503f01811480260806b2300cfe88024080013948ca70804208009f5005f1480ea01b5d80060,
  0x8003a90a4c04805c080e2790015ec8028272a3c004808007cd015b04804208016cf094e30800e080241904adc4803a0800a390262e0803c082c6fb00010880060801b4f00dac48020081267f003d7c83b808001e7012fb4816808001195a1b3c82241c8be4005834896c00680241ac005a08e1e59000020801c0800095020f58802c4d47100042080adf3006cd480b835e614007205afa800027e584c008203b97000c0407f7000240d9578000c0f0e10004411490800160800de5067f5c806e0808fc900aa00800c0803e0f0018b8812c080109100209080c40800125080058f0102d900540350a000140822a89000908801e5836c4002e0dc7a001bc08211f70000a880140800139011b008024026bb800c00800287005ca883400577f8017c08019a3011240808a062aac0012080468d000358800408024850f04808002086fdd50000448072075e48001856f6c80042,
  0xbc11dc0004080038b052dac8036045468003808004fd032ae8800a1ff6a4001473bfdc006c0804b310040f480286e469c0014065c2c00a208075b500e87880220812ca1000144805caab75c00cc02fe84006a0eef20000c09d0680210100010f066a088032080103f002a1c8004d6578c0006080041b1d169080120223a4002008023510016e4808a08008dbc59938804608006bb03a6bc80022f74e8003a1dbc1400200819ba30001cc80660802905078c38802a26407400f00684ec04fe0741b8012008001b701ed48806608045d9002b3c80de080177b1e62f0801c080011b11c0b8803c0480c00060080003d52e000800608019cf0aee0480aa106ae0000406f67800020826e5700010480221a1ed0009eab45ec00480817f09001c2480100800ef9003da4801847138400120800bfb04a610809c0800517149748803e0800e590250948028,
  0x761c8001008076b50032288020d0562801b0080107b1a35a8829a0800b1168d01c802229afc0051004f1a0003c1f0608001e08029c30068c480b60e410000460237240008080011b013f2480163c1ea8003cb5f5c00012080024b3be3a480360803f7d03717080080802fab000f20807e03061c00180801fbb001a14800a080077901416080aa08010a303529c80487817b400d608004a3006d5080ec08015d70011988018080042d372658800a0802d1f0250a48054080e135000d4481100c069df00000481cc08011fb0014ac82840800301094f9c812c0800f170019c480ae0f0ae8001611bfec000608010af0050a0800e23d16c0076025a280006080018d061c44801821bd8400841ddf0c001a080263b00596080340800d3d0017288218081412b00024880cc759790004803de20006a08000e908001af0160bd041a46b018001e0800e3b008fac8036023d90001a,
  0x80760300e240803a080004f08002650613bd006008028ed007c1480fe0827afd0006708024080019121845886400800d55010998808c08032f30032b080645b5a08002c0801c2b000830802292c01c002a02c9b80024080d247004fb0802a42735c005c0800119025afc805e0803c1100cb5880320801bd11615dc805208138650001e08008445970008208001cd00d1ac8050200000b174dac800a080125f002718807a080025700cf1c800a01ac70008008003f500ca9080460816a3300059480060808bfd0006a880380801145003188800c01a930021a08000d3080038b014ab502480810e170025dc82a6308da000e4080021d4351e88036159194001c08083cb0036cc806024a38c00247fc6a40018cce57400360801a8705ee9080a80e8f800014080085300b2e8807608012370012cc80060817dfd0004e0806e036fac00889e9364004808031730021cc8006103ba8003209445e300001c802a08001070d8d608054,
  0xe408c00ac60f75c00da16fd80004608000b306db9c80c0080001108000c787b43d002a430ce000bc4e86f8004e04a84c0118080003d08003ad0759250018080024b0c4e0c80062d2820002a0837c430007bc802a5dc9a80026080286101ff0480040800d2100780c801206fd80003208160a90012ec8106080018d3de3f0827c08006650026e8806c0483c0001e08007ed04c794809208005ad6de9e0801c0807dbd005e688096080095f355b54800c02a39c00260e7aa8001608014cb001a4c8116080cd3d006bc0821008065b9000320803602dea401fc08000950e0fdc80ec08009894144b48010cd7ff4003c547fbc000e4cf5b0001e1ef5bc004c0837f6700014480b0080110b00ace481f20bd118001e0815c65002e1c8016080152b001d10806608069430012b4801235bec0000e30bc8c001c3481440014080410900c1cc8034053a2400244e2ab400aa,
  0x8003970ac68080b08b9a2000160800f9500114c800608965800200801517001fb8804601c9bc006605e110002442eb98002c080b68300adb08010025ef0000c0806c67005208803e2785ac0016255ed0008a08011630701648012084a183000168806607917c0006100003d080006b1a6dc1002408004eb06e958801808062090006d880909179e8002608006550316b48070080107313e32480600822d410000fc8006241d1000181d8500002403bdd800240fcd5000860805dc700972480e2080005908000830306610026269dec0196080b9ef003468838a0eef5c008612a6a8001c087011d000150801e40b7d4003808427df0002d4800a08014e3077130804a49342c00100806377002424808c39ace4001608217bb000168801408024cb0158b0808403c5f800960ddbb4035a0cfb48001608000d318f3b4803261ddf80084024d900072,
  0x81cb2500010880260520e400360b5640000a080022d06801c8044080059f02eb4c801608004b102e848804e0817acd00048c803c01e114007408002d7058d8c81e60277f0000a08248d1000b1c806208052c300051880340800b5701e930804260de84000208c2df5000038804c01d190000c08023d50055c880180198d800a40288400106080092b02781c820a0800a57026be0832005036000100b0dc0003e08c1c6f0000148022080006d041e80808c028238007c4115700018080016102b4408060080004908000ad116281001e08071210057fc8006080072705adc8806e9f017c0102080095942cab8800a0800151165324801208001bb3db8a08066023ed40006276828003e0801115023104802a08060f5002618804208139db00127c809a0c3e40006e025a9c009c3e875c007e584470010202929c030c01b01400e418bd34037e05bcf00028,
  0x80011b080022301f6210008c52eb0005a0801d2300808c801e080026b05eee0804e080061f1090b480040853aa300006c80901bae8400140b0b5400d204a4d0019e08103f90048f480ca080b01b002ac0819e08022870008dc80b61a5928002a614e0c00280a918ed00000c812806f1ac041e4b04f800600802c2f0a35a8800c05d1b000180801a21065520803002928000200a51c0002e08166a50000b480201ce40c0066455f98002408b34dd000050803a084c66d000054804a0830f8f000218801c033630002c0800503018748805a43003c004e17666800340800a610033c0806c0805b7902d5e8803e04648c001008aa2ed00003c81f4080386f006ff480460800089035b388008080beb500443880ac080701f00b13081e201b0c404b083e63c000a080018d0120d880b68b49fc0022080016f01f8488024080a04f001440803215f0dc003c08026530022dc8076,
  0x800cb9004828800a0a6a34004a1770100024080031302bbc88052080642b000c6c802a06585001d4053d18004e32f12400aa03c088028e6a6f5401c8080035502e00c80a6080739f000ba0806c08582fd000138801a080065501946c804c0818b59000f9c803601ccb000e038539000100800557006750801a08009f503fb0c80060221f00004095c580024041820003203352c003a0800239007ab88066080017502c13c814a08043f1000e88800e080a1c30053ec803c0cd9dc001c08d127900002480e4a4138400c8326dc401840e067c052208011a50957d88024080e72f0002708014081824d000f68800c08cc01300005080b408004d500a9888064485d00003c084d045000168800808002e30a5478802e08005cb004d7c806e136040003c0804dd7000a8880460d1d3c001a08002e715123880406a4ad8004a082c3dd00005c800c0f7c4c005e,
  0x8005a70824008010023d6000241ddf180018047f5800323161ec003c08009fd00197c800c08046df00222480280803d2105b20c802c86972c0028080032b062bbc8068026b94008eb959b0006c0800281514ba8811c08018d105188080f00800c830603a082d608027a700279483582ba31c01340804625000b3c800c0800c770c32848060080134f000cbc800c6f9b440010458ed4001a080015b017f08801c074fa0000621d0740020082becd000ab480162cc2f8001e08007370028448008080013300c79c809a2cd138001a081544f000e9c803a08006bb00e1c080540801e8900685880660808b130018fc85d20269d8010e0800449006adc8010103ca400085ed52400220800a99007c68804e08000e50800305040075002601ba100046076e840036c185e801f438299001020d73d40070085f40d000114807a07c5e800640807879000570802c,
  0x81c6d500021c807808010f300830480f208001f7583a808030080dccf002260803622308400360800f4f019a688060080084143ef288064048540000e0806fbf01280c811a08000ef318490812c08005db007918802214fbec0036033be8001e081a33b0020f4801eaebdf000060806fe900a494874a133cb000a8030000002408000fb080010f08494900080801d4b013318801e44fc74001c04dd3c002a080016700cf60801a0800edb032024800c080448f00db7480460bc9580090080103f00cc188026a6b7dc002e08032ed045e40801a17a44c00280800a7b02501480260815fd9000830802a0df6cc0004345cb40020080032b00701c80340846c3700006c802a080025100eb38803208001c112249480280800101026c34806e1d5508020249836c039208005570606a080480800f4702a11080245b6328003c080092b002530813611cb1402784339f4000a2309a00050,
  0x800f4f0043448018281b8c00421c97100086080385f01fd5c825608006f70059b884b8bb8a2800644eeb200080080e6c5005020816c0800ce500b208807808016f903b7488014d07c9000160b187c000e0b3ab800280801b3b06d008803c3959a0004ad13194004e080011b4a3530800403427800560ac60c0078761bb400040800eb705be0c800808002510a53c480060263c8004207fe74001e0802ae304a24880460802ce102279480a408009ef0670548010080139d2c17a480780800a990032ac804e0b569802902f4f98002a08002a51f9dfc80041f96740008710d940042053b48004c0800043080016145300100081f17d0007e0ffa2400e808013191febf482d80800d132490a481d80800359d8840c815608000bf038718801a081ce97000fa4802a3b60f0005209dc1b500000c80065363a0005a42a26c01dc18110c0010,
  0x98d450006e10084400107c8b94002a0800d81005be0800c08004e101e558803c04329000b0089f900304019cf80174180000ba8df80822808045410024f0800e08000d30223248072022cf000ee02a24c008c08004cd01b094801c1aeaf4001e080febd002c28804213041c00ae080337f002748801a08031b10029bc80180247b4002a0801c4f046ff08048131c2001d41b7948000a08000e9633864800e5285a800280a0158006c3cd32000322fa3d400fa0800251080032901ec1901fa0802089033ebc8196057ca8030008012df00fd68802663ecb4002878d23c0026080009d0734c0800a08ce19b0000248002213d8800300808fef000bc88024080faed001a8080240212c8000c0800443464aa080480813b6b0000d0801008006858c2530803e052c94002e080768b01069880a2080009515c4bc810421de64001c0a09cbf00000c8048,
  0x7f6408007817b268021c080005308002650836310126209d94016e82ec6800047e33c000240800139050988800c050d60009c36e988000208002511189c4804008039eb008f948042080a3c70001e08066054144002a080c091001800804e15b7e40024405c0c002a08010f1274bd880360801d210572648042048dc8003008002931b92b88002d2ad5c0072072fd000361c6804001e08008ad002de880600815ffb000ea8803a097729300000c808a2a4c2000c00804223000de0817a0801bbf0022ec817c989b940300080026500848c815608011ab0017488004691c80001a5ea45c00cc028aa400e40801ae3003cf480580815d6900021c800e061520001211a5d400ac08032b3000a2c80180802b4b008bbc8018080023b08006ad00af5d004e0800f53028668803c080001f2b7cd0803608008c339d284801e0800d690023e880441000025080006528e501001647be3c0012,
  0x8121eb004884805452e4d40038080d891005fec805a232900002e08015430015cc80ae0801a7d05389881400804adb00c898800a5f748c003c08023f30021cc801207b798000c0807d9f002400800e08005db1169fc81b002f56c003a0800c910065d0804a08013f932ab6c8096d568b000fa2c06c40240022e54028208001e711e158804a080010d08002410400e5009c14fbcc001208671a50000f8804808008f52f3168804018a9f8002608055f30056d4801c16d67c00663ec868000c100006505655081f40806251000268801e0960bc00101725b400300f54840078027f6c000e79c040009c0596f8003604c534007608016f7087870813e082e3c001853301c0032097f54b00002081aa03670c036c05abec00104d5fbc002a1f8180005c08004b1042008807c08042830125d0801e083f94100014480180280740026,
  0x8012cd061d048006082b31b000ac8800e067234002e094c50001e080179f1b18cc801e0800287373ea880200ff0f80070080158f01a238840402c890004e039f44000a080004308000b30794a10078025530001e0b6bd400020200f0002a274f5400240807d1d0001cc802a08021af001000801e7ddff40064080038f02cf34808c0803037008b8480de0801bbf01f44880f4080103d0060c080fc080406d0017e8808a080828100c57c801a089bb1b000100802e08007cf00ec7c807a080030101f3f0800c0851ef900003880222cf9f400b602370801542be6c0002008006cdd5950080520521f4004e080095f029dc080200800e710015808046034d1c001e080004903ddb880a8080e53f00010880324794a401aab5f0700072d853bc01ae081d02f0001b0805602f1c401da080008309c3d081d4080023b00f7a88028081231f000348805a03f00c002a81147000a2,
  0x8114c10003e880365d896c007e0806cf50025d0807c02d9a800240871bdf0000f080780801d7d020b208030080015d09f6c08510080258100312082ca4850ac001a3edcb800362fa484001e08f9b0004008014591bdbf0805605d1e4002e08000a708001f70cdbd9002408450d10001e080ea01a2740026083d65b000040802eb640b400380804fa500190480069f7e28003c08002dd0221508082081990d00021c80c808001cf7605d480ac7e09840116084734d0002f8819e17ec340030954d84036c080413b00e98c80161c77a800e40800d130062d0803608578ed000204803c18834c000803201400481af18c007e01be30013808005fb00c800805e099cea100000c8036081ea450000a880020801e2f0a8ebc800a0801f0100dd40801425677800642168d0005a5e2c0c001e08034a5076f2080180801d090041d0801408007cd001f2881de31aa3c01ec,
  0x2ee8a000320808c890059148360080175d000d54802e0369600018080076101a0d0805a1864bc006208005a70385b880ca08005950177fc80780917f4009e0800e59005bb88034080b4dd0064b0801a06f65c004c0804bdf00054c802c08009f50031f480102282340014768cc4005808083d70011dc8044257aec002a0311f80028080dd0f0001c8800c02a390001e1d4b04008008072250003648076022c6800849125400080059240001c08001073ac0988084126600006c175d88004812f8b8001e08010c100dfd482c4aa28e4030208000e90b5a508006405df4004208019b1010cc080340246d80030941f8800f808a32f7000038800c080028d126b50801208104f90001c48066080163901c480807c0800071080013904ab990060080092b02d8e88008102b48002a08008f900e3bc800408000431e921c807e080a099000d2080020308b40012,
  0x8465350000b4829408000d324426c8008080055701c0c4800641f7a000960802737007c0c80580f52a40038080721700272c8006022e68002e03eae40036080014b0510c0805604a2540096080033d10d3088016080004f08001cd02d1d50024080245f0206c4805008155c3001e5c811a0804a0f00f82080940801367012a0881bec0bb3c00ea080ce510003b88060080025f080031d0098d9000408be60004208012fd0fc6b4803c080051502d7a4803608004d500367880362b0524004808beea300005482c00800cc70d22cc8018080011508006ad012f4d000a080013907d71880060831a3500006c8072080028702b3388014027be0001e02da94018c01c5440108080008b066ff4800a092e617000018803c0808f1d001e3080062e59cc00240831a630000fc802c03e524001606e028005c01a6e0008e07239c00da080a13500245083285e6c80000e9aebe4001c01a4e4000208002dd0054e88004,
  0x194144003408000830800125054aa5003208013f3002d40804008bd400036412aac00140800ae597279c802a02c578001c0801fff04ce60803c0812e6b0006a8805c08037f101109080c60800c7300c7cc801010d61c00560813fcd000448802e080146f00459c80cc08012972b890c805a046d10000e0800ce3100f6c80040801085002124806e08000970533308396080013724facc809008106910027a4800408000dfc33ef4807a08011e701c0e8801c1b02d00038080010f014f8082fe56dccc005408bfd400320293f80004108ed000020807277004ccc81d40a12640052a54ce0005a0817245001fa480180800175026ea4800e08000b308001192e402100600800959005360801008162370012c080120805e0d020304804201d8c8001e08ec299000054809e08004a9036fa08088659f10039e5e60ac006072c82400280808dc50052448072d1dde0000e0803c6b0006ac8064057d2c01ec,
  0x80b449000324800e2f5e50009008a67000160800409a293b48006080096b5de418806c023e80000c0807ebb0151f8801401a540007608002650133d4805408021dd006c3c800c3ce514000e080050b002f18805e0801c99015714800808000955c11c481bc08020ed15f7b481668e6e4801b835d458003c08004cd008f8080460800313004bcc8012065c700054080089f0389888038050ed800b2080fa2100377480f0082084300041480f00e29d4019208030ef0296d08018080025f20124080e4045318005008201b30009988006080257302591c803c080194500191c8036116bb8008a082915900017c8052ac7730001a082c94100022c807e863f00001c85b618000804e548008425bbf000520e89bc00420804ccd00205882f0081576d000f58814208001af07944c8224080568300117480280811f330007d480b00454e400220803d33001878802433e9a0004a,
  0x80460100ff00800834ff90002e1f1f4c01ca50e3000160081c495000540800e08004e10063a4809c0802363001a44803a026238003234b90401a4472f5401980809fdf0003d48084080098509f73c800a08020c3000d8080200801ad70019c0800a04650c00360813379000540805a0800a634b92ac802433daf400380800b0300143c801c0801ae303f6e480023c99e8003a0800101022a04800c08000e502a0e4807808000830486fc80680801f0f019dcc8064083598d00006c806c0acf140042080179f14e45882000801025004b28825c0808369005e50815e08002d70666a4815a080028d08002a104308100180800d8b4851f080686a7080001610b774000c087ffc001e08007ed0048008002081823300151c80285a1f8c004a039ba800424a93b4036c03738400b20de1f800180800049080026b119b990008833f3800220829e2100027c801202f430007a0823b7300007482f8,
  0x148d700084080013307cb78808c0235f000a01df1f0003208023a7008ffc801208008f50125c880640800509026880805602ad8400100881e4100003c80fc72e904003c081e9cb0002ac80ce0578f801300800c5b003948803c0800cb900273080620811d3500033480ee14bdd00060036db0006814e120020e0800d810010d4803809967ad00001480180d7bfc009cb1623c02c46167ec0010082c089000a4480089b9f2c0012918a700094080098526665880361b38dc00240808e79000354801808007130278ac8006081d395000198800c080013900fd2080080811a3b00359080540800329004eb8839408000e508001a50ae841003e78b054001c0801d3500a2248036549060000c0800427004008812608003d100f444800c68345400080800757009244804832b34c0034068ab400a202e998011c5bf420019c09a3080068098ea8004c,
  0x1571340006080002f08001070e23b100548e8af800120802eeb003324805c03821c0076081b7db0004e080d208001a304a73c809c08035810005f480e602edf8007e080189d119384801006a284000e87fa40002408001bb5b2098807c8e860000080800503004af08046c89b5c004e0486480018080a075000af880720257ac00b406a62c02720b7f08005808011ef0ed528835c1fa2000160023ac0005008000e908001511340e1006008015430019a0801e0800509118834807008000b50b100c8038031fdc00226c951000080f5000003c08019cf006608801c1b5b50000608000df091c148018080298f0152c48054086df3f0001bc802a0805d17001ea8801a0801cc900afdc806c02073400340e471400620d9520002402b9b8039c08154d900236080340cba48000c04f320006208021410011e4803608004e10432d080240800f7f004858801c,
  0x11816c003c03cd3c00640801949018fe482361999d80078aa118801e00803c850019a8800a5fd8ac0014080335b000484805423627c000c305dc400b808002cf06b8a48024609ccc0012080244d0038a080080c229000de08001f3080033701167504da0a2d60004c0802d490008e8803608020fb00081c8008080678100583c803a4f17a8003008100f100082880540807a9b0002708002080045d07cfdc812c01972c00100f387c000c08006231758b4801e03fa8000420801a4d001764800608103e5000390801e2a852c005a0bc100002408000c508004eb0178690008039de800160829dd90003848066097b90007808002830081c0800c0800943038a78801e01f0ec000608009230cf120803c08005c96893b8800caa1210000c957e58003c080152b002f40801801a610004a080dee3002ac4800a080030578b4a8801404d2c0003c08234d10004b88016,
  0xf85b800785186080022080204700975c803008000653ea9cc801e23d5e8011008c2b80016228d7401b65b58a003b4249438000e07d3cc004c080035f006cfc8054d540d400081a2f1c005226bb1800680800e8f0148b8806a1362240236064bb8003a0810d1b003c5480c20812db50006a0804203020c002a086948005e0b9b8c00600801645105fcc8050080020b00913c801608008e907d4c080080803cdd0041f0802a0804d1b0043ac801e080049d149620801e08002b3021d94809c02c62400480807b71014a64800c080a83b001a44801e088b7f5000088803c080094f005750804c08005ad025c0883c604301400909a803c00ae08006a3008d3080060a98cab00000c80020800c5b014960801667604400e6080058f9aac488012080067f004484804e58299800420800dcd00d024805a0801349006b90801c085993500004880260802c9f003f34800c,
  0x807c810003f080440805b01000f9882c810000bf0c1f38801408005d102b510800a08010e72cf0ac801208000a3213288803c08006df00b3a0800c01db08004e06293400800803209001cfc8030b8efdc011e0833c950001b08402080094901b4a480c648dec0003208006b91c934c801008b4b5d000054802c0c0b7400cc24af3c00241dac6400420800a7f071500801e103f0c001c0a3efc0050080037100578c80100800943007dac8090082464d0007d4807a08025bd0009688022080013308007bb00e88d00ae0478f8001e0808209000444808c080890b00354480100801169270444821807a11400900803afd00368c820a0ba7c0049e0cebfc0006080028d081f5880360807d330008bc803c1e6c44002a787f4000220c92dc0006802fb0001e49b03c00900803d6f007854800c0802e0d077f4c80082a279400240808dd3000cf4806a08005cb00609080fc080801d0010388038,
  0x800101080023309c751000608010850c591c801e042c1800081339280010d67e68005a0801445012a8c80200808df7000514823a09e1100022080163d24b574809c08007d36a60bc801208016e501d2508042080018502c90480ba081f92100016880722da11c00e60800649090d18802208000b5672d748006111d380072019f5c002cb407ac006440512c0032080139101b5b0804e081f4c00b208035710139b0804808009050da8e080360e35ec00a80800ac1005f7c8026080049da3b12880662bda9401000800b2d007c2c80ea080010101ea388092cb1f940036052a78002a080867500093480a804475c002405a5ec011e080008984750083260801d3500adfc81ec08284e10000c480761bff30005008000f117dd10807050b530000818286000168fec44006c0805c6f019f14803c0807dcb00021c80020220a000340800c73019ff8802c08008152071608088,
  0x8035ef000a0080be1448940096080052f01f7e8801473e470003a314c7c000c0801999001374801239798000061975140044080088308008db00214d0048080009708000fb3bcdbd004e08005bf3833c0803c56c0a8004c091fb000fe08119ed001d0c80480804561000a4c843208382d50000408162080279b00559c8012080f2ef0068d8801208e079700001c804c080392f016824800808013bb0211b4819608058d502ad2080061a96dc000608023590007f8804a038dbc0036726f38000408001370219c0805c080038b21e5e8803a08012471246148012080930b001590800e6c0514010c056d3c003e080266f01f4c08028080cf89000570800608004e1015c0c81040806c2b00d46c80dc065f7c000c4f3dc400da08802c900002880280800287015d38832c567a300024024d5802d60c6154019e080489b00170080660801f51001acc800408017952b6194800e0410b0004c8305080054,
  0x30234000c08016e1016ecc8018081214300057c801a0ae8f8003a083655d0005048038080307100133c8046080024101ffc8804e0801ead01608c8014080034700f7648066133e280012080047f038ee4804e0800b7b0077388004080065b299ac0801a08d3ec00960802d430006e0812008058bd00c52081e408016ed09d9f8826a080060737eccc82e80570b400f62fe158007205eb9c0056032ac8000c0247a0002e081d4170001148098083b783000064803a0803b03032760801e7d892c002ad4355000140800acf0016a88048080031314fe78800602c94400060802635005a40801205312c00700801ec1000fcc808c661de4003c0a27ac002208005650a3428800e25870c001e0800fe900e23080426bb4b4001608000b3025620805c9556e8003c080013901439080b208001750955ec8170ced05c016c060e9403e0080a56100985c800a080416501d94081a0,
  0x80003545cfc0807e19adcc001808000b5022b6c80320804be3001df0800a080162500b334802a08004bd9670f880860e70d404480800f4700954c8116080243d001d808022080017f0392ac804408000a301e58c803c080bc830001cc8004025854001e4b862800365c70fc000e08401e3000590806c080050b004b2880e8080006108000ef0dfa8900060800ae708f2748264117984007808000ad01c3a48032080055701ca2080180800de701b6d0801cae84d80042080017b058e9c8002173ef0001c4b9dc8000609581400bc08001af08001c10140450012080009d1344d0801e019b2c006612e858002a0800e1d02b9cc82b608017bf001308825e08072d901434c80504d174c001e0804a8900cd90807208020c50068bc80060811c5d0008808022080095500fe34800208000831109188040080003d051eb88068082560100008880603d4098024a0802bbd01674c80620801f4b000a10808208079d501182c817c0801a110f6c2c8028,
  0x406270002808029d5037f2080ce08666d1000184847e533028000e080094f0327d4805a7dde6800240801091036b30809c082762b000118801c080009d08000b5566b81003608f8bc0012444f3000080800c610011e0802a027bb4000408005510d71b4805404fb6c001e080485b00036080020802d89000c1c8112680a78001e01eb340050047c4400240800dc900224c80762f7be8003808003290250d88006039fbc0064080009d685b3c81d008046a904ccb48102024c80004c0800e1d06dc9881924197cc055a050ff00012ac8be4001808be7400164f6fb0002647dfa40028bfd42c000c0801b8300761480620c4768002a0e78b40036251158004008049450041b8807e080707500a284801e0802d4d00e160807458c3b80144080283f008d7080d80b2a80018604d014007e08004d5036a8880161602840006,
  0x2c049000020f242c0028080631d0143ac8008080c3470002248004081f349000bac808a0801c4502067080300c051000ae0800029080061f0996e5010e08008ad00862880ce083284500056c811208ae4d500001882d808001850a3408800408e00b700006080620eb05400480b8a9c10000048454080003b6cc06c802a080d69d0057f0800608007b5004e0c80500800167036e84802a2afc5000280800047040f808012a93b0c00020801aab081548804c0cccc00066080283d00837c802c080152b009be480460800649010b90800e14b30c00d208193bd0001d080de0406b401cc0800071b10a4480c6099d50019a0800ec300bbdc80d60365d00008080189b029180801808004095ca47080060e2144002208024af0042008036207f6c001e0802a2f021df8800c0804cf300744080a408141b9000b08822c03a7a0021e0802e370195bc800c045c8c0018048e8c00520801d8708c3e8802a027174001a,
  0x10040000460800277006edc800e0802fdd0006f8802e08000a30600cc803c86b35c006c080e2f300327c8002486278003406954006a4080394d0005a8806c0489e0005809567001b0080a309000c3080300803aeb023e50800e080a5a90055cc802a3b1f4000060804261050dac801c0800101078bc4802a02578800cc0800821001e90805008f58fd000010808a01c48c003010c91c000a195f780008080311901017880068980e4004e0860d39000070802e09aa340054031374001e8325f0000808009894b73a0803a09c88ff00000c800e2475d001180845c8300036080380802fcf0013f0803c0ab18802ca08015f701bb54817401a1ec00fa03e5680092575bac00c0080244303ecd48384094e7c008a0800251007328801c0829321000390803608c4c7b00005480260836cbb0003e880580800d7900d7e8800c8522d0002a080312d035ae48006,
  0x8894b90000988010a9ea08000604d634001e085cbff0000f080020801f9d000d0480c6080027700eec084421331ac001408049e5011ef48162083a643000350801c07414800023b918c020e080079d710e0880080800d2d14bb888034126d80006c080008302ad9880200801529000cf880220cb004001e080092b2cb7e88018080335f0011b8801e0808ab500048c805401dbd4006e080d48d00153880700809a57000498818e0804bdd03fb3c807e0800017080006b5fe40101860807ced00f69483b25b5d50004e080f1af003bdc80140d43cc008408008f9009d0480180800b57005614800482101c004208006a300781880062fc73c008608006d31d921080340d4e680012080300d02336481c222d4600018080266501cdd08002080022d24eb34802e052350000202ebd400780804ab1002eb48042080026b0cf298803c01d960000c03b99800721fcdfc00fa08d0f00038,
  0x84b8ff00023083d80807735000200828008014b1009300801408107b7002ca880060971c9b000014801608300df00006080303e01c00014080002908000e9ab4ac9003a0800be117112c80ba08003f511fbb0801e043bb40074427c3c005e0f387000080800337057c4081ea0a0b3c002008073e700154480180809c4900efcc80223f8ef8003c080229112ccc08080bb8140007c0800c410014888018080035901dc888020080290300110880e808001cf08007e100898900147022600064080626500040881347c71d000d00800745127cb08074b037e8002e080149f32fd0c80e00d49fc0288080062f0031fc800a9d0848000221cfbc00400809631002784807a14ee70014208013d90063cc803c080006706ee4480ce0632d800c412423001987678e000020801d71046bdc80c40a0cbc00780800a49089ea4801808357ef00057c8038a2bb2400fc081cc79000bd4819260dca80018,
  0x8b64650000308006080009d0289ec8048750eac00440a819c013608003471be400831a3f573402983e69dc000208b76df000028800c08008e1004580802e120ec40078081284d00063c8006080084109ff188008073a68001054f19800ea0e18f40056028dd8005a14a2d4002e08029d700076880123ebb6c008c08001a303124c808e08d4d2f000030803208141d3001a6c80120806c5f0006c88030035228006601a6fc002e05a90000c008001b1098580814c01a098017408039eb0070008300041e0000ca080260b004a948030812154007e080042500903080507e34d0013808011a1001400826a1b8edc00221507c800380802aeb000bf8802a0800841001d74801c08009ad003e64802a2c7888001e080b3e1000474803cbf31b4003032a81c002c0be3dc006a0806f4d0082f8803c090120004808003970532508050,
  0x8026150015e4805a08043f9000468801a3e9c440040080015b0f07d4802a080020908d540800c08482930001c8801a9d9f9c00104f1cf400080391b403c60800989014378807e0800481299fd4805807a5ec0066131340004e081352f0016ec8030080137b002b5c803005af6c00020801381022f6080a008192bb0001e08044080055700ef68804003c288003008b0c7d00007881048fe3f0005e0810da7000144837a1000293223180805407aa6800541bfdd0000a0373bc0026c84fb0000c1dbd780034080085d0042f080600bfa90003c080254b002238809e0800e3b004364805e02d06000601349a001b8081770005408086410009988058080091d9eca7880504f4d6800ae2cf50c009c220b8c000435c2d4004205ef38003c538fe00212700f1c006608008bf2cb250802e2c97fc002c08071150026bc8016,
  0x8b6700016225324000608007550e6e38801e08051df004efc8062080021d00fe48800632e9cc00280a8357100000c8038068344000a0800be98429e88020175a0800640800859057570800605736c00c2081b4cd000880808a080006508001af20e9b50046080010f04416080260806a67000734803c60bd0400a608007c90065d082f6019b5c003008000ad06953c801208082bd013ee0800608c7999000034804008000d302becc805a02f820000c080033b06b4188054031b6000568223dc006c29d5cc004604b15005f40800cb36da83880080803e63013498801808001250164c8c012080187f03c0f4801e0831735000148800ad70e2c001e080010f00d068802608032ed078244800a0800c25011f58800208180ef000d6c803a08009a309b0a080020801de100b12c803a0817e33000d98805a07ca4c002c08024dd007bc480d814053c000c0912ec045633a20800c017df5800d6,
  0x814f450002b8800e7f043c0060a5a724001004b99c0008088fb4003411ae04007a081b451000340806a0800a7b01a9348042080b005006ca88056080467b002c74808a9fab98002e08001af00e34c8038080570700597481a201a4480038067018004c0278d000a8a4b440009c0800d8539c108802c02d6b004ec080044f00e8188042050134009a08008ef0215a080560be42c00c6080038f02b148806c0800151745c7080163c8d6c00140800b57015424807e08001df0ac240804008007cd0324c080300800cb500e6a08012080ea710002f4803c0800139020a84803603ba780042080094900ae84801402c56c008477ee9400760329b8000c080006b08000e9185a61000c01e82800782f38680030ca5eb800140803b5900e8d0803a0803d030561fc805008004c10a72e48112080684b007a28808008004fd0bb7d8809408077b90037b08342103fa4033e,
  0x2b83c005608026dd000d90803c0c68a8001008041330083588030081ad190002e8800c080042dcb0640810a08f198d00001481180800da300245483ea0802fcf0962e88102031d94002c08001990287a48012164768001e08072fd000694803408424d500039c8012080014b0b9a60801a8d795400181455040024963794011808004bd0069e481f40bcf20900000480780825c91000c2c800a080020b18e568801a88fb74000a0800647003330804a03d9e4002870d0340036080061732e68080920819007000c8c803c0c86c17000004802485b5fc0024080102500b02c8028080019901ee4c80081076a4002a0800a9f002c60808443d9c80010083d07300028880021c492c00340800581130fd48254271bec014405ea2c0100026a6c0078253d1c00140800c6d0720ac802e47fc2800440800d4f00f0e080165cd444020408004d5c9fe6482a808039bb03a5d4809a,
  0x8002c5422e00810e09ea7c0384028d8c000a080008b076008807a024a7c002a08000f1080011b03ff8100a0080260f002640800c0838e03000738803c16f1100032080133701fc94802408211f700067c8058082cfcf000324801e1000049d39c988054b71d1000600801ab10034b08002c0c3bc0078080877f00292c812c081116700017c80d00803ff101adb480661ca59800fe0dec2c0058080110b060f848042193068002c11a9b00028080020b07a5e0806010aee0006609a59c00020308f003dc084da470003488108080017f088098806008001c915556880ae0800a850122f480420800337006798800830c238005e0800199071814800208008bf003c88806c04e880003c0806e93001078800a26f16c009802b6f400060914295000028805408003fb015a30804e08cb34003008012bf09c37480340800a93002eec815c08002b300cc9c80e6045448000c08007610071b0800a,
  0x8d226b00003c84c8080048b03addc801aa0b338001208004eb207e74804008008ad6cb4e480d40803f5f0368ec80423b4ea8003008135890001d8800c0cc8800004049788001a0800a6303c5b4803604347800960c2fe45000004801c3db57c00140806cf5006f448042032738002a08026530021ac802a6493a0000c78e018009408001850800683010621001408000a703d868804c0803c6b0011a0805008004b101268080cc01b3e804242be3600012080074b02808c808613e41000460358140230082f21b00036482a40373d400020803e650004a8805a0a2a4c002408016f9003194803c080260b002474800613c2b80064080002906db308030080325d02f13080120805a2f0036248026093c73b000020804608044ad008e748032080bef900089080be08016eb0807fc809c08004191ffd04803804f20400c0348a24016608006c5b3cf4080f00807b1d01086080ae0eb25400c2,
  0x8001b700c054801808010c90166ec8006053be0006008ccdf900006080080804601045070801cc4aa18002608016e10010e4803408003e5104c94800808269270009d480220802fc30095d080240335e8003e0803a2b00afdc806438ed34015c03c24c001a08229e1000b9881c204024c025e01c4f802d02010e8021c081e3470001408016080309103ec6480022f33b000727698ac002806414c0018115c44007440370c00180801591000b6c80281000043216384801e0829dd10000d88008048c88004008005fb00607880123fbbbc00420464d000ba7a7f8400180800061aba0ec8006080283f01ab208042066bac006c02eb5400fe0802c590514e8801c31e930004a0764ec01cc08014a11dab34819e0838b73000468804a0c18bc001e07bd2800a60b03940014aed2140034080074f110184800c080003d48ca8c806c,
  0x80348b01596080e4082a7b7000408809e08c2e4001c0b0364003206a00000e8098df001803571b0010213722c0030021174032c5f692c007808000831f53bc80342128bc001402485c00462d04f800320933b83000034806c0cba2dd0000048016a8f300003c01f2180044beba00001608b4c4003205813000d82000005858ac0805a080088302c59c803026f90c001006f4a4002420900400020e23c0007e082425d000724800c08000bf033b6c80180393c400ae0800bb7091ae0813808000fb279d908076084149500045c806e1385d80072204f340028080240b002b44801403b0fc002808000252404a4803808004cd0063dc86880747fc00087c7c44005e08006490041708008080080fae36208018080c3d3000850801e2678b400360800ce5024ae880dc0328b0002ac499ec0030,
  0x29bb0003c09c4ad30000188018c82d58002a0801c810371dc80060d8b58003008fb867000048801e080395b02a8ac800c0704f402300800139011d64849cbc47ec00440821b4b00064c807c0802b7b0035c4804208000a348877881920800af1005154804e080010d11cbf88002083c49d0000648066050ae8000c0858f870000708010bc8d10000c080009d1c95d8800c080076d075960806e080581500c53c807814308c00f6080085f07ed88801c080ca9d00819080065e5cb400080807c7300e80c805208035ef00bfd08014796768005408052c30004a0808e080027768bb5481a447b8b401760626900076080136d00a32c83680df31c0112080939500051080600800f25001a10806c1a02c8001408036f70009d0804c0493380018d2d0c8001aa1ec0400a6080082312a1e88056081c343000884809602c290000c1b5f980016084f6450000cc808c0800bc30de70c800a,
  0x12c924009008038d7006fe48068080e507004e1c84200812121001bd48010080028116038c80120801a3f10ff38807a08068ff00871480820800d2b002490801808000df024960801a0c95cc0048080444b00fa9480760801fa5019f5081200800d8b010a70808c081adf50004288054d140d0006408d011d00001881c208052c70006fc802a080dd350005d0800608001a50800313008a85002c030e74001e08328d5000070801008007e103d5908044080357d0013e880180832869000148804e27040c006404c6bc007a0d49c000341a6b68006e0800d79002be4802208008e10e5818807204b23401520800107080026b016c1101a204230c000c03a2b401d608000d3080044902d119019c7a4930001e08006b9010a4c807e080135d00ce588002080076101b0bc803401f71c00f20800c7300194881900800f3102da688062080413300119c80c001e1c400120818ce30000e0800606b68c002402642c0006080002f1673808148,
  0x801ab103f2dc803e60bc80001c08471610000788084080006708000bf1218c100260801837008e6c803c6048ac0046086010011608000e50475c480540807a23004d8c800a08000ef080011b028f09003c3f8f10001431f058004e080c665008da480221013b8000828e4b8000c123e2000c408025ab0007f88062082527d0005bc80603dca14000a080069d0a4f40801454e6f8008ab7a9dc01de080012500f25880720815d4900044480300990a0b00000c80141959dc00be0800b2902d360804e01d04c0126081ec43000f1885600800527033ce880fa0803f7d00972c800208012230140c08016080a7230098648032080254f007870803c08026c90057e8806a080262905b98c8030080131902af3c801406ea5c003c0806227000e2c8028080f2ef001b9c8140089414001e08005fb17b778804808002bd00f028802208000d3017e1480a887930c000808016c307d17c805a075a3000e808033d30028e08012,
  0x1ea0d4001a080012508006f700d6e9001c08060bb003d508024080019105e4588032080032b006f8c80ca02355001ac088fa650000e880a608001a500ebd48254080095500655481688e05bc00b408001672d5f3c81800e9a4c000a09cbe80018830328004208021590009b480140c3b5c0064080ff1d0015b4800e0801d5300275880220801e8f000a748060080204d000e64800608009eb0af218806c08015052e7a90803e1b97cc001808002510d5f1c802802f424017409fc5400f208037df0145d88064080021d1a94c08080080001d080006b4c52c100c60812a5b0044ec80f002447c000ad0f44000143d233800a6094567500002480060805633004740820c0803d0d00d1788036080025906e6bc81a8080a7bf00197480620ad0980072172abc009a080008b08001af10cbf1000e08000970689a4801608976a90000a88018080285b004518804208008f900b2ec807e01bcd800cc08001c1112500830808017b301135080fa,
  0x8001f3a5bf40804e88c9a4002a08008e907b93081f4080024133f9c8805406ac4002bc01fe18002408000291860008018080006b05e3b080600800ac1009510800e024e0c00b208001853f405080141324d800b2080222b006144812e08064850019588048b436f8009474b05003020a3a6c002803057c001a08004a329a508800c237cb0001e080061103f8cc80040c161400bc0802905001834804e0802911021688801c080296f0014408024049f380014080071343bbf08448080802301194080205bb2800028080949f000750800c080195101f7888026ad22a400a00802a8300578480ba080023b788f8880ce080292300131c82400cc394008208015370034f880d208004cf0a0974803208004bd00b950804046b5100018080022d7bef408024080e9ef002b0880920cbdf4001e0804a57005168800a082009f0008348080664a8c003408002a10b5284800e0803f3d001f008022,
  0x381a800720800ce500e4b4805a0a75e0001408030c701a18880460809f95001c74804a03279802b80222c80378182528001c08000a7022b008018080ffa900015080120804a6b000ffc80060d8c6000186b3130000c080032b080042d0186a90018080013da144088074080018d2d8b4081aa0fe95c00040803bcb006c9c80fe0811b810015588040b1f94800425e788c004a02bc10005808016db002760805408028c10b1b8880140838701000470801c08002e7008e3880780325380080080335f00e85880180804c0f00e8b886360801ec7019ccc802208221590002288078167dd8005408014e7000f30806c0314e8003c0e3b2000320801a7d0162ec803408091bd00374480140801391070f0480ba559d18004c08129af000720801a08005950037b4801c0adcf400020225b0000c08094090008a8803c0802b31031ee0801e080187d044474801608005510034388056080edbb0045c48046,
  0x51840800161ba0d40012083d7801382a3468000e080229f000cc480240805261026cec804203e3f001fe63df6c052011076c009c08021f5003c0c80060394b00008083b1f1000620800a06d0d4002408011f50020048048089f1d500003c803018ee8c003636bc28000201fed4002eb279880012a8fbdc00422795a00032081c85b0002b480122889b800420803635005c0c808e0896d5b00007881080956fd1000018806203ade4006c435bfc00361dbb2000c6626a9402c2191bb0004a5dad6c038a080083f05ccf8816e0803d730006ac80360801c2700dae0804001e8a0000c6a2588009c05bb30002a080e73d000144800c0802ec30044048036318fd8000c080009508000c504902100123c25a400240802e9704c8848006136cf800362896d4001a08095bd0014c8801e08dbbfb000014800a,
  0x8003350154d480063063c0000e0803cf100165480480800ec317737c80288d9c0c000810000590461bc807e080469d001958800c080008908001cf05eba10030952dc0003408000d303946880509edfb8001e08013f300c29c804008000892f5b6c800895bff4004c080220901146c80f00806c970008dc8002080003b080008304c13100280804c99005be0800c0800cb91fc338801e0a2474006208001af08351880c608490a300011c80d224c75800a20800ab53feecc805a06f0e0005e2ded84003608001753aa298801803db48004e08018eb002f9480140801b590db1b48180103324033a082023900087080480803ec3006e4080123c882c00bc08043930004fc820a08004cd6dc6d08064080e22d001248804e080035f35bddc80329833c800640ab600001a0800f67226444806c060e9c002e0ff108000c080057700ac80804808011470010b0801e09cb7c002a39ff600036088b3450000e4800e,
  0x2bf5400a20815dd9001210806401c2a801b20802065003ca48070080207d03c834800c01a7e4002408055d900eebc807e09fdc80050ae6b78002e080b5bb003174800c08a110b000084801208019c704f650800c0904eaf00004880e6885d7c005a1c9888021c0c6040004c01bb880018080011503823882f60802e3700178480040807225002994805a098370003208000970476cc801c080061112d35c80fc0801c2701cd1c8008289174001c0d3af40048230e8c0038080094f2e47d4803c628a0c0016080364d0004b0816a0800a7f00d0f4802408016a905cf3c801008014cb16260c800808003fb0051ec803a08448330000f0800e0800e35001e34801e0806b27007d48805e080003519c25480ba1744380144027780019e03b54402b801e81c04280601c4000604c4980034080055da1a63080080801b73000b00800a08337190002dc801a08007cdca81588076,
  0x2431c01800849f4f0000bc834e08001af08001f3026ec100c60800bb90016cc826e084f76f0001c8808c0bf9c000a8575b3000fa4fc3140008424924000a08004cf00f9d8801405857000f00800047080007f0ec63100124d53c40010080602f000f54802403fad4002a12da10000c080045500f3d8807208036bb05da8c8018080129701c43480c0080ac93001d9480440751e402be0800cf70058408154080107b01f69880e69be56402c401bc94006c080013d0303f480fa5031d8000c162ae00042080008357bcf480c8186bbc0036080020b08002a502cae1003008125b9000280801608046df00993c808a0807f4b000b4080720817aeb000f6c801a15d3a8001ca905f0004abc4644001c01cf5c00c61d0d18034a25626400700a73f4029c1085ec000c0800277328e74802a0800853073b8080060800dbd0012348058083945d0006848024085718d0000848044,
  0x8116e70005c4801286e5d8002a517f2c003c041f4c004208064ab0003488018c3ee3800540b1a2000960807c670002c4802a0808e790005a080782ba7f00030afef3000660802047005514805a08006490121b0805408005d58809f88032bd4bac002408201ad0010cc803a6cb14800380801273002d088130080159b14fd18839805abc8019008023f9016de8809806da3800409453d8001e07b654004a1dcaf80040080694900277880302d39a800620e79340054080834d008f44811e188d600066080020b3cfdd4802c08128a5000a1c80cc031bd40022080ca37008d60808008007cf4d7a608018080049d08a2b0802808000f149aee0801208034bb042d2c801a09f6680018081508006a44664c00320800f17010f608022089f7c007a5830880022080a2890036fc80ce0723e8002808167270000a8804a0806b0f00263c8024,
  0x8000896dc07880523fd29c001408020e300172480600e6d5c00469f3c60041c080326f001468800a08001cd07b7a480260f2cd8001201b91c0004080d5310057b480a2080436900724880780803b03001e18805a202ecc02f614b3a80030646b580036080023304526c80243e40a400306040cc0018026af400b21c5fc000148e87a800580800aed0457f8807a2c11cc00b208001bb0c17d0802cb3c8580012351b140064077b1400547d73cc0092020300000c301a08001008034c90005b880249d158000ec0243880016080028317720482880801a7b0da73c81ee0a0d20b00001080062ed54c0016ac0818006e08000ef47e5ac815c03c71c00d2080cc2b0006e081a4372b48004eb1ec8c001e080078b1c7200807e080033d027bfc81320834ab90000a0806602bf9c00122032300022,
  0x2fcf5801b808062db00d0188028083f58001209d314006208001cd080062b00c401007008006fb03a3e081c4148f2801c85a2ae8000c080135703c550801e0802af1000794803c29a3c40036081564d000310800a1f074c002408013ff0045248030080024100c93c800e08008e10045f8802e08000c103bf1c804202ef3800300801369008f58802a081bfe3000804801a08002cf005e10806455b2e8003608108df00303c8038080092f193d54805218cb28008a0801cf300bf7c803c080110b0291e4806e0800eef078c80807006c12003624f80f4006a1a5278007e08000f1450204808c08008512f461c80780800133080013d02ef55015c0ac984005e038a30019a0803eef0022f480ca6e7768000e081dec100043c800c0795f40076080043f13b318803e25655c0046080020907e720803e082fb8d00005c802a08746830000d0800a7cd07c004216456800080805e6900e9088018,
  0x8fa640150080009508000bf09fc650136080380500de48803e0800119025684800c0809e81004724802808000e90800251029485002a7e06900012b67c840038056f140036080334106e650802408011f5001258802e08041bd011c7c808a0801cb7012c48803c2713800038081af5f0000b0812608043a900046c8174669e2c00f608153b90001908040080073715ec70808a0813db30001d480b6b1b170042c080033d0bf48880ee08008a500c33c805a0882f8d000078803264c274001c08004d50045e480180800c2500e15480569cc830003c08222bf00062880160805c510005dc80a20808d410123d8801a08081890013dc800c2906bc000a0835b9f000078802a08004cf12ff5480660b7618003c02acf0006c1365d80050087b78001608054610217bc80600800e5d0143ac804e053490003c08152bf000c7881b808002930e36c880521955dc005a0c69300050080022d015c70808a0800da30048ec818a,
  0x806cf50005dc80da080b66f00224082d004df20001604f70400843953340084031a94005604aa3800465a87b4000c07578c00420861e85000030801a0800e4b00156480c4085d7c01ac02f59c011e043d40009209da7ed000014803605c110016e08008f900a7bc800405586c0024080001f08000351883650030080010100eb2c802a08164ad0002d080121228a40020081156300071c80ae08000c1185c50805e08001510569c4801ea4aaf8000c0800427384000800c08337550000a8809e08016f7013d44801e0800cb501c9d080165f6214003e0803c65006968807c1399500036080867d00a59c80fc08001fd213864800e0808f690001f0802406c65800400801a51004c38805659274400d20800bfb039728836a08000ef08001610e4745006608008279c1b48802c080118305e840804208006fd0741bc8028080052f005eec801420266400640ae5c401803519cc0044,
  0x20c1800b80fa9f800d40801c2d0bf450803a0803f590592d4803208001b100dfd8800a87ca5c001801a8a4011608013bb0d9b9882f8037a2800140800a990110308034080025702788881aa08004ff010ca4802a080000d08000472ad8c10036080179f05abac800e079528000602176c007e05f9b0003a0386c4001a1ec6c80042307f3c0064080048105abf482e80836e1d0003b480260806f2f0003e0803008012c100bcc0804808003df3dee50807e061ff40016080006174f568801408001c100c760803c042fb80066080075501b10480a8080075756d3bc801808272f30000d4801c0a9ce9300000c80120882c0003e6428d400660840fed00024882bc498480002c08097b10001a88078027728005a10ba9c00169495a800862a5c6c001846ec140016c61dd0003602acb4006e0a1d58000a082df650003e480183197c40138,
  0x80443b0092ac806c080038b00a80c8014044cb4001808037df00073480beaca700006c0800425003be8803208017bf034f3c803001a914005e052a8800300800a4904b678807a0804e8b009824816808481bd00037c8010080049d24bae48044590cfc002e318180006c511e48010e7018d4006e5e1810012008178e700127081840800035080041b0b656900020810525000c1c803a080991f000330803608007b52b6f448024080240b00a9d4800e0800f4f00616080300781400064a265e8005404095001080800fef006b408002080e1430009ec80cc0804643005e6480a608008cb0051188258ce6b9800b60804561001174804e0951a0000a0800a85c8c094808c080060d0027ec801c080013d0f4cd4803808001af04f7ec802e0384f000a43ff998018608066970158bc8072080059f18c71880286a102800c208160970000d4815663d258002e0a72740036089ddad0000308014,
  0x80036d0236c4803820c50400b408838400ae080082918ae68802a081c93d0001c48076b72928000608012710037ec800c080070903564c80901afcc40074382ad402502518ec006219a7f800c0080229d013c588012149984005402ece4001008009592f225480120806f610028388036080009746425c8042104688001a08043070115cc806a080170f0186f080d2080012502baac8030ce8824035408021fb03161481ca080045501e1d0809a08a95400080804417001acc804808a53c7000034807e87b1400018023c9000280806df70008408240084740d0000c081380586b0007a08023ef05809c800c08007cd006f948004080006b07a49c807208004cdb0e218806c0800029080003d56a90100303b35e00002cb64ac0066080079d032fb08006080013d01e934802a75b39000b40800053056798806c08001072aba10820e08030fd000c5482d8d74eb400a6080e417001ea88036,
  0x8000ef01287c802a081aa07000fd880321139e4008208009e30025e08102472ee400503bba8c004601c890001208278270001bc800ea8cbb0001e4353c400d208012d1017ad0803c05ff1800e42659d000b481819800f408069290006c0804e080636d012dbc802608000a704ddc8800c7d674000640800f0b00202880aa4ea87402bc086caf1000024800c0800445047a24801a080001f26ce60c0660420ec01c20802f0500089080940800b2982c3c880ae08068ff00305480bc0804061012d3c802e080a55b0042488002080419300c9a4807208009591c9bd0802808003130211808024401898004a080780700c2cc803a0e013003e608321d300067c804009ef4c000e08008a5023f18802832005800380800e9b58bc3880600800f67008408805a39d4ec00460800623002e6880ea080022d00c66c83b64b87b8001e0d391c001c08013370a056c800684af380036,
  0x24ce800160804273000e1c801208002ab00ff7880840804eb5000d50805608002590299ec834c021fe401040882a7700005c800a0843cb70002708026080538f00823c803cd97d44005a025508003aa725cc001808003370047ac80620801a210039d08004113fe800a808184130000a8803835d6c8002208003a91124f480200c5fe210000048030080747b000814803cc9dc3400a6080042d09f5a082d603065400ec035c3c0004125634000e52ae880028253d88004208003550215c4809e08077a70005988114080280d002200805a10da44008e0813e370000f080320801f9900d91c8028145a64005408155110000e4802408002330dfdf480663e9ac0005c0800119080073701419900ae05104c022c080043f003d8c80120803983000ed08008486520002213a21400720805afb0050e8802c0809a910010a080e226061c0188082f87f0003ac82f27e39180006,
  0x80319101c0d8801823e838003c02cd20001c1244b8008c0801609014870806c0a6e88006484453000060acdf401bc08002810162e4800e96dff0000c090ea1b000038801e13a474000a080004f0800097a43cb90068080085301c14880cc029fc0022203970c02e80800449017974800a0801a8708fb08806608000ad01b4bc801a0801e8f005c088028023c58003016db980050470938004009e3e8002a0804ea1006684805008154f1003434807e080c5a10001b881f806c028000408008cb008760808408040b70255a8803e46829c00841883e400400e859c00240bdcfc006e080010db6bd50804008054c5003f908060b25270007e097c5c000c021294007e08000a3068d60802a06ed84008008002830847e4802a08e7d9300002880700800ac10923b8806606621c0348080095516fdf480600800c31001eb48086c4ce700024,
  0x1c3240004e0800af3b1dd848018020f3c00240808e7f00107c801208000470457e8802a088a6f700008c802a6422e0000c080fe050033288028080599900aa88803808000893660c88030080031300f2d8800c0800ad900acd0806608003710234f4801c080d75700021c800e0801541002510805a08000a304885480c408d843f00003c81d001ac2401620807d750004308024161a0800240812e47000140800c1ccdf800ba293354002802235c00240800f43602a24801e5812200014084aac50003888046af490401080800fad60980480de221fa001ec0d7c28001a0800c11015c4480420833877000170805897bde000080d31300012047404003c083baf70002cc81260808dcb00da6881cc01b63002e2257fc4003e2307b0000c01d69800b84a6238006e0727fc002405da3c000608011c32c6b18803408c53890000308030080010d01a1308044,
  0x376a400e40432e4000e0817a0001e0aa414008a080359900a91080be080fd9700182480320800bcb0244f080a06218d00332080c173008bdc838a638ae80028b1b6b800140802c69001fc0807608000fb0da40c80c030b64c002c08004550037ac800a0800059080008b1a1c494002068aec004808006b900755c802a0800b7b0e6900807c15fd6800060394bc00380f1bbc01e41016c4006e01dac8001c98a81000120594fc00305075dc0006133ce0000608015250673a4805c0a1d8c00480802ff5001394805e08001610b36d08002037c94002a08378e900044880a6080105100570c820a0800a7b8f149883840800be908241080020806c730004cc80160805855004c2080bc0338a800a0080036d00c108828808003550133088020080021d0800515012b49000610bf7c000c433064004008000490800061147aa50068c6214400060801319058c48806c,
  0x80a6cd000b10803807ad80005e080b6590009e4802a08001a3080028300b25100560801273446434803c3c224c076e0800c830cb8d0803408022a3052458803608167f90001bc802417d174015219f07000240800ac1274eb880100805fcf00556880500801d5d069b7880c408000b3080013910b1210012aa3334001e0800a8b6d6740800c080abbb002058802c0800f530779b08018081131d0000e08022080187703b01c80144ec48400e208001070153f080c2080c301000764801608057d3000840800e0801543000be480160800bb75a1e78803c0aed8000682aed5000300458f0013602e08c0168080bf89000a2c800c08337ff00084c824c080031d00b3f484700800511002c14802e0830479000588801808002ef005748805a080972500195c801a080089f002c9080301aec7000580801297006900803e08008f91b8bfc801c080e363000474800e08001b10b04d0804296314c001c04eccc0078080234500d4dc8056420c58006a,
  0x49b4580030b9a308004e9fde04002a0829d350000e881727d76b4001463bbe40058036eac0032081ebbf00011886e20800511520f14800808008bd297ee48040080765500063c801e08000950192788050081001b001d48801e0800139a829e48036080146f00458080161181f4000c08053450002ac805a8984e800300801eef00949880360808003010a1c8044226a2c000c5ba834004c080006d34deec80361f67b8003c08e7a0d0000608038473330004e0822163000f1c801015251400bc080008b842f4480960297d0026808001370b8800857c5a64f8001a0801faf001a74800a081143d000fc0800e05f1140030080015b08001e7013d6d003cc0218c00188fff14000602e4f0001c080032936a878804a08067e5001024800a0803d6f00045080301950f0000e0fb51c005a08014330035808100072d80000208003a1da207c8016082b6e50008108030,
  0x84ba610000ac801079ebdc0018135cfc01140823edb000e9480c00802bf900a08c80300781140054080532300129c8012080d567001e788174022050018e64362400461d2608002618edbc0036120dd0001e299fbc00100241d400f02f121c000eb93288000c201680005e080161901bf9c8092050920009c08068e1007378801808002bd007a48801208003a9022cdc80240809aeb004004802e0801d35005d9080540808a4f0019388476c2afc400161203f0000cd18ae8001e0800b5100527480420800c41017fe8801232a5c401fe08002831acaa88048037b18000218da74006c0fbc5c006408006551fa61c8014086cdeb000064800c0801cb70222ec800c080006508000fb0271f5001002ebe4004e08001b100b0d0802062237000ac08004070800527009e590038c9773800100800f47091f388062cb89e4006a15f0300074,
  0x80678501dbd4809823ef24001e08018c1003278807008009fd031ba88038080889100936880d82901b8010e02032c011205db280020025418003ad6e8ac003208008bd1d9620809a09e44ff00000c8056080491f000b80803601fbdc000a2e710000f20afbdc029208008f91229e881ac088d0cb0000a080640800139050e38808a1374cc009c0876b400060c0a8000620328dc00643c345c003815d09400120800a57bdc6e0800a0800313469974801208292f90007f88008082b59100006880660800c95005d5c804006cd7401580804d403cc081c1db000b2c80548bb2b400040800359004494803e089698000c01fb40003a08020c5000ce480140665440028080122900594c83ec080e5cf000a4c8076085df35000030800202458c001805404401180809a5700552c801e02a270000e0814ec7000ca480100db69c002c,
  0x8085a30003d88026a41734000a075678007e080049313cd6480cc3d7ba401880800fb5002da4805a5344f0003a0538740012d749480044278b1000649e1a08005417f9a0000808006d3002210802ab59c04003c0801c4f0024ac8064027b7c006e0808e6300116080640f7ed800b60801a05000ddc804604656000fe0809787001d14813c3b37b40240080cd57000dd4801e08000a70fe010800838d8e000460c44340014073bec00222980980008080037102a14880181cfa0800420b999c00300801ecb005b9480e2092d0000260805527003c7c85e613f3c80044080bbcf001d608076566e44001e0902c5b0000488014081dad70001708006080092301addc80e4119ee400b20cd3980258132978003c08008dd74f6d0800c08bab8002008e1c8001209a3fc004208001c90365f08046,
  0x8005f302aec480ec0800175080092500a0cd0022132a9800020810d0f001334801807e404003416298400660800a31002dc080ce080013d00eecc806608152ff000d4880280444a800de71baf400300a071c0080525c2c00600803167001b6482683000005349b6c813424f3040036080fa0700173880120801e1700114480a005fb2c001202d60000320800dbd15982c80785269dc00060800125013ae0800651c8cc002a446e40004e08eabc0324080785300c98c80120804d2f001d08802408006fb00a250805a08abe83000044800c0210ac003608022e1000ad8802e08001af1e5424800c080ca070002ac80061efa9800d2021054006608001f305728880180800409003ac88030a2a0c8002004c7f8002e0802e97000a8c8032080aa57000898805e080010d3440ac81aa02a91804f40d7cc0000c54f218000c031e5000100802309066ed08024,
  0x80b20100029c800ad0fb78003c3d854000565663b400040802c23014994809208d9b9500002880180820bf1000238801e4e28f4001809de1c008e03165000020808c7b000e5481ae6582f0021c0518b8005c05db2000280a8f900056080a7bf0029cc801e08008830755f881c249604c02bc08087b300030c80120429d8009008011810285d8816e02e974003c0535140002d392d0000a07dd0c004a75fc98003a47055c00740bd5a4009608002bd0054a0802808006f70234f0813a0770b400340800373133d94804a0957a0005e095dc0f00002480b00807d8d0025f48054c7cc3c008808004cf1352c483bc364fdc006427e7cc0018080083f091b24801a0834b3700009880b2081002b0013a480440800bcf0017d4806c08018e5044614805208002e70218408068080060d301b1080360a196c00ac08000c5016b848174,
  0x8001cf66b4fc807a4ea7e0002419c9b8001608004a9010fbc809e080076d0453d0800a0804c15003da480661d607004b008005c97da45080120800acf0015cc80080801e6d10036480cc0802717001e04806a01aeb0002c0813f0d00018880280d26a802940800013080007f238f810006036594001403c59c001608001cf08003770207610014080098f77f4e880280995e8001e0817e7f0008ac800225d3d8000c0800c7307d8108090154fd00090040b70000c4c01d80054029650007808009711999a0808408b76250000288078031da801380e331800f00abc633000008811808329230001088044080685d00032081cc080002b08000c7057fa900446dfe40001002b260001202103c00020833bd70000688024082e7c3000af080b8080cd9f00024080a80804fcf0117f0832c24ee48004208008415f19dc80e808059f5002b74809e08007cd03b30880d609681c005a094668006e,
  0x2e6a8000c515bf0001208053e900080c80180f25b40010080021d46c224806e08a520000c0615680046042e34002a0801093000e28810205f3f4003c0808639000204804441f6540408036a3c0012080006d080015102e3110028080037369ae608008061730004c08006492bc248803208109f7000124806a080178d00168080020800e1d19cc34800a4a3e380096034d4c00bc02f3b4005e08003590390d880440800259010280802a08002e304373c82b28c6b7801c808101890001b880460803a31000f3c80540caee400420800209019c80801208007c305de34801e05202001b2031814017e080234508b8c080120803611019f5c80a20ebcc8002c6f620001420802a5f001b6c80180800e09001cbc805608027af01d4208034953a780078080481d00a7b880080800f2502a3c880a2587e1c00066a7ee80022080070900501c80c00a68b400a8,
  0x80a079000db48016080057700da7080480800af316c68080560804ce7012c7480360800e750786e882140803c970026408030141de0015c080003508000b5bc00e9002a05c3c4005c081d7ad0000ac800a080033db7c7c8804a08047fb00092c82940802467012634821c080b24900068c80c07eba1c004e09065800b806a8180014080279d0007a0800a02ec74002a083e6ff0001f880744ac450001c080550d026cb8800c080007f080061f04e841007204f9ec004403cc4c006a2245800072100003d08000433f1a0500f2080223900a4a8816e0800c5f001f548022080293f00346880187e28c8000c08005656d461080140800d010a6298801e0800665012afc805801c62c003c080026507cf5c80240800cb31e12248114432984001e0865029000078803c1c962000667f3d7c01dc080c7c100013c802807d8ec02d608ccdaf00006080aa037f9c00104dca9c0032,
]

theorem S0 : RSFrame.seg 52065052000000 52065052997666 0x410401041110500555400555141450414451455450155554410411151554555054554514514515454514550115554405511514144551454515411555545544515514140555455554551455550511515550555555445455515554515414515455555511515555541554415455555555555450555155451554551450551555554555451515551555554455555515511455555555151414551455555451455455445555551555555555555555455555555555555555555555555555555455515455555544555555555555155555555555555555454555555555555555555555555555555555555554555555555555551555555555555451555555555555555555555455555555550555555555555555555555515551555555455551555555555415555551555555555555554554555555555555555555555555555555555455555551555555555555555555555555515555555455555555551555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065051991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52065052000000 52065053000000 52065052997666 0x410401041110500555400555141450414451455450155554410411151554555054554514514515454514550115554405511514144551454515411555545544515514140555455554551455550511515550555555445455515554515414515455555511515555541554415455555555555450555155451554551450551555554555451515551555554455555515511455555555151414551455555451455455445555551555555555555555455555555555555555555555555555555455515455555544555555555555155555555555555555454555555555555555555555555555555555555554555555555555551555555555555451555555555555555555555455555555550555555555555555555555515551555555455551555555555415555551555555555555554554555555555555555555555555555555555455555551555555555555555555555555515555555455555555551555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065052 * 1000000 ≤ n → n < 52065053 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065052000000 52065051991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065052 <= b) (hhi : b < 52065053) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065052 52065053 RSData.cov b hb hlo hhi
