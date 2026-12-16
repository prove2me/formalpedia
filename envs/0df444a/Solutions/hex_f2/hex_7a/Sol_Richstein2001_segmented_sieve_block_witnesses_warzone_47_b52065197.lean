-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065197
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:09.801486+00:00
-- url     : https://prove2.me/submissions/cf165338-b97b-414d-a0a6-142d8b95be39

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065197. Every even n in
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
  0x8000ef0b09a08084081e29b000108809ccf8220000c0800dcd06af68803c0802273000c30800c081181f0005e88042033e94002a11dd2000c8080e417000f50803c0803dcf01ecf88028082384f00007880121b0fcc000c080026b043134804e01f8f00002250814001cb67444001e0801247000ee8800208011270e85bc802213bcf000380802849000640808e06ad04003c3f5f940290031fdc03f60803d6f00fd6080dc0648a8001208005c908007cf003c3d00120801b4f0035a08020bc7320000a08000e9080017b15b455003c08092470004ec802c11875c001c31eb04000808002f51224748004a4e98c004a787538000a7c4d3c002a0800b6f07aa3080b60ed5d4002a081d07100173080066cea1c005a08014b70e38f0801c080099b066ac880201e6428009408003df006ff0803e081b6af0000dc800ad971000032194eac0106c20490160c,
  0x800b23013074800c2565cc00a2080042d01ed6881d006d47802e8169378013eba412c002a08019a3001048804808079800120db3ec00341ef3e400360800dab01ddf0801e08018c700a7ac801eb092c8003c08651950000608018080008b078cf08038080b1d30031c0801e32f614005a0224f0002201a394000804450c002a080e963005a9880100db37800241ce84000603ce10000840805e850003d8818208057470074fc8132080094f002110818c674878002839c6780044ad8160000417b4b800300800287012b8880441b2390001002f610003c86ef680440541f18020a080057702b1cc800a08055b10172b0800e6a59ac001e087f969000038802203f0cc000808019ab006cd480042e8714006c0804193033bdc80841c82f4002408002e300747c802c08038c90036dc8010080164516c4ac801e,
  0x8003c701ac04804e0972c00096080025930f2dc804a08006d90025008024b01b4800220803ec5000e9480320800665225170804612c4bc000e082cad7000508802a0809bbd00373c8022080024108004b1006ed100240c442800444eb000016e08004a3005374802e0808d7100214882b410cb20001037344000320813b29000afc8352080023334795882540804043027eb0800a08011d10ef01c8030080496901677c811a0801fff0f0cd8802c098830000c080013908001eb039e69004641321400120802653000948801402f1a0000608502bd00016480100813a4100012c802a08007cd2c0ee0802a08155fb00045c805a8f0b98000e08038cf0006c480160800755132090800c080122300ea18801a080501d038674800608060bf00207880ba08005b3011d64805a08002e300faf080540800fe900143880725be7cc00ae01c0d8029203294c00183ae5c4007808224ef0010bc807407a74c002808d24a900003c803c,
  0x8003cb03999880060c3f2cb000004800c34d62c002a080023b04c8a080de028d9c002808002cf148b848108082e043000b34802008d5cb5000064802a080968f0008f0801e27c85c004c08004b1019cec80200804bcb011774801e04966000780787d0020a44e5ec02566fc930025a0803bb900142c80d80800e2f027eb480460800293037800804802ed10003208003a90916cc815c0800049058e5c807e1cff880082a9df64001208a70510000308002080074f0162dc800461f2b4003c020ff4005a080068300ad58801443e890006a0800eb904827c804471801c0024329a2c00be08004191c7430800e20109400fa0f68a000380800853552f10832e0979d9700000c8042037fb0018c080047f00319880429fecdc015c07a2a4002c02c67400340b238c000e080005908000c526d82100a208016f9008a3482fa0803be1005498803c08003df021cd0800a,
  0x8014a1004d14802e080049d03e19080380806ef900af0081600801727191340809808000ef01745082a60872bd100002c81e604e118002e08003a90052148032035e8800040806fbf007050801e089d69f000084806604c068003c08003a100be5080120808f2d000fcc8002054c6800a206af9c007e080321d00360880100441a800424d1534011a4bea300026080577d00042480580801e1302fa3c8002301e700018080244d03bb408004c19ae800980807f6100fed8800a08006fb60a82480cc16959c01da260928003601aa3c002608020b102585080700800d79008010807808008ad00ff60832a06d6a4025808002570e1cfc803008007cd001cd4800e0800b6f0027a08006080576100035c801c0804c0f0169bc801e080108522b06080141d99d80004080398b00243080b6037edc005e0800e4b0337c88014080045548bd208054080580d016fd88060080249b0008c880102810e80080,
  0x3be4c000c088764900013c8018068c0c00c0080050b002e548040084d90f00011480f80800ae51ae984829a08000ad10d1e080e20802d43000cfc80ec080038b00701c806408004a9004524802608007d3004b1080a23cac6c0054121f54002201d1c000380801d9f0136d08006080258d007bac804608037f103b0888032080020b50698c80b808006f18e72d480300eff3400205bbf64006a0800c0b329f1080ae01f0ec00d820fe2c024c060c2400322443580040080343702a4c8823a01e15c026c0c0144300000481cc080374f03bab4800c01a79c00e0080801d00c4c4802e080341b000b10800649e59400ae0806ee30021d8805095da28001e7f0fcc005e02df300002080033b02b3f4801e08095e3000230803a080098505d42c800e5e7f00001c26365800d47cdea0000a03ddf40044080eab3001a2c81080800685052b94801208128e1002ed08042,
  0x23a5040146080f859003b00808a5caf4c000c1da1fc003c083130100038c80280804205000774805a261fa800120802f0902bddc80060950bb300001880240800ceb2a85e0807e081bdf70001a4824201c720007e297f94018004b70403061ff4980028080014b059598803008001f3bb01e8800808031390020c88004040e9000f6043164000e032fa80016080122306ac2c800626b650001808014cb002160800e080116f002d94802e0802d71000558805a0804e2b00084c80b4080259f005994819a04c2b800240800269006950803a08000bf09435c805a0ae25800060800ed153a15c806208048f7000458800608089d100c9ec80de085733b00019080ac13f9f800421e2d9c01b050be3c02b208069d3005cd08008080433904b620800c082204f000cf8804e081c39d000f448022088938000607455c000c08005110032dc801202eda001800a3ce000aa,
  0x8a1040018076d0c0048782474008a080029305eec8801c05271000120f519c003808001e718ac9480c60840e4f0000b08132080013d08001c102598500ca0462a80314080080519a750802e1d382c0026080754d003c98800a05c3f4000608340ed0004f8800c08000b308003df0168f10072080dfc300294c802608004ff43dc00814a022ebc0076080112700258081860800139080032b026d55027007d18400140801aa700b17480045ce43400360e2788003808341f3000068803c5a0a3000ba08046a9000fc480120807d090003f88066080138100ac7c802808010b1008724804a080050300d9e8802a0800989c41ecc809a0803fd3043a4080a408037f30426b88354073910001cb0aca80032023354000a9c08a0001e0800337049fa480020802ccb000aa0803a10581c005c080004f02e1bc80fa8163c00078080fdb7000870805008005cb00e3308012641b4c00ae427a9001d2,
  0x8008330045c4801c0800fd90a7e748038032504002808021c70bcd6c82240224a4014a0e778800280800905492eb8801208690d10001a4800e051da8006c080353b04fd50801c081d7bf000168800808010250bd15884b41f38c000020f2e1c0078080033d01ed6480607ebb34005a08011a1213fb8800c2ac7c0004616c35c004826a684000633fc48000e0a509400587e43ec00d21b169800480963715000018808a50c574007408001bb01f76c800a130368000c020df0003c080501d0073c88026085abcf00004c8046501a20001e0807b4f000ad48036be2c18003c0801ac909540082c62fe264042685f2b802b8080017b00dd188052096e877000024800808667ed0001cc805208002c50800599010ce1001208015912de48480540848ac0036080083f6036a8802a083602b00021c80362e6a88001202f4fc001e081682b0001c88056,
  0x8185170005ac803c19feb4000e12af30002a0efd3400720802a730006e8800c295b8000520829ef1000354800208000c7035558808a08007c3003f2c8082b997c001e6080e831002f04847a12c60001b6080038f602f7c803e0804a2301ff78801c080021d889c2080660801475006f848050075e0c002431cc3400720214d8003608275f30000c4800c0800277009074803008013ff000cec8042080098900206080302bee80002408008dd00582880361ce844001c11ea7c00027088f0001c0d3d88001208000530940a480ea08026dd0e4360831404b7a800c008007d3002488813608021fb08cc7c825a0800af108751880a6080008908000c111529d00b680f3200034abbd480050024d5800060446ec004e4ed3f00004080ce8f001b78800601a0c40072514c3800ce1a948c00100800287a52f4c806e029f20007c6217c8003e,
  0x825e1900006080b036c280003a08000a718db54803e080253d0204d08082080813b005f0484640801a2f0a7254811e46078800740cfda00106064944006c0802ed308979c82101b7be400540808a350091bc80240803d0300da4c803e080e159001e508048080bcb90023e0800a0b832c0008085610b000064802a0ed26800248f00600006080458f00382480ae0800c0758ddb8803c358300009cae347800120804f07003814803405f7cc001208038d5002fb8809e0800e59018394809a08002f9021b5880061f2bc40018034f14001e080007f08000d361af11008c09dd0800a6080207702b76480e6080617901cc0080b439a9b800f0039f0805640800e9b0016d0803602062c003a0800ad977601080200850563000350801008607b70000f0806c08169ff0000a8805a12360c00380ef5cc004c080076d0e559c802008021f508153c801611fe50012008165bf002eb08006,
  0x8003711a6df4806c304724007808152050001f4801669b208012e58349c004e0200200016080125f00140480a4d0d99c0004080035924c1a4802676fb88003408db7000420800709008ff4802a08010852feab880080811fd10000e880100221b8002450ad2000300801faf0084c080060928c5f00000c804208000e3361050806e080454900067c804608005936641588104086508300014080c01fcf40014a08000ad0192f48246080063d4daca083ac0844c89000048801408006d321bf20801c3dd5c8001235b074006c08072b3008484803608002dd008a00801e45413400c60800d0f0d29d8801e02808c000c080334700318c800c0800137556c148008080a1ed00050c80420801021005bd8801687bf040078107ebc018608001917d63108080057b50001808005bf5a84a080469a31c400140ab3d4000a04fc98001a8054a40022776a600060,
  0x2ab680028089c95b0000188002a2092c000a080109d01806080540803ca70199c8803c08002230417c08030080010f00ed608044053b88020a082b08500013481a40801b2f00ead4863c080006b030f748048080544100c364803409ba6c001209b2f80012112224002a0801b6b033db080cc080086920eed8801208007d3005c7c803e088b2ad000088802204692c0036081054900049880062a3b1c000e0800bc30789a0803008026b3010b808004080010f032358801a2a277c00220801a8702d90080380383b0002a01c88c0016080015b06e2b080721fc16400200800935285e7480760808ac7000600806608000d308000df550f15000c0371ac000c0802c9300aa1c804e089e5010000188006080004f08002390b553d0002080022d4a72988070080133705c92881101747e8059a27578c0052bdfd8000180800fd300ba30801a0800a3900eac4801608004490141f0800c080e80f000108801808008c3002598800e,
  0x1c908003e112e9406160800649002760803e08029a7004294800a1119f0001a0800095086b048010082345f0001ec803207f708001c0801b73062e2080b0034fc0002a04d3b400cc141bfc00900804165003cf48016080ff5b000258802a080481300689480b008bb3400180446840030048544000409870c0054025a64009008000ef08000fb00ec95005099ee6c00588bdb5c000c028a94000236b2d8007601ca94013861e1a400063e9d60002c08001c901d24880180801615002c68800408014b7013770805008275006ba3f47a401801d0a94004cc4bd2c000e6a1848007208002d7068b4c80e4080690b0086ec803008096a900536c8004612e1c005a0801a2f0a5180807a080107300275c80280202d400182857d4004808002690fefc480665d36f0001a3344e4002e08001f300b760802c,
  0x4e42c0006080071f0025f8800c08018f5002a0080660801d750028d4822e12a2a800560806e950177f4809a0801319011298818e03931400ae08033eb00c88080ee080034702dbc4804809483c900000c800e6b1ab8000c08024bb066ee0800a0803b450339b48032a102480046080006d080023b02f725000e0813dbf000ac08012080040fd9dfec803a029b08000849ec68004c080006555f980801a06285400400800aab2a7d3480b408028db00060c80d20800b9b0383408356080a57700056c83c605856800401072680006080550d00e4e48026741c50006a023274001a0800529005008805e08e1139000054801e0800a1f002250803608777e90000fc808c08008e10039a480302b297400e4226f94006a08895570000908008091bcfd00002080a008c254f000060804eb9c5bc00081b11d40004080280d00dddc804802d0cc0030080122b02e85480420805ba3003bb88018080aa8d0081188120,
  0x8a237800120661ac002a080090501e590808a087e89300008c800a08015b500d818816202654401dc6b6cb4010608000c701dbe0808c6888080034080032b021c608050080046923e900800401fb78000c08000b5014be08002d3288c003c08dbf4300004c802e0801c9906b2c8801e36f1a4003801f30400184d5624007e0803e6505e930801c9ffca800624fab3c0046047a18002c08e29e70000708046080591700843c8374071dd400345ac06c02d22b5a9001060801d210127bc804e080a0d90002b88002080025900c3c4801e40c348001005476800480801bbf0035b8804414e79000d0b4ab3000060e436c00ba0b9730004a2ddfb4006c080041901790c80e4325fdc00540800dff0170b480060811aa10000c8800c0800bdd031a5080783317e00060080048192be20820e081607f001e54824e0213e80082,
  0x80004f3cc620800a9f711c008c0800bf50565f4800a081721b0001e0802abf65a40080080648d0037dc801608002abcba7e0803001b30000b40801da7060888801408002bd5663f080280800065033ae0800203e2b4000c4c312c005a0812dcd0001f0803602cb9c002a080007104ec50804608001910168b4805007c72c001c02e53c06381c087c00e41c580c001008003010057548036122838000c08097250044708098080102535b36080061f4e0c008201a730000c3de258017c08005ab00280080d21c22440030080064d0073f480785d9a6400248e5cbc000ad9557000180800e6b00d68080206b594000160800119028b0c8042050f70000e09a78c00840801949002174806a43b6d800300806c83000f48800e0800313025b8c800a0806c910013f880d40565600088acdaf0028e0817ec01ee109e080108,
  0x800047080031d09d401000c123fb80078084aa610000c880ae0816ee300037480b808017b30ec1cc80240803cf1053e5c809065853c00500802e3f0371e4800a08005cf4e0bd0802c080a7d7000b48800c08016f70017608010080004f2b3680800c08000b30800191092e69006c0800097080047f05ca31006208039bb0063f480cc4d7b44006c08c8ac00ac08068c5002afc81ca02f990001e07d9ec06e84c8ce40036034368007a0c2f01f000004803c28478c0006029680003007dc60002e0cc6e400120800f4f05cca0804e05e3bc000e032308004c080fd0d0000f08032aec34c00120f0638000a08014b1253fa4805671e348000a0800329607ac48008081c03d0002d4804c1d0ea400ec080058100c13c80820801b47017370800e080531500055c800a080075128074081ee08758401d20393c004340805a67011b788004a2ebb0000eba65ec007024969c001a,
  0x955a4c008403837c001e0803a5b00f990802628b16c001c23e91400e6080003d5e2580802408011812c3ab8807c084fc000020803f0d00071c803a09b56802481cbd4801ec080e60002208003b31589dc80f208012290e04e8821c082000015c063b48004060f1380024080570b00b880808c080130d00792880540811f750002c0803a08000fb352cbc80180800bfb10340480a40803fad00092c80100db354001a080025708002dd0291810064080009d070968811a7e74ac00780d944c002a0800137095dc0809c0832ef7000078807208021970a90bc806808027b300cd2480040800223011a0c8008d5046c005e081fda5000a8080740888abf000028801c0828463000060801a08013d50190f48010080042704c464804e267d500024080325d02926887260d4d6c00c20800d4f001ca8805a51e3740016b6c9e8000c40ad60004e7ac9ac003c033cfc0026,
  0x443b8001e0800599cb7c6c8078080080f0128f4800c262d7c001e194748003e0d819c0058080004f080006144ae4d000608049e7000f908018080213505dcc080064cf97400020800ed50016308004c052680006080035527c1bc803c0ee14c00b66509f8005208005bf0079ec805a0806b27000c608054080d7db0001388002085c3d10001f4800407602c00b0070cc400225d3048007e0800dd300288c83c80803d0d0005ec805e08024cb004440862a08bbe0500003c8002083d49900012880241b1ea0002e08000d308004b10158ad00186aaf4c001a0768a00040080cfb50007208002080042d003854800c3037e4003008096fb00e9d4803a6707100036080546d0043a4802a080a00d0003308006080033708006850045250020081680d0000c48010080303b00255c807a0800607006310802208005573bf43c8092080012532eb2880340811b0d004c80807a08004fd1f150480dc080751f003aa4805a0777600006,
  0x800dfd020468803c09bc80000401ac880014b160b0002808001fd06f0008036080366d00237c806e0806c8f00b7f880340dd8b0002608000ad08005e7019bc5007e33e82802620800b6501f65c8206080106905aa8880580801297180498801408007e10af5a0801e0833f4100035c80520801777013c80800208011fb000e0c80040a5e0400323291100018122ba001c008083ff0005a081e00803a270088e080da231aac006a08bf1130000188126080da9f0024b4806e1f7810003c0800425035168807c0b3580003c4fa238004408002b334fa80800431ef7800386e3188003601ab0c000408024f7001c44801808117f7001a1c805c080169f0020a480040d7ae4003e2c37880384080009508000b501bee10480080015100e0e0800c0807079009b48800608021fb0235b480540801d9902d94480720d3fd00070080b005001590800e33da440028080092b00bd848026880f580058,
  0x8008ad012c2880540d7ec0009a957abc00d408bba8100008c81b6d6c2280588082c72b000058807c0801e2f01b0f0800208019cf002b0c80160f714000142a8858000608022b70c9d6480360582e000d2081d18500007c8030080151f068074805e0800511006d2080060e15dc000e08006170082e8801e0806e3b00d24c800408001671648bc802a56b6200030070a40004808001e701db508018cd9200007e0742d4003c08d2c1300003c80024294a800e40802507000640801c08000a708000c10320b900500842eb70000e880340814a1d00078080b4cfc85800200800b8d004b68803408129470003f08150080161306a3b080fc080166d00f0d88276080364f0123b4834e019cb0004207017c0026154a8000a801c610003a24261c00a40804955000394801e153958001201fbbc00043b5a64008c112d74003637c9480036165ba40012,
  0x2b7db000c608004ff1f886c82d40abdae900000c833ec22240002e08276ad00029480960800071080028302104900025465cc00d00804b49006aa4801201cfb0000208006df004d44803655a980000a0800a490143dc807e080055143233080c00888b91000030803c080040f0373f8800604929c000c08001f305dffc803e0234c800480806fcb0005f88004027e400020080001d108100801203700c001002058c00380803143000e9c80300800bf52d2e3c822c08015cd05eaf485e4080be5d00070c813608105d9000120802a0806427007c4480781f7f94000608004a9006630800e10b2e4001e01ba18001e03153400f64056500016159d14001e080092b74e788804e57ef04002a080f8b30008888006080137b02b524803e1eeab0003c0efb28004008009ad005448809608411890001ec802608054df001b40802450f19800180800c0700a79880240f6880000c,
  0x8b29cc00180839edd000354800c080090500651c80320800f312d8d88802408000e9080049d04790100b8081c4b30003f080422f010c012e09cd48f0000108010091f7cd0000308020080006508003ad03d4f100400800f7f002310800e0be59400360800db73e6518801c06081000209511f000ba08034a503eb04804008065a50009e4800208056710004e8801209bb2400100800a7b01d1cc804a196600003a0801d87001a04800e39cb900028080253100426080aa0807ea7003a9c825209eca8049825a4c800f05ee3580022080f6cb000b1c801465f9fc001608000490800251067981010808007e10026d0802c0801349008d38802208408c700027c801208004d5923f10800c0814db50000d88024080064100b5b0802008003fb013150801e09ec87b0000148072230e7000280f0660001277b20c001208052eb0174a880982490b8001e08026c905acac804e080336b018790800a270dbc0120058c2c0086,
  0x3236b4005e0800aa927b9408036080010d01268480240806ae10012cc8114098f6c700000c833e0800c2f00f8388046081c5910000e48008080049308004eb0056bd00a682b00000200809ded002440801601b54c018207e9d0000a08013d500101480e001a0d4002a0f5c7800180864f1500024880341210b0006c080c23f00013880180802065004d88801a08306c10001fc80c0080529700afdc8076080067f41b2a8817c080299b0011f08096dbf35c03c00cab2c00340800b5700ac4480121363c80018895a88006e0c35e4003c3a7774010e26db18008208bff5f00006c80124c0ef0004a0802c230581b4801808c9a2100001c80421ee3c8003a01c37400061fbb88000e0c0bb71000004806c0800b8d008da4805e0817bcf000198803c08009590285c0801271724c000c4b603c00ba4b339000bc0800593006ae882e008012df001548841624e564001c,
  0xb6ce10006c0801f8510ab5880842effd0001e081b65f00130c80a80e8774003408018fd00a314800c0800409b2016480600609b4001e08074fb000438808a08000bf2b5bdc8042080023b822bd080060a143c008009119af00001c802e4aaac800ae08052610014f480180861f1500009c80505fae54002a080e02d000128801c03603000020800679017af4810c09d300f00000c80147c63dc006a080042d02407880ec0995f29000020804c982d580078080044300e0888002021eec00a2082dc3100031080300aa7b0043008000471c97d081520810a710002a48016080065b004c80801e271ddc00ec10f69401b6080577d001c00805495c8e800301d5da8004004c6980012133a4c000c02f94c008a080a153000498803c08039af05e710806003b2b000244f53180086080035f006ca4809c82a4140060083ef6f00017c802a2a5e30002a,
  0x80018d05c1fc803008041ab03ec1c8086849fe80024080305b01102080640679c8006008887c90000a880bc063ee0003408008f90058088072213114003e32ac0800703d1538006225cb64001808065f301ba0c801202e82000c4080006105af188042043524085a0f5da00052080019191749c8012080075528e168804e4c046400e60800175526d9080360800dab0015748028080078b1007dc805402c2740002262ac8001e08035dd006e3c801608002bda6c620800c08022f70139f88050080330702529880600801aa7010a18800a080410b0056f4803e08000611a75d8801c024ae00174146088001e13647c0032081ec4700014880300e918801180800b5101204880360800119143cc4801a0830d5100075880220800c11060114802c086e3c002408127f700055c807208008ad001e2085aa6ee4dc007a24c2780154080009d0631508002b96a1c001e,
  0xb9c84800d625fcbc007e08133cd0000c080440800b112f9d68803a083d8ef0005dc800e08bccc50000988184080029553e1a080b00805efd0118c080540800e2109c3c882d6081d4a30002a48088104cc400ae05ee00006817153001181cef0000f6043fa4000608001c10b4318802c080008b08002a504b711000a0c8bbc00060800a31008a9080360803023000d74808c08e2ad500001c804c0800a670493ec80ae0802813005268803608006fb035c7c806c08001cf95121c801408003f5004d6c8022081a663000558800e0862a9100025480100800aa9044acc807405b48c0018080223100176c803c0802f7500479c804e32770001f2083721d0001cc803c081698700097480181083dc05dc1b389c01e60813381000730800a080fc43005fdc804e07674000180802d89000750803c080249b00964880120800f2501b3b480440800755220d74804809a7dd90000148034081546d0010bc8006043bd800062545ec0024,
  0x801cf90008c48006b37780005c080016f08001a500d2290004080038f593340800808a6700088083afc10001208084081219f002f588324080044f24b91082700d3290016e33e814000e08070f90017d880060801f0d03cde480d8c31144000c08033fd006a648042135760000408013df0012a880020803bc3003eb480360803275066d58811208001df080057701a37d00b40800223080038b013195007e080001f082fe080020801073001694802208000890800095d8d18900320800e7501510c8006cc3d7800541dd640002464e6c800840c70f001480802d1d00096080660cf144015c0800185121f7483de0596a0003c0822d41000258810408273430000a0803610eac4005a2bc1000012080fa99000a7c80fc0806ebd001544808a08057c50006d0804608000c108000e5017725000808001a367816c806608901130000888046080052f07ccec80020871299000148802214b6a4000244d770001603f414003803e80c0006,
  0x528f3800663a7dbc005e022e600014081e92300024880365c5d6c004e1fe05002c408030fd00c9f8834e01dec4000a08056ad0005e88092051f2c000a080001d61b48080905ef0200090080300104d04080aa09440c1000034805a0803d79009f9880240c2ed000b808001bb081480803802e7500004167b0800140805623001ee0800a082326d0001bc800c0802c35003d2c8048068e14001210000291bc60080320aa4c400e8a9dc0400200e478402d60805e9f0015e082fa3625ac025e084a2d30003d0800408004270054a8806c08000a33b9430805a081f41500021c803c08006d9008304805a068b50006e05047400129b29f000664badd4006c6151c4001008716db00018c80ba03aae8000c0803f590025208026031de4002208000bf028bf0803008a6b9500003080120802f090070bc80202b7e54002e08000670357908072,
  0x322010000a3c1efc00380f7ad4006a988a28001808021490d4f88802c04d6f0008e5068ec002a0803631082ec080bc080d1d700282881382028c8027c0a72a0002e63767400740edbfc00160802363007650802408317510002b8806e080063d02cb94802e080094f0c7950802cbde6f8009c08003710a9720800a080084113f734804208986cb000078801e100046903413480de03087000260800dd300f88480580800175023034804218be50004a080b39300022480ac08005d5324d44804a0801c2b00763081a40f0ff8031e14267c0316080ca9300072080120809da90015548068067cf40040045c9c001e08013d90036f0806e08013df03d79c80ca0801163003c00803c5be25800120960e4001e08044a10040c8804a080327b07645c80120800db707d410800408228bb000dc88042080003d5540c480c805ca94002209d1100038080017f08002a502e72100fc,
  0x11f47c038208037f10005108002080087100e09c802a6422c8000a08054710002f4801a08004450d4cf080a60eaf84000608009e3825348801e08000f101098c802a307098005a02b9a4003e0710f8019802c51801020800133080017f032fb500a836e5e40040021984001e080039712f6188008080ffa700011880960a1f5400be080071f127e6081560cdb24025407d39c01501332f400a608003350072608018870b10008008007270065f0801c1129980012092823d00000c801e0802e37067068803608117d100077481a404abec001408f27c002a16c4f8003c08000bf02101080a80800c5f021be080e40800ae756a33881480800d3d015f788020b2c5c800283c6c4801d008000c15a2b28807c08008bd002be080d808044db00201081820800089029a0481260890721000020802217ac6c0036080035b0bec508038080016f673000800c241fa8006c,
  0xdae44010223da80006e038fd40060080047f08ad8480d8080005908000d307c18d00701c90a400622903b0004e08009ef23067480060801433002998801c08009430c72f080780802e7f04884080200800b15056a808010748560000c0804a23002118803202823400ba120c10002808006df03b8e0805608192130008e48168080250100281c82400801ead07e4b4800a080169f0064508020060d3000700800bfb3f96f0838408001390a9968818e080073701fa0c807822ce34008e08153af0002408008080006b0800335041d11002e4152fc004805643c00086dfe44000c080064103c35c801c0243b40084dbbab4003e08012470093a0810008178f10002a080ea0b991c0002081228d001328807c0803eb9041a9080180800595105c6080242679a80002080a5530027c480180800c5b002b24805804b2f4012802d874007e0216c8006c08001c10a6e108102187964021c,
  0x7112800e24ca25c012c08051970005dc807a08077c5000f88801e0818dc90002cc8078080038b105d348042ae9a58000408027c1018900806c080022301a8388036cdd09402120803d0d00438883460800c9100194480260aa8c0001c0800293011358802a0b7f0c0018046cd4006808024c5033674800408054eb013944802608000ad018ce0801608070870048248020092c295000044805e086a27700004880ce0d732403d2184528000c01c5e000460803139000a5c800608267e3000e888032080558502f8dc80040931a1f00000c800808008bf005a9480460830ebd000240809e81d33c000a0804c01000ff080a81a2aa000200317e0001e08119390025e4800a14cdf0006e1a721400e8043be4024c08144c1000294813e0800c5b009990802021ed5000280800257015cc0803204496c004808001fd07b974805888773c00860800821111a90803ad0e3fc024c,
  0x8000f1011a30809e08006a1d06424806a080083f52608080ec0800d850038688018079e88002e0802881002bd480b60739f001b601ae64005e080071f015378802c0802ff90367d080a06c1d100036080075500866482ba080038b9cca7080040802c0f02491880864d49a40064388fd400ec207f140334776c040008a42b040006080067f0207288024029cf00006080009d08003e5098c9d000403b9c4000689da50000c08017b30762a8801e4dc9c4004e0800eef006180802c0220a80022080a6ff001ca480180e9ba406b608005ad2dce688016080074575e0c480083ffaac00520800257007068805698c65c00ac05f94c000e080759100bdf8800a0800c8309201c804466a5f4001e08ea3e500001080280851d1300036080120800557052bfc8044081390d000b84801638000038690e8802008032b70152c880100800e3500bad8802a08003970190148032080da8d0004108234,
  0x4a82040046022548003c0801d7b14610080505343e00072080774b005f54806408166c10002dc805c0f6d9400720868f3900003881240800305017430800e2e0b2c008a080048b0250a0803a37fa64001208051a1001878806e4baa6c025e08012532042f081c643d70c031a08001150246108016b03d8400500ba59c0022d0e42000189e5650001a045314010e2f50a000a60dfbfc00140867763000094801c080321700483c805a110340005c92b47800280802b8d06aa88804204275c00440800a490d0ab480a202bc280030d51aa8002e0801ec1009b3480061c38600036080010108003f500f355002608013910ae8c880ac19e270000e0800b9b18a4ec802808023d505576480d292058000360822a270002f482360236f8000c080079f014690807c0800c733843a8803c01bf600008301eb0008e0806dc3000a748132,
  0x8006d3004d60818408001913038888080080254b01569880160874740014c40dec006c024ebc005e7507500102053f34022e065cd000ae081b4ff00060c8008ade42c0012082dfad000400800602020c00221adb10002008003550243108022094c44000e0806f65008f5080060223cc00180805003000efc81785d686400e6080a0750001d880600558e8001839f6880024080013d43a9e0803c3fa2280016080698300a59c80de4add800056080018d064ab4805a0800455003f20869008013d9017c00801c1e1308001808000bf08001cf033bb90032080096b00365c802e01b348008408000538403f0802a084700b00006c8024086bed50001d4805a080cb63000480800e082f87b0004ac801c07c70400c0651e64001208039dd000ca88026080145900860c802410000350653848010080011b080034704aed5004408424d50004b48160080097732ca6c803c02e5540008,
  0x2aaa4051e08004cd007010805e03ae24003c0803a4b012144803e0800647116f20802826895000020fea5c005808002f98f9184800c080217312269480143f6bfc003c05fa4c00120c71000046083cf4d0001a4800208007eb046db080240379e800062e8dac001808024d90fe83c806a08026350009788030080017bc63ac880920a117c000c0fb1bc000a08014d5002d7880b40800175b7660080087ed130036008a321300007081a2083747b00021c800c080041b03a9ec80080272a40022027a800012080007f08004cd020cad00060817573000210809210c7cc0030080751f0018dc840808000c1022fac806008003a100a1cc803c0c556c0012081466900092080280e57d0000606621c0026080e61b000158803412ef70002c04c3280034080035b04ffb0800c0d7958008a0800c890c08dc803016d2d4004211fe8002e80801d63002b508068,
  0x80004708069c80ac06d764003008020b908c7e48054081ac29000234801807c8cc010a0dfdc8003608121a50001248006103d60002e0826ca10001a4803e01a818003408002b3028020801208001e701bc3c807a328898007808021c1033a78800a0818da5000da48024474f3c002a080ceed00424880262392cc001c08e20c00020a7620001c14fc8800aa08253d3000d04806409ba0eb00000c80f232679801fc0801229066ff0834420ebb8019e09d657b00001c81b409192c00080800cb39036ec80100800ce3006a4480920819f03001930801001ea50000e51ca1c000608000e5013718801c0801cf3081f90803e0803b8900058c80548ffef40006080018508001b1027b01000a080004303591c803c0810e470033cc804e0808dcb001c088006089df5100006c810e0800167010fb08006080328d00300c80a2078420008002d32001060804b0b042dbc80b40a4a540390,
  0x80095904af9881c008000e9080068301abf900183d5eb800b40806c5900cfc080080808c0b00029080a8080159b000e60807008003fd01788080920806db100f8b480960800d8d001b1080780800049302fc080048d6ac800060803d3f0017648042af1208000e08525a10002cc80540e0a7c001c080050328869c800c0801ae3000ef4802605ca08000408001d319b0c08036095d86b000024830e140668001c08046e5001f8086cc08b9c8002a0800425020bd4801402f0e4001e3adb30000c080470f006f08800a028af400bc1b49dc00160ad8200008021c50001201f094002408018d70ce0b480061cf6d800180b3788001c080059f2f27108030076a70003c04eb8800080533c8000a15786c000c080041b00486c80440822c61000bd4804208001372dd31080ba253b2c006408e87d700003c8020026dc4000c08014d52d5aec80880800097090dbc8758,
  0x8011a702735480781bc654006201a7b0005203f204005608003d105b40080040801a51088398800608004fd489b1c80022969a8000c08004cf3742f080360ea65c001808008cb00580480241220cc00340804fcf003ffc803608008ad00db18801a080178d0013c480120abd40004608003972e580480a40385b400c40800c2f16de2c80ea0800e750710d0810485b78800fc1a5f10005404dc78009c1855d000e201d40c021c0816087000294801409bf23b0000148016083a5e900012080380805e1b00061080460d2e94006825c49c002a123dc0009a080b32d00b40c807809af36b00000c80fc08010a3078ec4807804509c009e080026b1910a8800666b13400180b9339b000004803c08018c7002fa48046064d28001eb9061c00ea08003a1006ee882ae08b4f6b00001c806009ca4c002e08038050069f0804a080121f00179c81200802ea30012ec81c2,
  0x801843000f788072080161901a51480ae081883b000288805c0197800012083c9c006a67639800e0077758005203b8bc00da5481d0001805b6c0000a01da0c001267333800660442740024080469d009474802c06e2f4000c03bcbc0042601d0000de0800edb00b86c817208003295b1be0805c0edfb803b208208c006c080248504818c810a0802e2d02d5a88054080058f19bbb0805401d6a80028077ce800b4092147100003080322fbbd400760800d13026700800206d6c4006c087650500006480160634380050080064d23b718808a080f7bb000424802a0806a91000a308084025d18006c3fef50000673340c00520800eb91b26a080260800c3100962c8034512f3400080c154400428ccf98018a8a240c00240830253000084856a080007f0eb9388008348b78005a151c040010,
  0x81930300018080320d7e6c007608028db01bbd080b00801e4f01b4f08040080022d05cf1080de08004ff0dd13c80fe71c428016003766801c208970b700003c808680be0800361518ec00ac066d8c032c080011904d444800c0800b5120962c8022080062f003d5080ceb3735c018408114c1000e7c80240801e95005cac80020807ded0132e0801c080cec90052c8803e08bf7f5000014801e0800329456d70801c08003b94c07b8801e4be0f400242d96e400381f0694002211fb8001685a4e3002a608014d50023f480140802cb700220c802a0805293032e58809c127910002a08087f700189480120803bc3050cf88070020d48004408002bd040ab080f454dea801bc080085900891080ce08002d7043c7c809aa1e9e000029ca7fc000a02cbc8007208099af00480c80321e55c0004e420c64011892b8cc0026081dd970000c8805408013930e63808484,
  0x803e0f00112c800a08075a100036080080801f75002b10800cb2152800962d554c0004187f8c01bc2f0f4c02886e247c01c208002cf058098812608021e5062fc4828e08000950c90f080500800de5720a7080060fbfec001866b974005a08056e7000f8080540802c09002d3880d808205b5000d88800a08002ef014cc4800e080045d03c598803c08004450974808016ce361c00382faa1c002808000710499bc80320865a850001908082160d6400020294b800120a4c540186419a38003408003f541fa9083c80804e0b000500800a0801c13001e3c804805a0240042080296f0940c88050079a780168080035907133880fc085b6a9000190802a080125f002e1c800c0801bbf00d52c8148070464008a13c0e000300803d0d00300080020800aed004fc480760802cef04d55080a20801ebb0696548002039fb800886ecc5800560c12789000004800408019a921f03c8042,
  0x8450df000050807804c220003c080074b36ee58801c1b1350007e080013d06ff3c801e0800581006df8803c081ff1b000300815e0802195136eac8022081a1f100060082000800ec325c600800a08000f10148d4804a6aacc8004604c71c01042d18a400a6080120d00142880980800503080050b003c89001c08001c92b6bf08014c4a2e8004e13ef440040145eb4002417d99c005402d9fc0008080247f0fe164804ecf6a10002e13733401e8080028301fe44807e08175a30004e885be08129470010ac8034080031301e5dc801e0699d8002a080051b094f2c800208005d500c3d0801c0800abd00d788806e083aed1000134804c0800d1303255c80201f5be4012a0801445033c30800c08000590522d8802c0807b370009a080540bdb980018036bf800d233e62400105e215c00cc080266f00f60c8020234fac0004090811f000054801a0b9470001008002ab1fdd30800e,
  0x80f6dd000140800a045dbc002a080007f080052704063900480800449116358806c086319d00009082a8260aa0019c080b52d000cd880380813a8f000208806402c010001e0800065023fdc802a0801c0904026080a80800b931db5f08066080ca75007464808c080591b000d64836408050d5001374800e08048790076788072b4929c0004432d8c0008080a0b500026c801e3ae85000040800515591648800eb60d34007801ff940010080af7500750c806c0ee89c0062080de4d001400801e080064900b2848018075a04004608001252643d8801a08003d700ac94804e05e0b8000a0969cb700002480420ebb600044025ad800420a019c023a080092500bf60805206ed840012089d5f1000018802403a830001205bf7401328913a80002176efc001c0d1f640054056cc4006208f2a0001c01996802fc0801d7b00167080064e41ec002a,
  0x1e2c6000400635a000d2028fa40134080d7270048ec8280040fbc000c08000954bb75480120282180032025d0c00480804dfb000b0c808202c5e0000e02b204003404ea5c00480802dd300123c80ba0811e4b00067880368675c4011408030a9046fa48356081538b0030c88012240a0400340eeb0c0014080e0e30068448016080050b016458800604d81400360802263046f80805001af60005467346800540800eed007310807e080b3401380800a810a9484805a3b4bb0008208661f10001a4800208008f902684880163762cc0074142f6c0052031530002a55de8c001e08002570103e0801809675550000308066128d9c004a541790019e0800aab01706c802e0a90f8002408005d1132f90803e080f44b0031e48012080d06900019080182fc0e000401cd5200072080bd9b0003e480300800175daa444806e,
  0xa42c8010e099288300000c830c082b0550001ec8470080786100026c800c080087100590c801c080dbaf0003848018048a7400320802543003b208054d48568000c0800bb70042e0804e02b7cc0010026bd40042040920001202a6e4003808005b305773c80ee0800035080026507785100d40b8fb8011408034550006e0801cc50898002a2800005cd99a4803c08001a520a33c806e082cc050008c080120dd1c4015685223002ca0811c3f0000d482c40a3e2c001608531e30001388030080028d0800445007e49000c08c1739000030804a08001e702e49c801608009770aff50806c0afe78002a080161300128480720802b5501b9608014080a56d002e8880186ea3f8005a0813ee50005fc807e019b58002e0801f7b1694dc80260805411006ad080060866e8d0000ac801c0813447000114809205d478000a080101f038604805a0812fc10019808060081a0c50000c0805a1c2c9c00120801ec709a1888044,
  0x802f1100105c804808010af005ed480440800c9d119c74807e1639180304080009d34adf0801265658c000c0801607000a148032057490009608013df003a0c80a2080229f0ebde080460eaa14001446352c004e0803835049f708052080083f00c2648048080059f32e19480120803d6f00d5d8802a03356400680dc2f400100f1b8400069384d8004866844800320803c6503625c80ba08127b7003ec083ba083f4ed000044833a0a25e8010e0802c9f0b7114803805524c003a02bf3800020803cf705c20c8004025d7c001e08047cb0120f0800c13e4080018677ec8008a6fa23c00440800b5103406c800a1b6138003c0808e000a40827c800760438540032080857b0007e88016080122b002eec801e2503e0003608025f7061e248096080d95700013880026b452c003a31e69000020bd344000c080142100fb74808e,
  0x3889c0082080033d0125e88054080197900d50081200800d85284640853408c23801c208aeb2f0000548038031984009008002bd01040c804c0800dcd0de7ec8080080930100037480048e4c940020080ba53000d6c80180a8154002a080a09900c9e080480801e0b007250804c0afcc8005a08002230abad480200800b5d015194801808008dbb56f648024a89314003c12a0340012080016108004a300b17100280801c2d0019208020083094100032080d00816145000480800c0883deb0000788008028ef8002a08007cf15e5b480780800313035854804884211c019c080e9e70001d480b456b77c00260802923038cd880340803f4100dad080a80800a6345a320804208949b500006c800265b058019834dc6800540801981017c80803a73f884000c0812253003204803c01ebac004408043ed03faac84a417788c000408b15410000848092081fe4f000b8080160801d7d0f8c6480360800c8301b948804e,
  0x80186700b2e8800a08000c5093f6c801206dd40002a01fa04000c01ddb4002a0d518000740def58005e080316d00398480c6082860700051080da08000250800095127ec501ea153a3801b00810c4b0046f88164089577f0000208070080010f1ec6c08086cf98e400464e6168000e4bccac003c1c22740084468afc007651b5e00078080062308aff0813808001250300c080900802417011e208014080018508002690416c900062fd9ec00120221f8003c08012231a41f08018080017b0fb060802e40d7e4007e03caf805d808016f712e558816c080328d005f4080600800065080016738b0810050080187703c320807c08002ef0458b88068035cd800400801159007218807a01c474004c08010e7000dd4801208018f5008dd8802c08007c9051d908024cd4de80024080023b006a00809a460644000e080cf61004bd0805808000a301e00080200644c0002808001756785708062,
  0x12b03800361ee9cc001e080e9510036508108080044506292080fc0807a1b008cc8800a080016f0111fc80180813b290008c4804a0800c9d00379084620841eb100006480de135b900028a3c740003008001a3012660806c0800805002e9880060806d61016a0480063167d0001e0232bc000e028588004c08024dd002580800e15dfdc001808007d340c0348070047d9c0018185fdc00aa07b050009a080028301ad84803c08009ad00471c805a8ae6d0005a0805047001044800c0800d03089ea480729cb040006e0cb05401da01b47001080800e9b0020e080be98ea1c000608302710006488032080f2db004724805e081698d0000a880b4080d483000330804e0800043080023b098cc500364d22480030732a6800840810bd7000c60802601b19c03183343f40024090344009a08017e900a218819a080080500aa54801e08094130005a8804008004e10100988020,
  0x810fd9001d9080520f837c0018080663b00fa748078080374900063c8146193ca002bc080001d08001e7132b5900021a28c400c40802ccb0021b480140801609000d6c8078084fbd300019c80240802635000de48102080ce990005f8802e080ceb70068f480141d3c14003456186400c208055b7012988800a098f10900000c802605d6f80034171c000036d54bcc00243ebc740006080049d00d5c08090022f2000d8117ab0003015f7b00060080007f13665081709edd90000a4cc7940038080032900db2c834c0802ec301df64830c81138c0014270e8c00420801115001a308054478888001008302ad0000a880600800aab041ef8801408012793594208018080025f04a4b080c008372d1000050802208009a9059a84800e0800e8f007570802a88ca8400d0217b9c005a10000a7573f48803201c4ec00de021bd8001c0806d4f00021080060805c33009e648056,
  0x805341001b588030081dd2300008880040800a97001bc0806c0800a49108948801408015290a58c080480801a2f02ef308184089058005c0800a3d0666508264080371b003b48813e84f50c0408080e339000e0c8042107e5800ee33800400360800241085a1080300803feb0087f0800e0804ffd003064802201cad0005a153c84003608003ad20ec5080082f72e000220cdf2c000e033d00005208027af00bff4803c3289bc000c08f5fbd00002480020800d210071c8801008005b30622c8802a01a9c400f8080e7530071d4803c080050900436c800a08135af0001688072536bd4004e372078012c1c5300032c052bb8001815aad8005403f310001202d334007c080e2190052a480320800f59011510802e0800e2100e0c480b608009c7024a7881c0080029307d4d8826c176dd0001c0800fb500127880560800f530391cc801c0811923004044802a036e400068,
  0x3461b4005e08003e500d14080a25540dc0006080018508b290801e7fffbc00fe081e9770002d8818603999400d808006df002e5481180885eef00003c807208a585f000018808c080280d00ee90805e2332bc01b008000b502da1480620590f0024a0801c4f001e6c801204537800500db1d8007608002332b668c8008991244000601e890001c080099b014dd88078055908002048ee4800280801163000f1880540802275039810800c08049e7018858802c7e3d4000180801567073bb0807e0b02cc0076460c6801ca01a57c005a08005bf002da082c4080b56f007d6883ac03a680001e080758900057c8032c81e2000660245540064080335f01728c800808029050018948016080004f080006d2b4df100260800971154d8c801049bedc0036080025766577880ceabefcc002e0809275001a4080180803d19000ab0803c0dd71800300a91580008,
  0x7f69d0002a0bc44c000a084d63f000138803e08389c50000d4808208019ed05f77880123b787c005c0824ecb00014c807208008bf00d208813c08000710603908528080585b00030081fa063bb400162faba000120801aad00191480260800301007e7080ae21ceb4008a0802a5f000a00809608013af00204480520cf630005c0b8c5800c4462b70001808067bd00114080c8020db0000401be280014080074b12bc008016081000f0017348002080249b021b90805808000b501bc60800e115e1c003a1e3ff000260af60400b40323d400700deb64009208017f305a788819e06dd0c006608073c1000290827408000591204c8c1a00802a6d000dd880900800337aadde8810002e4b8013a020dec007e3c4108002e08001bb1b6a4480120373c800800787a8001608002956cdf44800c84b094001408010910047fc80100800bdd00fa148008,
  0x85ec5100002c84b401da3c005c08001b12cbd24800408006df00c93c80020800bfb081808802808045d90038b880482266f8008005ff780066cf9944004608003470800397008af100120800337694344807a0800d810038d88030080187d06cdb880660800ef938681c8030081f54100010480fa085bd23000078804a025d2c00d0027c6c00080801b55001b448058278064006608003f50de82880f00804e0501beb8811c2018c0001208021a10009a4808238fd18001a4978f400247897840132050c0801360800a636e454c80140800acf166e1c8094098b44003208017bf049058823e08dbac0080080266f08cadc8028a71174003c080010d03e01c805c0be8a3500000483e40b0fd4006402514c011a08003cb0c39d88072080134501c77c8030080008908003770277ed003208003f53d30f08030080075134ff308036037ea4004e01a7c80034080c91f0070e0800608057470004748032,
  0x25c2f80052061464001e08002ab3d3c08807227eae400780800b2d08e2e48060082022100008480f61c1e9800c0080023b10e8588002524a8c001e08023a70150c8805a0801b230009ac801e080bd5f0030c8826808145b700034880fe0b2a8c000a1175e800120800a3d00c084803c2399dc00620802a010083688036084696700005c816e0812a2d000190834c08002a500904880560807ce500b9b48012cf1af80034080010d06fea0804808007b53c1a7080ba1d0c1c00320825dcb0001e8801019618800260800c61001eec807008019fd09f17480c608341d50001208006082f0110001748084080399b032154802c080807701351c802e08034970153d8802ac38904009e08f9a800eaa6209400282dd8b400600802443000a14805c4c855c00ba01a9680090750f38004204f32400180808927007a84802808000ef092ed480aa2ab8c0019601d07c0140,
  0x1bc200006bd17e4003c99a4bc002a0a4698004e44eea4011857a8b4003c080042500a5b4803006d83c000e080045506dfe8803c0810f330002b080d208014d50098748292d67ec80104080006d0c5080803a39977400502cbffc003414346c001408053400160802b7b023e50800c7d224800060d7334008a08016f910a8f8804a0350cc002a02c03004320800097080009d0394e50156a4e48000180a177a1000010801c0802ea30016688078a2f04800120808ac10001a4808a084ffdf000090801e09ffb4000e65f9d8001c024ea00030080062b024f0080202231c0003408002ef0771d880120800151080016700a7950018080c64f00023480cc080380b01b804800c08009771f22dc80800228ac007c0847e63000174800c080005908fab4804e080614b00adb8805c08004c1530410816e08031c70031c48022080024b018b70801208000472a9c6c8032,
  0x800281432d7c8054cf557c003c0814539000634804601d9b80026080118d008aac8012080094900650880280800059080011507d7790042080062b0d530c80088f1f7c001e08d8a8008415f9b001f2080315d08b58c822c033c3c007e08006170058c8804213c734004a4e01a00064537a9800267f86940046080080f39da40804808265b50006f080b40889b2d0000a8800e080c3a700147480dc080228502a81c8014275eb4002aac69a8001608007db00939c803208013bb111da8800c208210006008000590800125061c11003c04eb38002a3a3b74008e2208180026080049d079a9c80283efd0c0020084ee33000044805410170401f017478c011c037c9c00660801475000dc080340398b8002a194304017a0800a9f07a7908060080220908fd3080f2d6da1c02560807e9b0008408068089b90000a04242c002a08317170000a88014,
  0x816e4300014c802a0816a09000688809a33621c000e08008411cbb98803c080006708000df13201100340802b3f00076880300800e3520f2f8814c08005d1024d30812608267c500014c816e06def801d49e15e0011401d258016267f1b4003408005d5054ffc8042080d8fb000258800808012310533d881080806f7d000278801c38abd00054080571303169880421427c4001e0835503000078806e08005151ba634803a222b88000e05dc74008e08373970000c08006026c64002a080fb8f000c60802408bbbeb00004880023f7ce40052080202900189083f008026d5000ff080aac6e1ac00463518d00090038b50002608004cf02126c802a01ba70001c080007f4afef8804408008bf0057d0800a08005b348e61c802008302b100038c806a04a958003e64dfd4003414eaac001a082b7dd00059081ba38bcec035c0800727032dd4808e3ef628001408000a7080058101ba010006,
  0x8006fb00bf40800801fc1000100cedf0000e08022f7001b8c806602546800f0080008908000bf04db4900700802ddf0036a88012080042d08e314806e0800c890976a8801c08002b301a55080680800509072c2082d6080db2500237480220811767000cf0843808002a5086b80800c0800af3046518802c080374f02def080040831a4b000198803c18b850002a08008e10a18448032080022309621880a8023ea8007e08d404005401d1d4003a08029d50586b08002080184901d5648070d421f400246f192c000208000e935344080760801acf0044348026066688001047aa38001e274d640018121a0400602093f4008c0fd5c40072081ba190002c0815a8727540006080003b13560080680804be500535080065dd2ac00cc080650b007c1c805839800400d2080280d0011b8806c08014b102b3e08126078abc0018080037106d04480744b2ccc0076036d500032,
  0x802047044128807cbbeb40000c08076030002b887924e0dbc00560804771008e18800625757c0022bebd68004a97d5b400240801ebb0347e4807008001250111fc8186080038b3ddc408014080016f0eb4d8800a022c2c0036080908b004848809e082502d0004f4800a0800acf11d01880140807303007a20802a055d24001801f4d4004c08002871a8e24804e08014751448e8802053a1580040089f98b00004881fa080b0530035ec8096082a353000478805a27212c002e0801b590460c88020080052703db2880661297ac0058019ecc002603da9001680802e9703e26080ac080020916d148823a0841fe300054c809c0a53cdb00000c81c408000ef080023905358500d608cada7000018804e5708ac006c080684b010e3c80080800ad900536c805208005e71a43c0806210f96c0016083c78d0000f0803c0365880044255950000c080033b2a50f881d4489410001e70ad2c00ca,
  0x4610400ea080015d33e67080fe03024403a608041cb000408801a5a6d640010080007104da2480125be57000d40800df30433888078080158f0b70f8810e0801525003cf4801202a63800160221040012080159b023178801e07a61c00de9de8d000380800f4317a3e080220803517009624802c0c8a8ad00000480cc01cb94002e080010f4c82d080840800d2b008c2880fc594630002420be78000209b005b00001482e808002ab07fe4c84fe08004e102c438805a93284c005808007db054ccc802a348a80002a1c605c002c080e09f002bc4800a1bffc0000e554f8c002802fe14004e8bc6f800260810c9f000efc8156080472900bcc08084027fc800100800829003918803e0800ddb0b08c4802870685400087f7e9c004013605c00120877f8005408d8e8300003080180b6340007808000431903b0803602eb540056,
  0x24324006c02985c009001c284002a0801915065e2080f812f1f0026a08079b700033480521c36680006081864002008301c7000064801c388644001808053f50009cc805608001f7023c98800c0364c0000409aaf29000018803c057840000e1245ec00a00a523af00000c8018240e1c000c0800aab0130a480300b811c002a03df0800a40503600160080b58d002760800e080013908001bb0ed2fd049c08020a100698480a808004ffc6dd1c804e02d5a0015c08000c7080020b039bb900480c4e78005a0b2aac006e13d0f80040080035f004728803c08216f5000150800e080dc3f00016c804c0800e17004d04806e0800acf6a7a40803008007f773fa6080245776880036080040901149480420885f3f000068802208000fb019584808c422234003402fa3c00920804f25000dc080306bac2000f0080774b00070080060805047000874813c351894003c,
  0xcb9ab0000c080519700192880045301f0000e080cc2b00030480360be6e800120802bcd045c7c803c27c61c004802146400ba08010af004318826808127a30010c8808608a5740150080fc0100019c80e408a0db700001c806c0801e130542a48040350f7c0018080a4d5000ad480963e25900006314694002416e50401e208009f5001ac8819608137990020c480c208003f5004c58808414c18000040ba498000e080026501ddf48010080002908000f19baabd001ada37f80076080040f00c47480320806839001168800a0800d2d001b9c807a0801ec50024b0827008216f70004f080fc0803af3001dd88016093aa910000248056976100000408002cf006348803c0cd68001564df6940060080e5a30013ec803e0800b2900317883a2049d0c01240b64b400500b8a8400220803e570141d88048020d78000208005d10062bc80520802e3f0011708038080109d001b80800a,
  0x66608004c08001af03165081740802a6b002a4880500e88980028080139f00b5c880806466580106080f067002934833e080854b0007f08136080009708004250570b500080c961c003c09d8285000014804608002692735d0807808029470776a080080fc790005a03be9c00660800c11003f70812c8a225800580811317000228805c0801c81042ef0810284204400400831313000114803e08000e5080020b05a711001c080085f09fb5880120800ac100af8c8020229c1c001c080187d24e3348036084e9dd000030804a0802921065ad480340805fe70282e4805408030790044048036081bceb000a80800e24508c0034080085301e8648032039c9800a60802c17000d5c82ee080002908000351fc111007a0808843000cd483940800eef0033b48006342d3801020a4274003c08001370d407c80f20800f0d08880880c4080011b00c8a080c60a94c400241f212c007e08068b10006908014032398006608dfcdf00002c8006,
  0x8012c10053ac80e4082285b00050481440872b750000848354082fd8900045c80b0ca8d84017e08000bf0b8ba8800839f0f800ac08002f9010bc08002081df990003c480283f819c0012711648001429c1a0002a56c17c0040daca0c008c02b574000c080095501705c800c080098f3c62bc80103bc75400201d5c7c0058085aef90001d4811a948540006e16635401021a5ca00072080110b001424811a080194500113881021464bc015608004690045b880220830c770004bc8084086a72d00003c80c6080044300684081a0080003d4e6500809008001e70a0220805e0800449025b6c8006080038f90772880500455080028080004304a32880c00334c800aa081d4170006a480b83d512c00a408313c30004cc816c29607c004802c4240024081348300047480320801591004fd8801837bea8005a3e30fc001008088a500614480a80827b1100060c8056,
  0x806cc70117b48086032f0802440800ac10019808312080ed4100048c801e0802fc301b7e0801a8cacf400180803c3505582c8004080031d190b848002080040f016e7080240801e8905cc3880ca69c75c000c02e2b4001e0805dad00768080360800971006b3480aa0801ff3009ac080a2080177b003a84803603d33000be131b74008a08000b303e880812808003fd08b3f080460cfa14013208086d1003240805602aecc001804d77c005408055ed006c7480420803edb0293a8800608003b30e83b480c00800d8d01789485880803f3d007b64807c080007115cfb480200800a9f00238480100803f0d014514806807774c004c5abc34000c04b234009c084051300008480240807f31000abc815c46ca3400120800871001d88800e09359fd00001c80643573e4009e0800b5d00bd58802e0800f6b5fd32480025cf828001e029aa40090081a93f001ad48060097bceb000014801c080114501116c800c,
  0x8154f10017b480a00800097080015d01be6500420800a85094380801a08025cd014f8c804802dfbc009401a2d40044080337f0030c48054bd296c0024080114703ca34800608030d100ee308010092a900018080027700edc080540800bcf13b2b88038081a9450000f882c42e4de0002a08034bb002014862a034ac80052432fcc00240800b3f003b4c80141e017c002a01b2900076080909b0022ec802a09402af00003080060801c190009fc80023a82c000fa0800089030a5c800c0802d4300318c800608640e7000048800c58ad9000183776a0000e0807e2900151c8034cf275400620807d75000728801608001b1437ed4804805225400061236f000780e2aa0003c09f617d0000188038a39348002e080232900747c803eca3ba0003013e34000540eefa8002241220c009810fb4402bc08046c700d1c4803c080e92d000b04818e149d980082,
  0x9392c02340c08fc000a08000433cc1e0801204170c000c08008f54615ec800e08aa2810000b8800ca41d700022025efc0038319b4c03f4080e6630001ec822204df1000320800fd10d2c5c805408003c71747848030080fe8f00044c8058179574001e1cfd2800360821229000a74803e08016e500cbb0825808289d50000e080c4080035503ef58800c080007f090000807402f7c80046084f52500027c804a077b48004e08010910055dc80460802beb0854d080180802e57000c608032080038b00473c804e0611e0002a124e8c00760341a000f0180a80000601b234012e029c9805c23384240092080166f005b90804801c4e0006a0804937007b24800c088207b0000b48002080d7a7004d90801c04f3f800080804d650003c8802a08468dd0001f481242d03e400140cbea4900000480c0055934002e0816ab10007088054080f02f003ae0800e,
  0x1934a000320800283005804804e08e0159000020832a29c33c00060802597058180802e115dc4006c5ef6bc00060800455003540800c430c3800541800003b40480803c091d28000608005ab01ae8c803c0535d4000ed80358001c080ff65003db0803c03a008003e0800a570403dc8004bebd44005a0aae80006ea0ee3c00340800b4700fe4c800c7f497c00a20800ce300be208086643b7c00640aca4c0018047afc00120800257007c38821c080040701338081d002ee20013208002bd12ae9480ac02061c001e080224f00139880a20800f2901167c801269c7800020043dc00018080094f00d97080b470658800040a0fe0001a45b23c002808025130416dc809808012b500157c801e08012af025a30802289ce44001808009e30019448146080dde700049080244904f8004e2b8db400a008002b311bca48098,
  0x2233c02f208007d375d128805619761400186f2c5c000a200e08001801be2800060800823001ee480384882f40004037464002c0800f6b021a4c81d461f42c006402a684001e0f8f7000804a3a70007808000652893008040a0ff800008080061f0162b082b00838f170001508048080064900618081b0080686b0002a083441c1698006a09173f7000024803205c2a0007802a430000a0802ddf00122480080800d1f0023d480460802897003e408026080611b0084948078080023912da2c808408007cd001cf481a208016690d72f8804e0e96dc0036c3e370009c0ba438003608254f5000aec80660800c6d00a2c0803808001af00b9f080a8080020b31930080100800fd90205e0801a081a6b900008c805a0800a7f009538800c08004bd080051100512100420800035080007f92b5f5001e03d7e0000c0d41e800d6136a7c02cc02f95402820723400070,
  0x6a100000c041b18003401e480001e0800469008b5c80120802987019aa08008a92cd000460804819000b34804a08013c30100d08124080d5970001388102080037101e1ec80420801b6505676083240800d3f0af5d8813e08000e508004c7046f8d00020804e2b0008a8800608001c1c3a16c80f60803c8503bde081961dc43c01087458b40062027b20006008006c5abeba08072080c51d005da4800c084fd2300032c802e01f158000e06b59c0024080114513e994800c27866c000a048228005006c4180024080017f09c730801008040db0053d0804408157a50001488034100004939924081f808000e308001a5056491004a1cb364008408013bb365224808a080020908006bb00b1a1002a0bfe0c007208097390025b88042180ee401aa0875c5900005080a008004b1008d908048080044f1c3ec0805c081c201000908809408022b70046e0801a2c828c00480804061042694801208052e5006c28804217213c003c,
  0xb1eef80020081af8f001f18805e0dd4cc001e876f30001e38e98c001a49f3400004080118d000d3880268172ec002e0800f29000ed0803c0803a87009ca8800208073ab003584802a08007eb010e4080704be9a0004e958f8c016401a9e400fc611674009a08000b5080028d084b110074087621700002880cc08022bd066bf0811e080026b1ec684808c9c88e4009037d92401000800061066f6c80660800095080013301eed10062080c1370020448022cd6008004405a800003a0800e2f006cfc8062a11778005e025d4c00de0801c2703fbd0810e097404008c36967c003a08006d300b8c8809e33c03401ce01d7d002100801b8309ca90801806848000048d41e800b49850b000021dc50400460807e7d000780801808ea77f00003080266ca0cc02dc37d0b400580805789000d448012085361100007880620802c570b47cc805a,
  0x8000fb01c66c80d20800cfb001da883c0095c98002e086715f00003c804e080016f020ac080a2080051b00d8cc80080800443004004801046c76400260826df7000400801208000ad015c5c800408085db0001ec801e080154304000880ea0800301014c4c80022586400034080184d0c5fb8805a088d0b9000024801a080dc510027508010599c1000080812c0003010cde00078080026b39afd0800408010a307039880784b3978005a08014b1022494800608017b9000d98819208444550001bc800641b78800061199ac006c01d24400c808172d5000274804c082c13d00027c8006080366b01c050800871dca0003c80f588003a0a58ac001808045130034a48056120ae8005808004b100469880180805e2b00910880a8343b1800de449e740032080055d35165880fc08000c1080016f019071010804174003b8080060d01fb3080686a0280005a08009490f551c81c20802419001e888130,
  0x8005db00517c803c0802969030f348018293d34000ada85d8005602966c002a0809787001708805a48118c00289658ec001e0758e80078190788000808079ab008408804601dfc4006808018df0156348006a184c000460801d5307694480cc099976f00002480c608007f700f810814c080673700cdb8806c0801693071da0802a0801eef1150fc805461e6dc007808036e9006a6c81da08001b11fc7808382293a24003038000038afe7cc00602c4f000080803d21008e00801c0a642800180818cb9001038806c08001252e5240802408000b306c378806e0801b41013bbc80160803b9f009ab0805c088c40d0000888052092cc4003887f35c006c06a97c002e144a500056024964001c08001bb02ee9c809208012b300353882920fb0dc005a0a31d00050281c90002a08f11c000a0830f0d000228804a0808bff0009bc800623f8180186,
  0x806ac9004690802229b89c007208008c319d8c880a808bd559000078800ed9ddc400280801ae30439bc803812c26c00040800259059cc48006087f6670000788044294f2000460801b2500474c803208032d10010d0800c080a7230012e8802a0800a63010294801c08012cd02637c804e0801bf700189080a2080cb05004e8480081e1ea4001625d730010413e598001260aa740462670fc00004d69128003c0800f0b0039c08036047ea4000c05c01c009608103390000f0803008001b700dcb0801a08021dd001dfc821612c010009008003a1d28e1080b405b0a800d8080009502c3c8808408003d70093d08058080628d002d60801869c870001406b0380094b73ea0006e080035f04e05c8016051228000c06d5c00078085462f00009080780813a030011a0801801fbf0011a08042070006cc85b81e3fcc002c0803d2d013bd48022080e4d30003308026,
  0x31821c00aa22e5e00048080026900c1d08054379738000409eee0000c08009ef002208801e03018c00ae05ddb000d801e900008c8be7d800c467782002c60807f5b0009ec83d808009c70024c4800a08038dd00327080720808fab000ad4803e0800515002d50801c08011a70d0758800608089c3010ee4804423a404001e0a1f6df000008803a08003d11ab47c802c14ef0400400800e5d23b59c8038cf9b8400060cca6000c61dce24004208001c100a330802e744744000210d4b0002a0803d1f0003bc80302ee38c000c2c13140012080024104e880800a7a29bc007e08001eb00b370801835d3c00140084bf8500004080281638f0000808bc54b0000a080820800ae71383b4802c5d2c24001c338c64007405addc00400801b91054594810a081cdc5000a1081bc0f57e802a00809b6f0005d8819e07937c0006,
  0x13dd00005c080193102e0a880820801421005274800825d884001608010253f232880261b1804003401d9c4001208000fb080028d068971000c11fef80024080bc1d00ae30815602a33c026c04b3d400b408000c1080025f017d2d0072080177700b20080040800db70015d8803c080010d080062301e181007e2fe6a4005a0803b390150f080126137ac0006c527a000e608013070086e48018090723d00001c801e023608002e169ee4000c086a2e900012c8048080035f07ebc480324d3800010008002770800301035a01003608057ef020bbc806203917000f027d2b0001c1dfbf800680802d4900059883f408004a9080a0081343e1fc800b408b850002a0803acd0195ec805a08003b9007b6880b28071140006046008003608002590d6cd4800608012230d074080565efaa400460814dbf0034c88036066dd4003c3795cc000208000b308001eb0555a1000c08001150db1e8800a,
  0x9095d4006c1ea6e400100800e6b0c834c8012a05d380024080079f01c0e0805a0800e8f000fe480e6080aa002f406422800b4b880b003601b1d30003608023d500164c81a401b22c0010473c1c00060800d811726b0801e08001194f7814801e2e1688006204c474001c0801d991b6a5c800c143a240050106e5c004cd89774002a1537680066019fd4008c08003df207a5480466bbcf800080800ce50039f8801c08001370e23e080187d64300020080640102219080540800d2b0071f8801e083c7910001b480162056200134080036d515228800a1ca454002408024cb0080f480600d767c003e7a4b20005a05346400b20800aa909c6a880de094956100002482120800b11b9c678810e1b56b401e60a00c0009a0800e7d024ad4801a0801997050288808808004fd191c88801208000d3045b4c80060803f0b02aac8800c,
  0x800b5d034b4c812a08040f7059c4080188dcdb0004e080004929de4c806c08001cd00cf6c8002041c380010080091d430a2880844b4650003008002a108003130092d100b6721c9400dc081572d000834803e08000a708002390420b10244080ecc9000828822408000490800185098da1007c27f9a8005408001a5262980801a302df4000a080a4ed001a288026080fed70001c4801e08011a7050150800c080039725bc68801e0801cb701f44480cc368564001001ff8c00362d98e8004a08005cf008234810e05199801901b73c801641f346000401570e0001e02b2fc00080363bc006408001af0534e4800220490800102c2b78002408002c511d720817c080277f064e6880e20800e1d00120c817c08120d3000e24808255fb180012758c640020025904003408092bf0003b480620c1b88001208012cd17bebc805411df44000a083b3c9000048807a030a7c0060,
  0x44f7c0054038604002a0801feb0015a8800e06c934005208000670d56d8800c0803f910038d0809e080020b011e0481b60800a93026d288006727a9c000408001cd0d557c80c201d5d0008e08008e12ac87c801a1f4780007255e70c00760802ce1000b708012083ea4100003c8002080009708000fb525cc9004c086898d00009080d843aac00024080033b020c88805a080082120423480540802bfd08dec4806812b6cc000a16fc0800863c95a400169aff80011c080275304ad28865452136002404bef200012092eb5500002c801608002e340593080060806511000bf4804a0800293013f70801c4538e80020080179b00e0a880060b5d24001c08011d70f12cc803c08129fb000204807e10cb00004277ac5400540ccb94004eafe88800446c241000400a7250004e8d52bc00600b62a4002c08004a90304f480a826ae44000c,
  0xd58644003c2ffc24000a080028106ccf08030080118d001c50803808000ad107f0080062b36e400962e8f88001c086a6b5000090800e43e494000a0803b810227a080080802b970afcd0800a9ba0b4012008004ff273aec802c1003840052039c0000720639e4000c08003b3164bbc801808011c5062ae4805408153350013bc804a08002d72690d8807e2a07fc00601f125400e21949e8019208074dd005a8481e6068c28000c080070940b6908050b4bbd000581572c00014cd1fc8002e0806bdb0054fc8014099dfc00420856d3100005080182b8ca00010080003b0ede4080e002728000900800cbb0052a080640592f8000c08002591f068080800261800066b0c8cc00180ae6bc00300402c40070080065308006f7002a9d001a0803ec905d25081540805da302866881e21869bc027c0389cc0036080021d5b9540802e,
  0x9a5130007e6e573c0024080059503d2d4805e094764f00003080720801709170d0c80240998bc50000248008a020a4004e0800925003c28801208098b9004694800c08eef403ae297140028c3d87f80030080051500493880301252c80002080006b0800125467d050012082f47f000140808a1b1b5c000a0800c910028f8801a08000e3080032b01271d001c0800347c8c394803873237c0040081dd3d00048c80e608e97000a00800f470382508114080ab0d003cd8810e081c369001ac4803c02ef4400360803af30012188048080701f01747880322e61a4001e074768004e080710500b2c4801604cc50003808006fb16f8a0800c164b4800281dca48007a08486ef00003480dc08105d900042c80c207b308053808009fd0021188014080625f00047082ac0254f8000a080017b08002e702058d002408029e30125648042080002f2242c8800e08016ed0069c4800a2fc5f8001e102b040038,
  0x359bc01680815bed000d348214080394008cc51b44006a04b1080006080019100f8c4803c0514d4002c0aac240040081b8db00068480380f254c0040083886d00006c80920828bfd000b08804ca9e540010209a3a1700000c8230087543d00005c802e080002508001b10c43810056080a10f001a84802e0f6a68006e0b028400220b1c1800080831ab90003088024080092f00f8008078080c9b500013080363f06d40412123d80001e5f3cc4000e0442b800161aa84c009e0bac4001182e90b000141a096800de301484000a08c8f590000788080080134f00167880040800047096ed08078080094900696080500850ef700020081aa206c84008e08030cb00069080200803ffd01bc7080a0080020b406170801401f948000a08c84eb0000248044080109d0378d4800a08000c1b97dc8800cd1ca60005c080351700f08880940804a89028d408308,
  0x80002906faa4811aa5fb7000da2d51a400a00801c7301be04837a0800e5d1b51e8800a0806ac90016bc8012054cf000420aa502900000c8116080008906cfa0800aafd33400480269f40008400a2c00060401200040080257300c360800808037f304ed90801e08007cf004d44804e0803aa503a028817e026bec004e0802bf900b3a080e608142330009dc801e080015b01ee188024080c457001f10809a02aad400f014406c0524080204710bcac80280800dd50483fc800608009070046c8800e46ba2400420803cdd017d6880d00807d09001ed880020804eaf001b1c80720804bdd034c90804e08e09f500002c801c0822a050000b4806602e530001e2159dc01ec0bc8140038080144d004a24804e0808cb10005b0802a08024c501ae648030080c0f1000c2c81ba0800443007968801408001150800463033c21000c08005d105ef28801c08003f101fd10803ed1e24c00160800757007d88806c0801a4d0067b08152,
  0x86a8530000a480160800e1702afa880e0081a0990001488018033ed80016080118d0f7fbc805408017f30062648014080065b1070ec809c11e5f4005a080061702a2b080a010a8b002480800b9b001580800401cfc8004a0829d41000b14802854a32c001408003d706b1c48024080a459001e0480841c96fc00d6080017b0267908060038c700084772a2800480337f8010808007790059b8807ec0dbe400b00800bc3013de4803c0314d4006408005b30194c4819408027c10056b48108082fca70001dc80f42a26f4028a06e7380006080610f00202c80160801999002d00803e0800df31cd1d4806cba69f40034080afb700023480a808000a3022a4c8030181d640086084f96300027880c00801ce1005a6880069599bc001201bae8003c08010f31a9b60824a080a9930024e48006080008901fa4080080f8fb00046080434f0141b4801e080062f02bb78800e08002dd9036a48094,
  0x222e8009603b8fc001c02a594004a08007bb08008cb00215101840807f13016458818e177adc001c53b554001a080d6430008808028c99ed0003c02707800260804bbf00095c80d002d03c004a0e5ef801f20801a89027764840650a4c8000c080158302ac90806008000c50799508032087a9f3000064801834f0240006080044545dc108070083ed4700009080121b8ba400480ede4c004e080033d008520801e080206301dd6c804a0a9250021c0863d80046080091d003edc801e0821cbb000150803060f8700032081c891000e54805a077be8000a0a239f100000c8062080146f000c8080b45b5748001c3be9e000ae07fa7c01d608000ef0800655021f29004c080bae3001bc0801a01b04c003a02464800441d5ab00016081f07f0017dc81dc08215f300056c83ee080024113455080d8080305b06d92080186ad43000060807fc300e3948008,
  0x4415400da0813b3d000fc8801208012b30025ac80040f3f5400620865cb3000028802816ed38000216108c005a0307c002bc0806c7d00022881e808089c30096c880040812c130023708030601bf00006131f04001a08073f300d2d080dc1138c8027c08000df08001f718e5210212a43c74001c080a5a900084c80242cd75c0024080010708001851a75350032bcd4f0000c0801b910042e8800a08085b70094a4800208152f3000160804002b6e0001408049e10013b8802a080030100a564802a082c497000170801c1281a8000c09ae00006e0246f4007e080003b05ac98818a6747fc038411489400140807d63003ae4804c03b70c004808002bd02f3dc80623b09c8001e5356dc000a84fbb800380879d530000b880bac26dac000c77607400100807af900179480320e3368002a0814513000dac80220942ec1000030803c0816fc70003a88008,
  0x80144d022c5880360e20b4000a080335f0113e880e40804339017ca08002100002f78430c802e065e80004a425a74020a0800e270017d8814417c090008806eac0000e052084004608eb2e50000188024133e30007e24a914002a080003d080026b125a01002a4ebe14009601b1800018080245f002010806e01c52c0016080006508002a5024889003e020aac001608008f9002520801e096c09900000c806c1600d40056080249b016d60802a0802d4d0042f481ea0800ce32499d8807815484800200801f3909dda880640462c0005a40a37c01fa0800f25001c58802201ca4c00082b843c00d008019970fedb483d408705c700019c805408053950047bc80a8303c340004080010d188604801e089b13d0000c0801e7f581c006c080048146b5ac801a37a31800240297500088029220003c080abaf002238801809537990000188038b52638008e,
  0x1a2868005e0800d85007914800e08001853152b080ae0dd704000620f8d80010080003b080008b08a199000604e2dc0032080014b013588805e0ffc54001e1bfb4000321c52d40006143cf000700945300014080f9b9000ae8801008009eb3bcf888038080a8e5000178802e03096c0050080020900c92c803608071ef0047f0800608040f900231480c008015bb00815c8576080059500377880c620944c00c00824a3d0002448018080079f019ffc8022080036d261d988038242918006c59cff0003a080011b6da6dc801e080018504cc20802a0803aa504c50c800280ead8009608d08c0010db953400ae0cc660001e08003ad34d664804a0d6eb000162b5f0c002001f5ec0048b9536c01000800c6103bb8c8078a742ac007208003019fef408012080fccd0016ec805a08008e912afc8802008090c500af188208084a13d00013882c601a5dc0072,
  0x5591b400221d7318000608007cf01719c804a0922df1000038800418c510001a214c3c002e6b184000440801dd70096e8800a080127d04a6c48054080085d119394806eb97e20003c198de8005819a3e8012c0800071072f60833c77806800142a4000000a080a11b00762c800e20b49000647558080092020a14019c30483c009816d7f400702025b402d008002f500f81c80c84fe914003c08275c50000c4803a4d8680000208005170443b480220628c800200f606800960801a2103898c801803d96c00280801d9510bb9480182a11640068080013d01e37c811e080594d00bfd0806808005e710804080c40529c8003e0801ebb00aba4803c0fce5400040fdac40008080024101e5d480460801d7b001560801ac9ff8c001e0801843023d1080be0c4b3c059a082b201000600807808da500044,
  0x82b1e30003b881de050904004208007e1044d4881280800049a46a5881a208000df08000f123a9cd043e0217f8003e289f4c001e0804549002990802206e01c005408029c30dad248020c1307c0004059454002608767e7000170804208004cd004724809a0228780006380cdc0006021ae00008080002f08000710b231100600804337004a308010509550004a0211cc004808075a7000794868a0ec7c8001e0292c400302e14c4004e0805b2b00fdc080228252f4001227a9380056083131500028c801007e2f400380357dc0054080089f04698480b208a60fd0000308170777310012c0802ec306a388800c0220c0003a080027726c6f48032a498b800043565200018080307109369080361fafac000608e4b41000018800608015410012cc807845db5400aecb32e0010e0800443003e04809808003f51b920c849608004e10065e88056,
  0x804cf100548c80060803b7b0083508018080021d847820803c0802e07000cc88024081dcab0000e0804c080187f001518803020b578000616c79400060800fe9005370800208061c9001bd481d4032f8c005208020890096c0805021f56000160800eef00264c804aa9b9a0023e2c3e7401a013a4c4004c0802033139c7480060582000084080597b0032b8802073d588001208f75c00482effc4005a0804ab1027730801275aa2403fa05395801b80800fbb00110880465b9104001e9dad0000300800043041d60803e0481fc005e0800c7304b588800e0ea73c00fa080005308006d302fc29001a0807d390002a4805a1dc110004608033fd000bc480780804963001fec805a08024fb00dec0801a5f41b4000c0b573c0046079c380014080063d007b40804c02704800a404cf60000a0800fb5016704800202a068004008029870148688128,
  0x1eaec0090315c6c00020801b7301e5c8801814b078002208015c5051e1c8056dc0d180024080008b62930080dc0800511c36a68801208ac6c0068080332b0009dc800a0800c2f0c8040805008cbe43000020831604443c01e20800653351a9080061ce2ec00660329c801ae08016b50070d4802a7db2a800320686e400d608058bd00049880144eecf000280802add0208e0801e0835ff300081c803c08001b185878c80480807d1b0187a480200819b6b0008248042080016fa03fa880220802069003a2c8026080a83b0007a8800c01f97000a6088ae83000084807e19b28800060840a27000294809e08015831bdba0800a02dc3c00380819ad500011c80b20c0888046208012730195e4803c0808d4013e08006b9ab62408354147618001a08002930b6b3480660213c8000a23e9440014080066517560c800c0811cdb003c7c803c09250f900004480061bf1c00012,
  0x808fd5000d74814607567001020e23ac00f60803aeb00412080b208046df03fc2480ba0454f801f80b6b08001e0800a61030924802a0800335080040700c9a9006e245114007c0812ff5000fe480981611c40018086c6d10001ac808208001b13b1bd0806808026f502ea00803c0804a8900eae880220228cc001a080035b6aed1080340801951000e8880fc987a500264080035f02cb6880740808923001900806c082474b00113880842831600058085803f00009080ec0812adb00042882acd089400150420ee000d0080a32b000300809c06b478000208017bf25e2d4803a080019908002cf0731d1001808493510000608012cfb37c001808004cf5915948080904d14003a1ee268002008127f70001d8800c20f90000a0080058f0aa1c0801815c810012206134c003408020ef001cd4801237df4000867bb03c00340845a0f0000e4806207d498001c080010f0730508162,
  0x59538002c2191000018080bb0900035081300806745005bb0809e13b4c4000a086bf830001e080660bdc8400080916249000014801208000e915e7e0801002dc00003c0803001034e78805a0816ceb000234800e08027ef003848801e07b92c0010080c1090002ac8012080357100f6a8803c884940006c086940300007880440814563000160807208047dd00c1cc80060800d791c75d0800608044f90009348030034754005a0810a2d002e10801c0895080044029510007069069000e60805347000bcc82f808979c012e0803c0d00459880dc03e2e00084793878017a0bdabc00f2080042d0f1d0080ea08001fd09779c805e054b700002083705d0002d480400800089092424801e0800071038850800608271f30002ac804207dbe000320b5964002a08011a50a5d28802401b0e000c4450288005006296800640800dc713a2b0809e028094028c,
  0x861080012080289f0006c480ba08024d70030a0800621031c004e09e6af1000008802a081eb0f0002b4806a020c1000da0855aa700022c83ee080047f00f90080380800b9b0455b0836a100004905e0d4805064f34c00060aab90004e1859ec0084da82d4003a0800e2f041c88801407b8f000642db988002c48b150000c53dc58003a358884000803893c009a9ef820000608008bf01863c800208001b700931080a203d0dc001c194a540092080722f000ef080dc08003c71a62c8801a499744003c191a94000abb588800141668d0000a01cbb4001883b7ac00960800bcf002fa080b004184000a60ea27c000e0802683071e188544080080f003630814608000b3013f848046c2374800380d55d8007608001bb0c2ab4803201a16800120806c8f000514800a0800d03056040808a0fb844002a,
  0x29b9c80020082e34300006880cc36ad0002ac1ea64803483af83800760801613002184801205e638005c0807e5500181080960801231013bdc8004080011b02dcb4800e08003f10038008088080067938a2d080060803f65000654801e0821b8006cac4d30006807cf0000ca49a934007814ec1400080801a2300672480840801c3d04a864802e082235b0006188050129a580090080637f0036588006266c2c0004080b7ef0007ec80140800cb504277c800408684cd000024803c11f5ec00900816ec5000954805a080040f6ba43880c84ea5280016089e15500005480900814741001e24804808019ed009aec84c8388134026a080546100781880302956f8002a3f9bf40020087c2c00065d2ac8004008b8ce1000018804208023e306e8d48032080157d001180809021de2000308d350000460745d40006081675d0000d8802a0800fd9065acc800e,
  0x166458003c0be050007a08030a90009bc800604b29000520800f4f00b16c80540825c6d00009c801a36ab500066080f48b0026b480060ab01a7000008801e061564005208043a5008868822a0866d2700004c8036035c480006080033d0049dc805e1fbff0003c07cb18003c080005911a840803e08012790051f48658029304001808003b9080048b005125000e047588000c08159950004d0807c039b88005c080028d04ee80803607418c002449645c0048029794004621b070000c63b718001a30549400700a1c62500000c80240802db5070c44801808000a333176480420834ad70003d880201000059335798801e0ca79c00660803cd1000a4080840209c8004019db680066080312700eed48012080b99300049880020320b400160454380056080015100bcbc803c09ad1400be08011ef002268800e0b0f8c001c0caddc0066,
  0x879c63000104808a0803d9d0230c080ac205d2800981b2558007e0800281006c4c802260ee9800020285bc0030034d5400100367d4001a080010f19594080244d0cd800dc08001bb095c40808a080d6e100194480c8080ba25003a1c84a208005935b8f4880f8020038005805fc58003e0fe8f400160802ce3000bd080500816723001f70804608073c10109d4804a080031352add0802885dd00005c547fb800d008cd49f0000188024080146f1c5d20804a087821500003480164b2ee0000208006c502494c8058647db40140080221b06692c800a080095f260fe8807a970dcc00580801b47000e4c80ae20e368000e37e07c006008167d700016c80100808f4b000294812208d75fd000028802808174d1000528801408002d7511b20807008020e30018c0867208133cd00039c803e046de00028080148d016d70804e0801525038094803ed67fa80042080005308000890458e50046,
  0xd16ad800ba06f174006e0ab278007e11a47c00040800c254edb2480740800be900a85c813807fdfc00060801c73002dd0800a081636d000714801408003df037d8c805a0802479002b6080060804e8b005dec804608004b103bd1880240800ad96b01c080900805e270191a0807e05670c00b60803ba700fc38819206204400d20803bb9000890813e02c384034e081293b0007d88028080b66f00283880780812f8300019880b008008db00744880100c29e800980b6174b00000880160800359080059f0046bd006c0e34b400420800b5702a06080024fe14c005e080156720eda080540811333000918803c080063d370080801a08025ab000634801e052a9000120847dc00a217f618002801b2b80012080095501173c80140b9ed4d0000048006080006708e000827a0f318c000c2c909401080a68e400a245eca0009008002a50bfe80801416c528001210477c0030,
  0x706b800340774c000120804717042e7c800e084d90f000100800a08006ad0eb554801a411b380022080002f080005904e3b502100801093011814806e08002590af9d8807c6064800012080526100321c8038b9ea54000455c4ac003e04df9800229635c401f832afe4049208046130172b08174080007f0800151054a09001a08001911e64b4801801cde400040886129000114801e512280005005dd60002a08005810c27f4800c0fd39400481ea4fc0036080cb35003b4880e20a6e53b00000c80ce0807d5900093880c608000df1c4f848034080222b01730480089188d4005e08029bf03b8388042094e15100002480029cb530002a08aef5900004480600e380c00702ec2b400082e150c000c0936a8d000014803a0801f510b88c0805a0800e2700117c84e2080009702207881723af5e4000e080006b107b28800c080e9690001f0804009141190000308048080041bb43660806c,
  0x245c40044070454010819939c014a05822002700805f65000bc0800422c0980048776088001e080548f01754480542d9e7c00140800c25001b34802806ba2400920207980054618e80000c1619f80052048b04000209d9c0005808006df015870804868868001d6080a80b000214817208007c906baf0801208060bb00033c803e03e9300024080006b14f84880580801efd00b868800c58b9c00020080eaf500170080fc0809d6100852880826b2e9c00ae10024dd002c58805a0800679202cbc822a080490d0017e0801e0805c77000bec800a080044320019080080800c6d0337c0800a0811e6f0001a48026085360008408055f300084880522a1b3c044059608c027a080f0770005408072052c14004808046b100369c800e08098dd000c70801e13618c003c0800a491951fc8054080928d008adc80240c205c006453ce5c000e,
  0x467a7800e6080894d00407c80cc868034014a08010af03de708528080066517b40082ee9b9a340004080618b00024c8006028ad0000608018431b660c80064a5b780018080028d1e3f188050080e1e5002fc88012343e7c002a0827d97000070801c0498a8000258c4d4001cbd4a1c003c0801c33007b6c8032601a60002808a524b000030801a234a94002208196370009a88032080052703888480160800dcd565668800e05dc1c0028080690100027c8024083fac009c084103300003c80d408002b305e384813e22c4c80112096d15500002481a008010fd01c55c82020d08f000b02b1470001876f90000100810a4b0014a08072080222101218c816e08009a90abae081e2035974002e080f305000300801a02b634001808033f101e40c800408009050064bc809208113000840803167000f28801c1a4cf0003c08005a70a7538802a1ddf6c000c,
  0x637b00009608093d7004bcc803c0e29ec00781a760c002401e2c4004403524c000a0541f800500f882800462774c400aa2e6d680016188a84013a0521c800ba99ef74003c02895400540c7f04001604a088005402b50000140849c80088026d18002c638150005a5c64a4013e08008050031408576083464004e0827cad00015880040813823000f30806209842c00280800a63c6753c8018080009d080026b03f33d001403d82c00dcae341400360a5a20003c1358b800021541cc0040041a840078a4742c00780887aa300009c801201bf600038057eb00010023010004e0800409006eac80120806fbb00843080180403e000120506c4004e0f4ce000500c6ac0004e080082700595c800a080071f130110800e1255f40016,
  0x80028737da60810a08006c50027ec814e0367b00006080013d068cf4803001ebac003801f9ac000a084f0000080806a3d00a4f080ba081df2700074c808e08048e5008ca0807808000a315d0b0802081ebf000103fd47000924e4b2c01d2151008020008014a10515f88288080298700917880129ef224000a080109d001500800e081df750008a480c00801d2100485c81501d1d0c010201ec40002e050c4c000e06f8780042096674001c080d9910006b4801e051510000c341088009610000d311b1ac800608006a314a00080a2780144001e08027730b32808030080025f01b4e0808c12248800760801f7b001bb4807e082824f0001208024080023b0d5a9882d008072cb002328830608000ef0fa25480260816789001ca0803a08006cd2757cc8068bbaf2400120806ebd006718801e078b84003c8e342c00b40801613043ff4800608002690120b08028,
  0x8069c1016618808808036ad00043880a4160d60000a081412b0005f480080801a031997fc80660800755021d30801cc4c51800380800cf72713a880460949ec00140824d3100018480185d79f4001046892400020800cb5051680809a0ca3d4046808003050af284845601daf0001a2fb18c000c080010106859c80121ab2e00022082392d0000848002251fc8004e0807fc3007a74804e10000f114032080280395d0000e0800dd5009b5c80580858661000234808c0f94b4004813c774000a08000970222a880e008005d13633f8802e069edc002c8f98cc00423afe50001e0805ba300370c801c080071302d534803e0800a310068e0800a08009773fa8e4805a0801a6b1a3658800e01bbb4002e08017e90c47a08050a970c00054080ebb10003588036023f0c001c080004908000971022dd001260c2d001940831b8b0001a880300804ed1000758821c65d3d000b8,
  0x16637000280801231140580800808063b30189708690082179f000370805e031e5400a40814021000184806408455d50003b4801a080035b436ab08010080a0b50002d0802a097e0c004e052bc00090080243d003d20801808001371346d0800c02d07800300801cb5105198804a080a2b30050d480e21eb6a000421e82ec00680822a87000c1480de080041b067ed080040800be90032588008041b88004c7cf0200066080300108271c81d001991c0010080229d002c4c8030125784001408000970c99ec8016080fb2f003de0803e10fd3c0082080006182c320802a0811cc5000144803208002cf028408805408f628100004080fc08004a36a547880b224bfc401bc080715900938482e26060a80030082e8a9000198800e3fc0c4001e3a90700028590ee00192057234019a0624c800180800a8503d35880660a954c0034080006108310c809806757c001e,
  0x8085fd0001b8800a08017f302c40c8008080156500119c802847724c000c0802429004a4c804e18a7a000425b664400140806c5f0121cc805e082e4770004f880ba08e698f00006c82120801357000ce0804e0800cbb10b15480100322ec004a3f5e9000c60a2402d00001480120856ae90001a0811808079d500801080508920d0000a084b0d10000cc809c66348c00060800175218ce8801408496cd00037080121e8b7c00340803e81000a1480360800fd92f0598802c1204c0073c08003b906b6e88050082bfd3000208801e080032b018524805e0801ce1005a9080540801ad50008888006080556f01397480125fb99800305bc188003603daac001a080028308002ab00db89002a0829ec700031c8010d93ee4002a08001bb00a41080501de750010e08000ad080010d01c8a500d00831ee900027c80680910f400280802fa50172a4804e0814ae9000ca8806220bfc4001808010af0011fc802a0fa8100030,
  0x803127016a408006022b6c009650f688002c081e97f0006b080520800eb1001f7480ec09ffec0244080dc2700021c80b608020290dc940806608009fd00f494805e04c9f8003602ee84004235ca1800560ec1ac0010080006b08000e30e3635008c6bd0dc00345050a4007a0800209cdc52880b80806c67000318802c921ac000420803c1700997c800a2e318800320800515147cdc8022046800001408011ef09bd28802e0800dd301995c848e080098f09abe0817808150610000f0801467c988000a08024a10006cc80440b1554009a0801d0900a15880068121fc007a2b707800120809715002f2c825e9dbb4800100816a33000258800218014c0006080606b0139b88004080006505a120800c0800125013e7880780802d3b00cbb880b008037d50007a8807c0360000062080568f005c8c807644421000c0080df4b00015080b605a13c0376080021d04c60881b8,
  0x8011ab172710802c0c66b8002e080049300c54c80860802ddf001e7080e208001bb080065500ae3d00502454d400c608003f503b8c0809408003711b92e8807807c7b8004a0812fd7001844816608064c1013c3882280800313080035f009ca900d2080050b13d99481d4080038b075b94813ecb92b00020c6a5100076080010f05337c8002063a00002485f79800040f4b90000208009e30056248024080254f003fac809064c304003a08203d10008108260c005300016022584000808015bb01d894803caf98bc001e0424a0001602b91400a808004cf0083f4804411628400cc08034d30044a4820e0228d800143a04c000160800053266664803c0b499c000eb5a480004e2fe954029a0800c0b007130805a1a73d4004604b750002008095bd00acd080900800fd306f05080286a344000aa08066e3007a8c81b41db9ec00780807dbf000b7c802a,
  0x8163f10010d8807e48b5fc001e0816d330017c0807c0ea52800b4080010d0800427013261001e0800f5306009c8050080183b004384808208001af080045d02bf81001a080003508000f11bdf6500be051450021040251002fc080543b0059a880640800295080074f007111009c0802c87000738800e2cff44001c080201b0dfa348012080002b0d5e40802a080486d000564800e0206900036081516d0000d480040805815000eac814a080008b5898a8809e064924005e0800f4742f69082487535c000063f08bc0012080097701411080280800cc7002dc080420803e0f000984803e0800a1f1a194080760808a5f003834801a6b39e0004e1726dc00480801ef701f45481bc31b6640232020148014c0800125042800808e7c7d540018a49454001e08021c7000b288002080091d85910c8064080004308003fd0d06ed001e1284f000208061d0000a080281300069c80420801fbb022ab880c8080cb59005c48803c04c0700010,
  0x128cd8006c0800e210018b0802a176fa4000a094c1dd0000188006114c6c000c34e66c003006eacc000c08007cd03986480fc080856f001a94838c08040df0158ec82be107b40000c0805d3d0017a880040800a970a656080fc080003d08000b53c63d900e00800ab50041a8807801da58000a080015d0324cc806008003b911dce480080824c3d0000d480540c6e61d0000048154080060d002f348012080031ddb4b608008147a9000423af67c0018ce66ec002208002ef6b5908801a0800b650026448010182f4c003603a3c800324f4aec00520800e87064d7082d208002dd030fc4802e080001d080059f0f65710266080aa81008194835a286bd0000a0f6fcc00c2080576d0074c88004113b50000209ac540040086f97f000024806808011630126dc801002ed7c002408002599e47ec8014080018d0999bc801c080621d001ca4807e08262c9000a98800e08fd5fb00002c8010080c9050001d48032,
  0x8025d906a1648122082338300013080340815f9b000bb8802a0801871000e0480320202f0003008017cb009bf0800a081485500012c80aa01b78800349a356000481edd7000780806ae70049e0804a13328c001e8f819000360800097080011b0189a500480802c170245bc802e2737380032080155f00c8b4802208010a3003150803202332c00428957380030080207706a6488036097a0c004602ddb000c00240f00072096c0eb00000c8002052c8800180807b4f000688815a9b5e2402841000065dbb06c84360800d8b81dd70821e063154003605c0d8005241eac4003210000670b4fa0801208057b50019cc801e080089b00874080360804717011ac4807802674c000a319fb000421eb3f4001e0800035cfc5d0803c08023ef0008288066080075593662480f2080276b0422d8802a080402b043414800433960c00ae0803c5b0024f0805a080035901d55c80aa,
  0x420a800320238e4009c0bfa4c00820d8378002c90c2600024116f7800f00800e4b398608809cc49340006a080016f384384808622bb2000420800bcb24cbec80f00803b8102e9dc820208001cd06c168c2c402a51000840806949000378804431946000240802ae3002a98802a08016ed0011bc803a0801dd7002c70809008010af07ce90800802102000ee0835cad00036c800c0841aad00012c802a6d97b800024a8d54001e0d050800300f8be8013607716c000208181990008a88196081474f0000b480121ff2780014080202d0165b08036080127d0c8bac8010080029386f9f480860d6af80042080046304070c800c08045770003d4801e080e4eb001d6080901da1400024082b373000c088034088404f000030801e080055d0a8d448020080188f002f3c8042080010d03e030804e022814004008025b100414c80849fcb7c0120026694063c,
  0x87970f0000d0808809b8e001be63e3540036058fa8001e080325d02d0ac800a08035ef04cdb8802c08000a7080013d18437100520e3d3c002001f154001c03710400802b9aa4009a0800653087e408078080e8e5003f3080062d027c001e08003050258d8801a082e41b00023c801e080ed5b0003288022080707900723c804a084ac000661c25440040046c1404500805a5b0004a48026816758037e08013670030f4804e08002c501a8f0802a08007cd001d5480e20209b80014080047f004f10800408082c7000cd88006142cec0008195844000408004cd08005b3003d5d001408000ad24374c80605331a40010080060d0fbc9480500b33a400645e24a401f8080143b000d8c803e1014b800120802e0d00ae04807c08010f117cdb48092086bd2f00005880460806427000f0c802418b0f402a808008295a371c8166080013702e788802a080006516bc9c80600800a390221dc8066,
  0x803dc1000ed880349d6c20005a0800c9d00216c800608020a101aee080500800e87002140800c08000490ff2a8802a5b1c5c0064080024b40731c81a67fb7c000120847d8500003481900f6f9c001208015b500dae8814a78cd8c0002438f40002a02e114004208008dd0309f8801e027fc4008408042c50004f4810202d82000342ad7b8004208006d30708fc818608283130000a880600cc3d803f808015c5036a888090080a0fd0004788024080035903a7f08036080241904490c80460801dc5000768804408141830003108034028d58004e2e2c6c003e4b22f0000408003ad33a038802c080033d00c8b08010080849500e910802c08003b9066338802a0810873000e8480e4af2304003c08001330800151028145020808039bb00ebd4808a0800679006900803008bf9db000060807e03f90c00541677fc002008005d5152b4c810205fb4802f8082daf70001c880363a0cbc0056,
  0x806c290007f8803208043e700f2bc800401f65c0012081c9010002b880500868e8500003880280d2e28001417a4a0006a08065a500570c806008000a7080015b251a55001e080063d0027f0839e0800da30010f4808a0c428000520d7dfc005cdb5af400a208001b709b4a0800408001eb08002b30346f9000c029040006c047ef800c826387800ae19151c01666ab7b0020619097c00221992600078044d30003e0804c5700af948022a85a30001a080371b019db480421a9ed8009408752d10001508014080245f000d28800c0bf950000a082cfc30001a4803c081002b000a8c82c608078d300494882089227280098206c0802400801549001258802808201ad0005e880481b5148001e08007c30544d4802a080003508000610b2039000c071370002c4e50c800dea7e324003a080e9b90017b88048080035f221a78803e08019c700160480825a66480008,
  0xb921b300000480960805293003d4880f63c3424023a08104b3000d28804e01d8b4000a6ecfb8006c08003710a72b081d602d064013e101ac800109c9948002c0805453000a908016080679100704480365a47e800c80d5de8006c01d1b00064446e38001e08045f50023c48006080205f000ea08060080224f032a60800e20a58c000a24b190005a08130c1001314802a390918013e08009ad09c36c81d60802a9701e44080cc08007d300bc088030080d265000a788058081a47f0000a8802a222054008408029d700e73c804e06b760001208023d50a92fc800608026050034508006080006b08000a3192fe5003209268000160f24b40326080429100e84881c81817680060028b6800340800049080015b8ee21100420812f4f0031bc803e02d9b0002a13fc9c014a08079cd0005f8842008031030589188016049c14002a080045d04042880120d24ec001e,
  0x1b7e403040800623006654818c08b762f00003c82a80222a4001e08001153f9e90801608007b5001d34800c0325ec005a08a636900004880321c847c00d657a5180122083af6d0002d480280800eb900e3f4802a0800665061f80801808054350003308014a170b800120f5ffc006410233c0014083268d0000bc81609b74bc001a080071f0056e08030143e4000160af80c0518cbd95c0046b33628007e0825cfd0008ac80020800ad9001a0880282cb96800240800829075b40803839cdf0004208001f708005f30128cd020a0802c93027238815a58236c001832721c00300ed15c0032080215908c870807202272400761c59c0000608003051d5e3c8006080019901156880600807d53011e68804808fe11100001880025d7e7c002271dc90004a047354009c02230400700488640098046e1401960805e07008da88032,
  0x85f1bb000210802a16f7c400c837837c0058083844006e188fe00070b8b3c00048080062b0707708006081da070001bc82821b71a0033c080009501db9881aa0d6314002403a1c400620813fdb000ae880280815091000138809808008bf389618804808006d9074ff8802a4bc254007608a40cb0000188032160b8c00600800e570dd1ac8024d0b9c40058080010108001d300ff9d0020b65dec009403b6ac00801ff6e4000a08059030100e0800201a90c00480fb1ac00048c2884002c30d63c002a029578036a08221c900122480c82057fc009a080009703c90080024977f4004e0802a65003c20804e080123701da4c80a80800f95026044807c09cda4001e08024d701f7408014a2d71800103186180002086174d000064803408010bb03126c810e036270002607b41c00041167e400780813d1d0005048008,
  0x3855003180801e17102960827e080895100a73c81b61186b800760733ec006608009a300b7c0807a02513c002403428c002a08001f733d150800a01ac34004a0806c8f00024880722dbf0c00ca080172303bb5080720803bad00285c8014080075701613c80220808b09000240800c027b28000ed2fea400180c3794100000480a20801d4b0f1a688028c4e168000c080d7210005d08074358648000484a14000026c3b5c0006070a30007808001bb09d6c0800c175618038e02273400a2634a2800360969ee500000c80200286f400584a56bc002a0205f800140811baf000cd08474041528002a1f8cbc002e08000b51702388014092f233000010800404d478005c116e7000103219f00008080dfb5003ec080700800049075c60804e0827b21000d74800206d240000a0b6814004a0bffa80004,
  0x8050350013ac808208012290022e080ea0de90c002a08004b100f40880920804bbf0086ec801e099b3800363d264400180216bc00185df094000608001cd080035f03ddc1003602ef4c0058080077901a52c802a0a9a70005a08044d700bafc8026084d263000050804003bcd000608f47b00020080201d00e3b08012c96ecc00760801091001140803e4cab94013e08089b9002098872a08001c10e7ad480147081c400060802a8b04bc40801008329b70007e0800608000b304070480500800cc70012ac800c42b50c002e0a2480000c05d228008a0802065000f6c803e08125470006b8803cbaeaa000542b01a80004080005308001010dcbf100e6080009d07b554805a0808bd5003cb08010031230001816542000545bf03800121762a4005408031a9001ddc801a080004330fef880400809ac7000468803c1347c0006c08055a9001a5880140342400118,
  0x80d661000aec80083148dc022e0800e87306128804e1154fc03ba094c96f00003880ac154080007e08af0810000b4803e1a81a8008e08071c301884c80360824197000180801e0801a930040d480560880fc900003880420a49d4001e08004cf6e24188028083082d0008e880120a8594002008006a3008354800c91d08c006a08008bf0432788054040b3000080b2e80000a1cb7a40054041c4c0018080010f08008ad0112d5002008268490002bc8072080f56b000ad08046080156b0985d480421766a0001e080011b698ebc800c0acc11100000c800608c40000a208000ad0537b4800c08032990177cc803c080664700f27c8060128b5c0048080009d02673c8084019e3c00240805afd01c47c8054b7093c00260d80b800a0324a38000c0708c0026a528f3c0246a56660023a59123400261ae96000120800a7f00237480de080018508001f300ba41004e,
  0x24068001c08368330002a08002083381700017c800c222bec004208d1c000240825e0100009880e2084c4c500003c801408009593fa46c80042340fc0044351e440070b09a0c028a087220f00008883b4065a20000c14f69800c408003553ec100800c27f7c8001205472c001e02c268000808ba769000088802a080100f4b977c80220800d2107a460804410c058008802cdd8032604415c0024091d8400540b0b3c000a02f26800121592ac00380823a2f000134800a38019000aa0804783009ee4808211b398001829167800aa0c638c01d831c10400e408aadaf00005481be08000832e2080801e7147cc002a08005db004c9080302d319000220800257056034805a81fbb8000602aa74000602e380005008d6cdf000020801203501400121416f8000a08001750800463010f2d0018,
  0x80254300578c8016593b98003c080001f886080802c34589800540803413001e808004065b9800060adf4c000e0466f0001c08002e30076988032088bf73000104802208001330d97d08024044688002607877c003c05d1b4002a080261503f9d0805404e9b8007802667800061f8844000c0c954bd000004804e260b8800640800509004830800e0800805007e8c800621c4d8001c086c9dd0001b0803608042dd003b7c82581c12d401321ccc5001b0080007f0707108020080a24d003b90801270c2f4006c08029d7000d64806608374cf000758802a9126ec0052080123119ca70822e09c4e3f00000c8020679654010208065000280820b6f000240802608007f70666d4804609fdf800329ddfb4007208000bf020b608012106cf4003c0806d0f000fd48088432084003e081ea570000c880cc0814d73000e208012080118d48c01c8012,
  0x8011c50018bc80420800107d9b3d0801810a1200016080bd1700198c815c08d5f0d00006c80560bfe90004e03f11c003008022f703d32480340801709000c2480e408003fb004524806e0801697004768804e1a170c012c2fd374000a0801feb022e008002082bc790002bc801c08024850082448054020ff4002040a29c06ea55d0780012081e3530000c48006080c7190004b8800cc33d4000160320c4007e0800853003948802a08002c500567c8002255140003c28a06800600801d21000fe8804019495800080fe4e80018029bd8009aaff5540072080013d064cb0802418cf78002408011f504d6a0801e0bb554003c54c63c003208060850077f8800a08000e3080071f01f8550090503ae4002408050470302f4801e03e430000e03acf4002846722c00920c53c001c604233c002c08002dd01ed0480c4080241701cb3c8758,
  0x81183d000d34805208001f7043c0881140a2bd0003e0802659001c0c803a13f4400042b73d5c0158080028701ba3c812608001a5019c4083a211f024029a049a780028531918006008132f10001f8803c0802653100bc0800608007b500209480c6083cb8300022880720801a11016164807e0b4048007e08000c102df548018aff9d4000e0801b2300518080120820dc500008c800a0801fe7016a5880140821c2b000aa08036038c240010291f6c000c083315100024c806608016ed0a1430801e080155f00be2c8018080074f380eec80205fa9c4005203d7a0000c08583030000488042083f17500003c81f2080017500a3e08140228fa0002423357802ec100000b080003b622d41002a08305fb00072c805408078d3000204841608019ab0052e8803604aaac00160800095055c8080083c3130000404ba080014080570b005e40801608006bb0229a4800608003d100ac08807205862c0068,
  0x807d8f00035880163ec73c0062822c9800100803acd0221e8802a064a64006c080160f00401480a2080dd150059888090080092fbad9f88074080009544c96080a008095ad0001e0804e197b7401b808040db0007f4806011b3e40010080009708005a701dc7d00180cc9e40008b3c164003c0802bbd06f10484a808001f700876c8032025ce8002212a314001e0c30a8001424cd60005a080095508d68c800c0800cf702b82c8028656634008a0800025080006509bd91004808007ed0032a080300801c81004d40800c08420fb000528802008024cd08d2088058080e903000168801ea4228404b282a818003a01e12c000808032f301139c806a080187f000fc080967a6ba400a808000e508001012f481d00020801e710100c080600c4900006c0800d790876388042080041b03df1c8028081001b0002f4805a08001af16dd60801a0800f9512e33c804608006530808e0801808000ad0b87d08014080046301cfa88006,
  0xc838e401120878c970000908014080811d010538801c08000c7060090800e0c5f0c000a3cc900004403e9980028080e7610003188030031e48000c081ffc300015080a808004190041a08018082646d000090803203162400185032ac004808007c305bf5482341a4ae405582b5f6400a2023990000a083bb9900006c803042d0bc00440800c41001fcc800a021660003008024af001ec080de0639fc0048022e6c0006080066513e7388060cd05d800127c6a34006001c92c002a261ab00008080214904da20802a081d7eb00044c8046080095502d00080d20801a2f0d32fc80c809e764014208002a503e6588056080199301f5c4801008b15bf00009c801a63a26800a2080051505f1c4815c080950500017c803c0802a97002e7c800a08007bb5562c0800219bbec004608017ff018030808a0807a9b008cdc8018080013d08001850233c50008080161b00691c805a,
  0xed79c00540c6b07f0000048022465c00000ca42248006844549801c217ed840046040e18000e6ef5f4000a03d7b80066a889dc00c60802cad02dd808200080004369c08082340380d8001c50aea0006c457518000c0804d59038a30803008003971ad330802a041814030820167c001808057c5002e24818c080033b07f414806601ddf800340800d8100acb0802408006fd0081a88014080fa0d000f408070080652f00942080780803d1f000870800c08224ef0005b8801e08000f11a5fec804e08003b3035e80800e080040f526d3c801e1ce188000434faa0000c080013700dcc8803c080a837003ed082840800ef94cf35882040859657000280818071738000ba0800e211204e480760530a0001a0803d7902edd4805e16d490001805c4000006086ff61000084800203b2900052081f6c005c08026b300081480580300cc0218,
  0x85319d00003080200971b0001cb1c5b8004e0801a2100594c800ec97d000064099d1f500001881040800a57009370807c03691801821d9e3c029e080017b010968800ec477bc009a02d6a801dc061bd000220800ac100624c807e09fdb0005c0816655001018802208116a500327c803811f1d4001208004450e00e0802e0a49f2500000c801808028c1000ccc8048080037108003d1006a2d0036081d07b0001f880260802f4d0028fc82b808008c3696e0c8016080060d0e6190803608001a300c744801a76cff0001c08086d1004f98809c05b02000561ff4b4016c97a22c0050080026bdbd304805408022bd00221c852ed082780024113c30001c0763f8000208009071a831c8016029118003c0803497001e30803054beb0005408014210049f880387e1d7800340803b7b00d53080240801a69005418815e0803dcf003dfc803c080a0010035b4805208000e50114908032,
  0x8216b30004508120080898100069080d408001bb080024b05c2490024c4ed600048111250002220310c008065d46400161324e0001e5cea94000e087bc800420801231024a3c802e083983900016880023144140034083069d0006e480961861b00078080549d00c960804208000c708008a5013ca5002608005f3003b908072108c44004e19af50001cad82a8003c080075545fa20808c030ec80006081eac700070c8028082a83f000a2c80bc081e94d0001ac805a8d5b0004ce08001af353f9c807e08057770093688072059a7c002a095795b0000108078043840004601c0ec004e080623b01390880600801f0f001e48800e08003a118ed948102080187f02efb8804008000674aa6188074135d3000161f5e94003c080002b080026b3209ad006c03a50c00305e131c000c081014b0001a4803c8eae2c00683d2a9c005e08088190006d8804228851c0012,
  0x800a97036aac802e0806d0f0105c080262bf384002e08007cf012af8800c0801e6d000780800e0800b11057a04801e02dfb8006408008e104b8a08030081db25000300802408005ab05164880186a06c8004e0803a5101ad9c802035595400280810e07000c3c814a4261c8010202385c015c0ad2bc012e0800e8f0011308072b7bc6c003608021af001820800c1c9328021c211f1003b84fc6e00020205d6000040804801000a38801e48483c00140826a350004ac80700326f4001e1a36280026530a1400ea1c7d2800ca28d2ec00e40807ed30001ec81466db0d000240803c970406888030d88428001608018ad02913c803c085f0330001ec800e4520f8000a0800be902b404802a02df0000b620bdbc00de080166d00170882ce0770f40302346948002e4db7c40032080040901b3888028080003d063b8880cc,
  0x80001708000bf14ddfd002e080094f5d3db0801e0801f7502ebe4801216545001680803469046f80800c100031d020b98805a5a4d94004e08008c301e6a8800c080002f0af50080200bc6c0002a9f211400ae5ea5d0000c919268005a08048e503e7ec801608018b3009a68805c5e0fa00010080003505ab40805a08179bf0000b480120801613005a48823020d0080132080251301918483820800eb122c620821c0803fbf008a18801405e340000a0801391009c0c800c14e5e400d208004b100dad0804208009f50418d4800802776c003405454c003c01a5a400f06eeca4000202a518004808b9ad90000688006086c8e100017c80460845d0001e08002570800935006ded003e09458800120802a1d0007948016075fd8000c080035500e19080a4640538001e0800bf5002dd4802203fbe8009e70e00401c208001850480f8805a080c4a500017c83ea080025f4c60408312,
  0x6ef9b80042c44124007208002932c4f90803202dbec005e084d82b0000308012032d0c006808060530012dc80d83113fc00220803b030004f8800e7a18ec001003549c003c080008b080050305583d002c081069f0026e480f41279d4008009069bb0000148058023634002a2193f00008080036d08006a10080610018080035902e4908028772020005602258c000a08000a703366082a01ef1e004aa080871d00105c8006280000368c900806e1dc20c00160801b550860e8801a4ec9340036102a18000c3446c000061dd88c005204e8d0001a080004f11c99c8018bd62b4001e08039a1023570802e021a1400320800101011890805408029d700abc880300601a80052080637d0002f4800c080430f016494802c78e974009608526af000238802e0800059080008909b785063e08007cf03b3f080600803335091630816ca386d8009208001c10085e48024,
  0x80047f17534080b802dcf0003608031210028a480243d9b8400ae0800551007ec08092080bfc00640d464c0024080083301ec6c805a080496d0115f880146db7d00054084df6b0002c8804608000e301ce8481b805bfc40018081174f00016480280800ceb06d65c80200806b8700094c808e080042d06b9108230080819b00049080580479a0007808e53000de6b9eec009c1a4d740042080016f0f211880a458517000220316bc015e0824e75000170800c1f43c80012080006716eafc80122b69700040b8089000360e808c003c08104530014ac800c080a9a30006cc808a08002ef1a3280802008006830143c081a808008bf0056708008b7682000fc640d6805fe677a0c00203913cc001608001332b7b8080020816ecd0001fc802e080063d87e6a0801208000d308001752a25bd000c129c2400720a5600001408014453ac8b880044fbcf0003c,
  0xccef880074046af000180817e150002e083d0081bee7000b40804e08008f500858c801808007c92249dc80080250e40022099ea00080082b319000ce08028080cde700045081e60806dc301146c800e081c5290003088012080d60f000c4480400801b05004914813a0800cf700655080ac08012471b28f880b48fb29000023969ec00120c7ee8007813a7b80190b91b580068080438001e02c23c001e556790001e0835cc500020c803a080009762ad20800c08004e1143658806e04e69401de08000650319b0842e08036ad0041e48076029bf800aa0a1d967000014807ca05e94006e54bec000280800209068fd080320aa764000608000a308002390b79810022b342ac001a1155f80094773220009c0821f3b00067880120801afb0293ac808a0800a1300483080c608043390006b4802008012df003c8c803008001330243448064080bfe10017f4800e01a3200210,
  0x21242c01fc21e9dc00920423c8001808127d30037d8800c0d3ab0009a1323e4000e080c7fd0067408034a13bf8009e09661f500001c8168082782700038c814808006f112717c806e08057d300046080182cde30004c2fbf98001e080014b26ae9480de08ebb4300006080380812e050003b080780800b890019c080060807f6300fed4802801f314005a0800095069390801208000835b3b6c805c02509c004208000e908005510111710082081e58d0000b4801408000fb01c3f484c801cd6c001c4d1aa4002a03be3800360803e810180e4802a2014f800120d17fc002a036c90004408013d908186880101474f80006a9eb4c002a080098f005388807e0aee0400f6080774b000ae080260801051019504801c0803be103b2a480f248ca4800ca0cee2c0092080033d0382c08048080027706fad0803a080394d032424812e080085f01e9208006179344002e,
  0x11b4e800ce2321d4003408044ad00f9fc801208018a703b5b0804422b17800180801115112c788064080b2150066f0803808009c706df00814a01fb0404f2798548018c245b3000ea08000896e6aac80106753cc001208066970187988060080887b0003a880560800dff0026fc8016ce5bc000140d260800520e2f7400542c5c8c001808273730005f4801a0813dc9002ab880420803fbf00586c801ca224e400d80801d7b191a3c8066028410001259a8f4000608006f710d580808c0804c33002408801c297e70000c08014b700df6880120806ae7001b3c804208052eb0088b0808402b188000e0801d0900375480281a6a540018159f8400860803059033c40800a08008bd017f9480600816b3b00026480540b23ec0060080044900f48c8192080115916aee08044080024b18b5e881780804193053718804e033ad4003cb5bbdc027c08049df0114e48074,
  0x7e22c005208a4b000ae0270540098d36cc400ca0800bc3434cd0814008085b7012f10800a1dafb4000c0807bb3002f64809c06327c001408052ff00067c8022772260007208735490000fc8042080025900f1f88006092ff4003608000670969c0804a0800a630048ec800a0811c170026b880481699c800a408009590153408082030edc018208007130085e88072020cbc003a08000b308002f502bce1006008013871adc608014ae009802700aeebd50000088318342ff8000408059b10004e0807202ad5c007808042cb008dfc804e080014b05aa5080620801a2103067c803c4be1ec00fa080021d012540809c08034f10008288024080041b0e1b408032100003b6be1e4804e0800595009f40802e081d66f00081c81a008000e3b3950c8070080629f0002f4800607201800660250bc004e087f83100003080142310e800100807dbf000df880300a8108003e17ba54000a,
  0x8000534346a083020dda44001c0801d9f0ab8c4808c08006b9005e9c8048068f6c00240815f9b000b848054080153d0c0cf4800a0800a130022f8801a17066c00280572940318080014b1f278c80a4080dded001b34806008011a500eb3c8022317058002c080052700412081ce0812e2300035c8004cc8d6c000842e27c0064070f1403260808ee7000338807c080025f00daa0804808013d9001c5080d808000670661208048157a1000266d9f84001208002391aa9e0801801cd50002a0801afb0024ac80100801093020a6c809008020ef02534480c808c0ec009a08000a301aad8801806e958002008052b1007b58807804be4801620910c4021c0803ee70016c4804c2765f40038a518c4016050affc0012080283f02f490800e033fdc00b2196c5000120264e4005a0869275000078800c6233a0006e01ea7c00de135028026a,
  0x4b6c000780251d004ee084530b00006480700803a27002ab4807808001b1008d6c8048080102b009b04804a0801c55035b0080f608007c9b9e174800a080175d06ab008018021150001408001e700ce08802408000c7080018d0246a10022084348f000414805a085d9470000d8802c76577000a8080007108001370ec5410058083391300021080960801a8700177c803e08018e50011f880223498540042c5a4e0023a089e2c000e01ef1000720808dc5000784800465b20c026c091bac006a1bdb7801b210000bf060a3c824a037f80003c0802e2d000e288050081643f0004e8801e248ffc002e067d10006e080de9d00610c801e08000670974d880600804091000898803408008e103a1d080380805d790017e080aca0b1f800180807d39005928805615827c005a08b498000475aef00092080009d08000e3030fd500460697800086080f3d7001f94800a0827af900012080ea10000a38a1cec8036,
  0xc8fc0001008003550af920803208008e94d4db4800c01a324001c06855c00061ab7a0004a0804ac50107cc807008028d9001dc48012023388001e0800133232a4c80320800a490019588042070f54001208001910f8b00804208000fb012de480182d4f34000c03c4dc00100778bc000c0237b400485794d4004e039390032c26066800040813c25000b708032224374000a046428000c080e7530001e080200801f670034a0806008002cf007d2080ca080096b003bc4804e0802d43039ff0800208007274710bc80360da6c0003c080085d28c0788046080417700465c800e46de6000cc08000d30164a88198339938015601c10c0016080004703bb80803690e2bc0032bbba900004082641f0003d88030081d6f9000618801e4c05cc00080800859001cb4804c0fa9d400323bf300012602cd5c00ac08050770003fc804e,
  0x6b1b4000208000e31605e08006077bdc000c0801b8303e80c803c09093cd00001c8012080395b04e3e0804808004a308ee10808a0804eb501e1f4800c83ed6c00e8080748d00ce4c80540804a4502025c804235d76800d82a43380048080089b0d4568804808013c30036a8825408000a71bc470805808008bf004440848e08028c10e05b4806c0812f2b000fa4801204e638002a071d9400b20801d3500f2d0804a08015170061b4801c08035810009b480240da6ac002a0801fb507a238802a0801a21014ebc80f008001910333fc801a0473e0002e080315d00180c80b409f87c00140802f110021bc805404546c0084a62a340078082842f000064803440391400500800dcd0ba5fc80120800611008d68803a08132410000cc801a3355c0000453c628001a1d8fac00061e0a7800460968ac0020080033b01aa7480a80a8d040340080006b450b0481b67538700458,
  0x8020470156bc801c0802a9d013464803208011a5001628818608c9af1000074800a08013810cd5d88036080ddbf000894801a01f3780162084b56b0001dc8006080079f00797882ac413bf0006c264058005808d3a8001e08004bd0197ac80ba0826c530007c88006303d74024e1038d000ca093636f00000c80261d1d700016813204006ca7261400c60800335104700804ad5aa1400826a4ef8000608005170054b480920809b590001a8804e082b0f100037c8084029bdc001807ad5c000608017bf0057e880400482580048116ef8004808013f9005a18805c0801e950044008072c7783c013011b4c4025a082187d0000888058080293f0008888074089870001e081b79f0005fc800499b4e400920e105800480a18d80346080006d05c64c80b4082b0af000054801a0a37feb000010802402f288000a08001391582a4802a0801b3700a260801e,
  0x81b27d0000cc80685c6fa400ca0800029062d00825e044994001408001e711123c800c080793f0002cc804208000a308001eb036081003c157838008e0804eaf000c6c803c06a7ac0068080b37700066480720259c00028080005908943081920844f1500003c802a0808a23008d7882a8038de8025037bbe8006208006410096a480246b7bfc00280804e3502d5ac800c098e2c000c09ab66700000c802006ec1400ba0800f5903f598804e05c27c00a03b3fac00c80a90b400841dc464004e0801da70012f880160673a400da0800ffb0efe78800608035170017a4802819a34c00260870a0b0000b081ba081444f00264c80ea117618002a0800527004c2c83d208000ad79dcd0809003eaf0001a08059bd0138c4809c080201d0007cc8042080023baf27608004080041b0da058805a08000c5036c3c803808004a3003f5c801e08001eb00e1c8803c080d1d50005008066080091d103b748030,
  0x80004308000890b1761004602673c003c3dd1b4001e08094630005a08318a2beb001b00803f5f0015f0802c028198009a08005170108cc8042080847700390083ba51986401b60800397030de0807a0800607a8c8a48010080023903374480140800af302319480060820497001318800608b30f3000014800c06aa9c00421e563000400818941000330802614927c001208aa1d9000040800c231f68000a08004cd07a54480125476b00014a21168003c0212b0001e21d2a40072045850011e053c0401621aacf001e208c3cc00460215a00038c48a10004e2beac4004c08053fb00084c842208049ab001d18801c080035b0120c0800e08004d500840480541489fc002812a8e4006e02c870002404b778004008c4075000018800608012b501eedc806001c5fc00080278d4002413f214000601a4c8003a,
  0x7d56a40050a37294004608011a50637e08020080002f080018d540fe1000a01fddc005a19b528005c08247270009e080220803dc901e36c803608f0ee100003080440807ebb00057880280802395009588803c0800a7b42d560800e026ef400dc099894700000c804484982c056463c09400c00807bef00055c801c0446f4002a0800ddb0edcf080140802d71001238807604959c00aa52b508002e028d1c002a080071f5582288072ae420c00baba90000020080032b07e8c0800a784e9c002002d34c00222654b8003c1298d000060800469492e7c8054081a60900015c80540805da300a4dc8012080d535001770807a0d68ac000a06df9800060821fa90014f4801e4c14600036080402501a67c80380c5cb4001809669ff00001c800a0800b4700234080262159e40004a7d9cc00240800d1f00783c803024d53c003204aa2000c0,
  0x51e20c001c080b90300ad9480960857efb000180800202e18c00be07680000121406ac0242085ecdf000118832867ac88018808187070002f881ea08018f500d32c802a0855f000241a9418001e0b0f1c000e173d70001608040db05703c8054080004708000c50d0bfd002c095e54008203bd00000611d3b4000208000b50171b0803c0eb1180052080050b00b274801a047960001e0821521000b1480100864c2d000024806e08016690040e8801e23ffe40036048740003c621518005a98cee4007c03162c0330080e45300116481ce08080ad002760802c01b8680024080cfb5000500801858027000421e346c0012080019152b758807c08001af07be70803e0802b3300bb6480640802c170005ac800e049d50003c08002ab05669880540802329008270821008412450004108004113718003208003cb07273c801c080107b005afc8030,
  0x89a19300006c805608000e308001b10de65100282aff0000480800cfb0359d0800e0807fb50077a4803c021f0400720d8cc800540800071022df0802e080124736cc3c802a081c4270005a0815c505e18025e080008908001010b6035032408a7ec00b005ab6c02805cc7fc001855371c001e086b6e70000d8801a08027e300097c804c737e2c000208035ef02a0b880280802353004f9880f02372e8001a08079c90039d480180800d8700244480120801d87031f10800c030628002a0a5034003a08e4c47000030804217049c0014036a6c001608001750e2f68805a0803d37040f7480c00800259354c6c808c1fecd4045403ba9c00800800d3d05c8fc81da3809b0002e08031ed000a5c815e1126e80034080205f0372308048080079d0c07e080bc08007e1083e288018080006d043448801c0800f5b0072c08030042360002c0801f990424b8801202c5dc006c03cbcc0054,
  0x802b9901b9fc80742801e40048038f2c0124468dd400c00803eef025e0c80ae088c13d0001208038080013915427080d008016d3007950825a080010d08007bb010f0d03ee0800a21019500800808e6ba3000010808408002bd08004a30057f900040fd320003c084f87700010880080800a934842588042033c4c0114424364000a2ca22800260472c4000c9ebae40006080480b0402b8802808009550ff61880b408751010000f080720801529001854801e09380b3000030802408000c1080011b16ac890018082f9800300801231015708806e035ce4004cb934fc004a0801763119870803a0800259080058f0073150104080ba2b004484820a1fc96005200de7e0012201fa0c00467f94d000e40812c1d00415880240f0840000cd22f5800020568cc00064b32f800248e33f000121bd27400c408008e9029304802c01f1140012080008308000a30615f9000a02a4a4000c,
  0xc33885000004804e080ae6b0013a880100ba3480014080be8d00089080161b5e2c001408000e903de148040080008b080017502931d00386572b400040810967003ec48060082c50900083480840803af300a2248006080042d078cf08002082516500008c80ee09147000720800623c60a8c800c39c78c002c0803e77000a3480243d334c004009e1d5d00000c8024080013d071fdc809c080035500ea9c8012080463d022770800e09dbf40006c3abf806240800b9b6ab9e0832e80f22c00620804ec1000340801c0cd668001e2c5b3c000e08007c9012eb080300850d0004808001c1ad68c0804001b9c00018080363b07587080200800a850043708006b49c04006608001f301625880d211c5340010081fc9900008480148151ac0016080015d0b3e208018080135d0336f080180800bc3117f0080ae05435400080b890c000a080098f034080801202a5f4003c083479b0000548054,
]

theorem S0 : RSFrame.seg 52065197000000 52065197996030 0x410400000110500114010515141014414455554454515554515515555554555555555455555515551554555551515555554555555555451515515555554555455551555555555555555455555551545555555555555555515555515555555555555515551514555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065196991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52065197000000 52065198000000 52065197996030 0x410400000110500114010515141014414455554454515554515515555554555555555455555515551554555551515555554555555555451515515555554555455551555555555555555455555551545555555555555555515555515555555555555515551514555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065197 * 1000000 ≤ n → n < 52065198 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065197000000 52065196991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065197 <= b) (hhi : b < 52065198) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065197 52065198 RSData.cov b hb hlo hhi
