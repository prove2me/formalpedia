-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065134
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:27.761117+00:00
-- url     : https://prove2.me/submissions/df32960f-6a4c-4b8a-8b8a-37ae9606d785

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065134. Every even n in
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
  0x80551b00030c816808215590001a4813a08390910000e881a4080adf90010c083c00800097080010104b5c100120806f2f001304804608002dd0b80508030080107b003390801202e884000e676610002a08faf4003a080952d00493880da0807b3500125c80f008a14c001206d630004608020c3004a1c807a08000ad40d350801e08017e9001acc80340802807006ec4801e2cc3d0000c0b50c80024080222500a9b08026081591100223c811e08048a103b6b88528470b98003c0678600206080115f0947bc80b20842d2d0002d0802a095de7700000c80500802ce1004c34803c55c11400be08094e1003df88042080040f3c456c800208014b7045880800c0a310800a608004ff11e08c802019f49c003c0209a40016044208001a15691400780802239001574800cc65da4000a08000ad05a70880805d58d800c00531380022080024b02a57c8042080006b08002cf0547e10048080687101fd70960c,
  0x834c002906be8200244376fc8001a086837700021480040800223009f54801a1ca2e8000408a1aa1000060804228326c000e08000493164808028a0d130005408001b102b6f8800c080043f009b10806808008270021a080100801237039d808026c2372c003c0800a210189648096080038b0757308016186774004a060fd0007c0807525003978827e670e94012a0ac458005c080146b0072108072258d9c005458a29403a808007f70045d4815c5acc8c001e9d3d00000a671dfc008408243a300015c80060801915034698803208006172339bc807c032e2c008008264f10001ac807002757c00180802dc505c22c801a080022d048fe8801219022c004208000830957d0802808023590048c08036080428903edcc805a0801a69036ae0803208007c9c9fc94803c140bfc002808044bf02202c800208001e705629080040802a2503cb2880ea2cf25c00e4,
  0x8001af124e3c8072087ab0003208011ab495ab4801008009a3006264800c0277a4002c16da1c00b21a2b480186082f2810003b4821c02b04403f004932c002608000610e9878800c36ea700036037f1c002e0803cb5002418801e0d212c00480801d5d0012cc801a034298002a12ce9c000c080026502554c8052080021d08494880140801b3b0010f080188fd9400060081dc8d0001008028083c2a7000270806208015f707714c8156c5d5c0035202526c008a09694800140800529942ee08012080139f04621c80121096d8001057808800380800b11c0456880040800025062b8080240832ae9000708803c08000590c33c080960cc9fc0014080143b019fb4802808083d700362480181095cc016408033eb0369d480b808094e7000354842213bd30001e7f5a9c001c08000c70ca83c800c0813f87000f9c8002080ae7100a3a0801e2feba400b2,
  0x1e8600048080004315af90801e06177400ee080393d032a488036879384003808364b5000464804005286c022205329801806fe658024c080024b0d944081f85dda10004208f3f4000e081556f000310800605f0b4003c0c08b4001e2e6b7000360807807000ecc801c03cbc4021e545d70006c08150f70002c8807010c218000806f208000a08000c124e22c801a0801421003080800623d5bc00180810a8f000194800624e8a8000408002f51e03f0805608006d3051154806009dc9c02a0080b893000b84827650c848019804d78800ae089c7450000a4803a080260f002d18804e0a701c00960586b00018080006d08000a30478e1002401ccc800440800607002510800c0808003002c38803a35d2dc005c0800cc700aa8c803a23f148006e5863fc001005d0b4002608001374f48d08208080337901f7408006,
  0x80c757000398800a08008dd0d0944802c2b088c0028080a469001f74802408001752b5e94800e2ea1980022080121d36b61c8048083e15b0000b480140816cf300044c805a0802e1f004ad88034080079f005220802a080b69b0015e48006080003d4a7540805008008db04cd6080761788fc009251f910004e0800419087d548148081432300272481b60821d670001c8800220c86c002a01f7e000460805aef0002ac80e6067e68013e08005ab02847480fc088260300007484cc0be4c4000e08005a717fea0802e03294c002011b9b40024210a54000a08001a300d3f880180801af30036188084a0d0d0000e08003056198f48048876a0400be08008bf00b0b8800202585c001e080e171003aa8802a082b17d00025c800ad586a000c6080050300323480200809efb000184801c08005f3107cc4802601b350002a3cbc6c00a60815443000990804a0800617bf1bb4802a4c48880054,
  0x1617080034080469d000330804408003d10345c8804e0800e59031aec82ee080a039002710808402bd480372080dfc3003224801008994e700003c801208001bb080021d0426c100680803d19003670800c08007dbc560d880dc08023a7000c60804a2346c4001008bdcd700006c80440800259080035501015d003a08134c3000e10803609bd6c001e08032a7008328801208100b500051c802a11145000080a2dc000820253ec00320802d71000548804c08451810000c080508f35a000060c5a75d000004803008dae4001e081a1d3000188804608001af00bf4c801a08005810063e8805207a3dc0018080548f00dd348012080013d05904080504a7ee00094082546900034880180800c41008a1880680af13800240803581000bf0803008009d9002f9080e203db0c002c0800a57001c3c8016080013908002090c39a9059a0801835079fd482ea0801159001700805a08009eb023584801002ca240008a6650400160802cff003ed0808c,
  0x8054fd008cb080e897c5c00012080183b0f5844803201ba28004608010c9115764806608011d1045ba081b208019a3018bd48058080092f0238bc8050386a3400880803f370024e4804a080314b02739880120811519000974805e0b24b8004a4e3544002402674400125ef8b800d208eb7c0016939f4804560800059116ed480c6b4b820003c0805323000e58806c080d43300087080020801f3900287c800c080889300e99c8096032d58005a08007cf0ab64c80420809cfd000f5080962ace5c002a025db0002a32ef0400060800ffd16cc90801805b640007214239c0034080030501caac82be0cf138016e05f4cc004a2122280010a68ca8001a8e3844004e08001250800137032eb90010080101f12b0b8807a28ab7c001e080151f0a82788064080005308000974378810020051d40005a08011390026248006080002911b2808004080401b0029e88050,
  0x8025e1002d3c84fa080d1b1007060808a120bfc000c0349dc005e080427d048d388048080003b080013908365900720fafec002c08004fd00f0ec805239343800b60805dd700e44480060800d870707f0800c0805123000de8800ab0f9dc003c080079d0044ac80505ce3c4008a09287801781b3b28001e02e224002c1301fc0018080206510d4ec801e099d58000c0800fa7001150801077fb50001e51032400360cbd78007224bfac0006080cc43006378800808008ef1d397880b208001c908e74c814c080090701a654804c1a0994002008174a100058c80364482b80046080016f03bdcc8240080fb2f00173481b2080075710107880462048ac008a035da80056046bc40042080037700f418804015fd9800a4401ba003f001dec0006408166af0018d8800c08cd600032080679100271c804e4861600048510a300060,
  0xcd677c004a080012502e690800c052358000a08007d30048cc80720868b01000060808c02ada80046169e9c0054019a3400c825aa7c00be01d898004e03591c007a02aa4800066b8d54001619bcc000141bff08038e08019ab206afc802a43e67800325c5fdc00b40c1a62300000481e00e98b400c0080490d0004ac811e0802b27090ba0815c092001d000018800c2ee2d000180801ec700dc20800e08004eb0707b4800415771c003e08011150115c08004080025f95ac488024088f49d000030803215b17c00f608005572c40208028082ca730002d080181aa660001208009eb00c894809c080864100354c80320b62a00052080d23b00279c800c50537400ba08001750a089081bc1ab608004e0809e5300b25c80080864e730000348036024b600024a75498007e79f54400460800925001fb080360889440048,
  0x7b6b40006e36d3c4005a0800cf10ad990804c082cad70005588218233638007c08008294efdb08050ce747000a808000a708000b5016481006604d6e4003a0726c000de910e3c01220f6740022c08277370006188030081b3e9000f48801408112a5001a208016080762100981c818e080289f0008d881360bf58c0036082d6670006c080240dd268005c08017270aab40803c08006f101d948806415720001ec1fca2800380b2528000a0b0dcc000e080d45f0001a8804c080015d0d8750807a0807cd500240480660808dd9000c10801208000b5015ff480ae08023bf00a8b080242614480076080163908057480dec7bb400026c310fc025e65b5c8001c0800dc706d08080201738c00046080726701d97c81f408076f10048dc805808004eb003f5480e4080060d0080348096180ee8009e080184300b78c82aa080067f003e58800c51ca8000320b3b9c004c,
  0x805597007108812c8888b000280801945007320800c08018771a64188014484d600058080acf1000270801808174c5001800800c0801c730d9b788026425aec017a0d8388000a080011b1fedd48072898a100038080109300f6408142088987f000084811604aab0001208171950000c4801008078bf00975c800e9e26f0002808001d3047b2080420800abd6027e480120805a9501f7588062a2f1fc005a0821383000dc08058082c239000210802a080684d00d7dc804e097320005c080094f007828809a8097e4006e08001f7080065b00adf9014a03427c002408015c50c0c74807c0c9dd4009008000bf080018502ebcd00900801c13008bbc8084080006b08001cf066e65001e0800f530060008012080033b0294e4801208000ef028ed88126080166f01ee64801808025bd00699c817ca0e3ec00780805aa30119448160080062b00a8fc8176080486d00a5b880240800bc30bc7a0808e20c304002404e12c00180c98340006,
  0x1e460001c04a838003608003b9013bfc805a0801f51020658800c08cfa15000030801a7bf67400c0081707700022c819618fcf000ec0802c5703a01882880807f8700042882ce0807ba100e9ac8026131600001027a620001e081b7cd0009fc80241687bc000c0bb5cc000801a194002807b3cc0018092dcc005a08002e707d40080a40b8aa80144080238f000c50818488f5180032080028700696480180804549002e648028080abfd008a248018080010f015e4c80240c5844001a088422f0000288028c38e08005a0801343002634800e0804a03003aa8813c08000110800043b1300104b274c6840016d447b0001a293e0c00d208034010879888072080c311000dcc803c0810f790003a4801eb60b00003a08005c9432abc8050d14a6c00100403d40006083169300084080180800c77004050801e0800371076554801a080023900c160803a0803f4104b93c8272,
  0x2126400c60800e2700280881f808006650033d884582a1ce8001808653f50001a8801803b248003c0b4cb0010005ddb0000c0800095147378818e0830f130008bc806419f49400140c905c00160800883015180805408cc81b000018803267fc34003c308bb40006080062b01e9108036026eac005808003a10582e4800c480dbc00560800683002350804817f3800076100006d848ab4809e08065b900023880a608008ef00e55c805608180cb0019a08070080061f00558080200286c0081046fd6000ac08000a35dc34880120bf19c00321adf40003408063e90007f880ae0800b7b90975c8038080395b014744801e2374900022080232f06fe0480ba080120d0016f88054080015123937080260ba0f01000004801208018e5002300803c570b48003a0804bbb002c7c800c0822e400080cc5b390000048024080be150007348022080157f004aa0801e08000f125d0ac8002,
  0x808b0900449c800c08a0d4006c042dac007e0801f3900ea58804e0802cb700334480246d3c1c00ac46599c002608009250031d080100801c4f0410d0802cd84a98000a08109d500129c8002080010f09d3a0808a039ed400400800a75085c2c80500802fc300064c8048084325f00034480f60802bbd0b4f50801c6efaa801e208562b500015480f42a86c4002c080f70900482c800c08003f511042c85044680ec0036023e28007c03f9f0001e08004b1019eb4806e070c28003a025404006e068d08000a50517c002a744de0000611e1dc00147e85ac00dc32ee9c00ec2fb13c00360a6c90000a0800b996c7c8c80b60800bcb015ef0805802c340010a08ae84003a0803607001f0880622263ac00760800a930e3a18801e95532c00540802c69006f8480440802ec100643c80040347ac0012080038b004890804e,
  0x80002f080022304de19001808044db01d1b880a608001b70139d4800c0e64fc0242080335f0004608058086c847000030819e0801da51977b480440801ef70027748012080e6c50003b8800c080042503f43080460808a230021fc804a0800dfd223d3080780801ec513b160803c08026c30c0c28805e3d610400b0022edc036408002a544f63480ec080019900aebc8052080026903c168802002d8c8004208023dd0fe3fc803c080035f0ec774801608007cf9f0060801e0c4c5c001208025d901ad0080681b52d00006081cd830003f4804845a754000ccad7c4001e083bea900044080280814a010037b0808ab1fd14001e080222108eda0804e080ae610004d480c80804a8701a684808e080031d2e2408807a082bf210009dc822603ad58006e05590c011808048f7030f3c83002ada64017408012472850e48006080a5850001c88068080f2b10003f880a608089450093b4800208ce8eb0000288022089ff07000084800e1bd1f8005a,
  0x80359b069624800c146ff4007a0805a7f00159880341ce1b002840800d790423f8835408005cf01202081840212e8018008009ef1e31c8800808002cf1d89188036080fb0f00028c8004648d5c002c0803509007dcc8010429b64000c082941100012c80aa9729d0000408008ad2374c8801424b780010008000c508001c101e78100300946e0000e91444c0064081275b00039c803e080024b1055c081fe019b4c014407d75c0070080002b08001751593fd006e08000c708001190e3a8100403c930000900800617025c20802c221e18004c0eab7000180bdfc00012092ff400080802b5503ce5c817415025c00a2080191b06502080de5ba41c0102087cfa500002082560b7a5c005a080197900bf40806c60d51800540860f9b0000c0800c080025f1179a880d867a4a8009018a00800144d15f000121d3a14000a034e48001a0802a4f0005cc8066,
  0x3d4bc005d008003e500f2608030042f4000400231c000560803f8b00b89c800461728c006837b2ec002a14a7580070564858004833e08800121564d4001e08005cf0068b8807a085433700002c815a080026b220dd0800c7338a8002016d8b800060801ee3018de48016be482000061cc64400360800047080078b05cda9008408011a1007f208068080ba290076d08034085430b000078801408004a304a38080340745c80066034bb401dcb0179c026e07f2180020080ef7100321880040803cc70008d0800e08062db000ebc8034080012503d764803001b87c00782a935402ae06fac0001e0875c6d0000ac800a0804043000d5080de08008bd0092f4810208056e7007d10802c05fd6800420509a4000c080ba0d00076c800408008690cf324806e3d7bb8006c08021c1024280803c080036d08005f3004c590084027200001c24b5980042,
  0x7fc9c00343a125c00060800dff073e48800e86d86c00be41d5d00038080753b0007008028090c5170000308006025fec0018da663400060801c8d00826880120ce9c400025a43c000540816849001cd880f408001df03e1f0801a08108170043848066193b1003360199fc001c10dd6c05406784ec00080d8b2400303346cc000c76048c0048081d07700137c803a22aa00003208056b1005fbc804c0956c4001a02c0900012080079d013ce4800608efd4100002080100802921000a80803606054c005a213de000422debbc001244b278003e287f2c004e1b51a00028260d3000662e976400380803acd0096dc8112080008308002870abb110062078a24001008081190052a4800c083b1fd0001a4800e0858bc70002688096081c7b1000224800608001990092e08048b94ef0017802172000b0,
  0x8004cd080052f004eb5008c195c8c001c080003d08001d305cae5000808022ed005b0c811a083ae1f0001188004080abf50001808006025b0c004e312f480048048af8004e0806191000e1c800608001af0676208014080c065005ae881b6144ebc00fa080038f0b8f08803e02e33c01e67b0890026a18d94c00f6094a500058080025f066a2080262d143c004ecaabb8002ed9653c0074080e76b00060480360804159000e68801c29d1b000780800971002e2080060806869000234800c080014b00ff3c803c08005a70143348036043e4800920801ab100394480a008002ab0750e4827808242b9000094803a080b89300069080140800ceb6ec87880160801a17074574801e45c3c0001e0255b4003e1c60b80054037f60002e035b5c04e203014000d008016e5000a2080080765700012080037733451c805408007c30067948046080033d00fa088066021c9c0038,
  0x5681001ce0800199103b7480340802ea3000aa48036167d000024080068300aa88806068698800320801ecb016d8c805e24c078004e08017330016a480a8081c9ab000834800e66eb9000d6bdea2401823f54200010468c0000a42a1ee800e20241440014aaa44c002801cb9c00200ac8a4000a4b17580020080f48500012880883f70c8000828d0c8023e9f03cc010a080094f358d18800a0d2d140014080121d12cf4c8060080004303fb3c80400b1114000e1d7b2000280aaa3000260800c31224c8c804006687c001808005ad05c06480241ad78c00620802da90029f8802e02706c05ba080398300bb28801c3ca5c000060449dc001a1df80000a69b490c006203e9f0011e426d5c00080ca60d50000048064029e5c002608007bb31f6f0800a08150430003fc81b0,
  0x8026ef00084c807e289e6000563478640076054fa8001e309fb40020080803f00ebcc805408005bf700394800a08aeb03000090800e75115c001008003d786268c805a577320006809f85001ec081c901000a48809010e8f8011209b34c00a808014bd17c604809008027370046d48008080ce8f0001fc801c21483c0008080155f0067c4804604e72000c2082400100031c81f60435900180880bf00092c7ff7c0006080d7b1000140801e081e265000974802808000e30138e480480801241007764800c331e3c00422e34e800e40800b8d02ff40811a080103d0016bc804a534908009c080003d080005905ce410040424bc000685431f0002a0806c5f017ffc812c08012df027934816808000c190487c801c331ca40006067cb0003208011c500946c800a0800c5f0159188050087923b0000e880040802c8702f4308056cbe80400120802e0700cac080a8,
  0x81522d0002388064623e8000600471c0000e2e6624000a08009c7002070805608001a300ead4801008035bd01bb3480081ea4cc006a525d2000540801633000be880180807ced003288801e4ba41c000c0801273001a948014080061702b48480880800d871866cc801e2261400044276cb801126fd1ac04b67623d80066cc49bc000808031a900dd5c805a08004bd03875880ac080042500654080780c4770000e080665b0041bc80300288c4002a18bf800028080118d09891080060803605026a0c8008184ab4007808006bb0022dc80b808010731020248002028bd0008279170c0026066b60018408004d5004e48811a675cfc029c09e674001e080036dbc59d0804008006470864f08038031240002a4d0bf4021c080052900ba44824402c0f4004408f534000a08001a30096f0801e08016ed000a8c806208001f701f370809a,
  0xc3f04f00000480c41297bc0116bc7b9803462e944c003208011ef034be88078041fc80064080004308002830856b1001204cca400203afbc4010c01b744006008016e1009e7c806e080214900be48807c83a6c0007a08003fb007c9c8030084f59d0000d480460a9020001e0801b2f088c44807a084f87700005081980809c97000200804008013c301f380803808001910303108004080e4cd004488801eb2967400320800b9b00969881fe080d9f7000a6c805208d9a804a60804de10013f480100676ec000c089bec0048080051707eb348078080026974676c800608023c50d37e88068080027700ad688076080074b2a8f04802010187c001c455d24001208002095b1ee0803613ed740024680f4c003016ee3401680814ab30002dc800608004cf006c90802c0800751228da8803c01b0a0001608081df00021c800205e07000340800fad010ed8809c01c8900044,
  0x4cc4800a8080003d08001670563a9002808956e3000048800206787c00340800fb30cf9b48026355c00000a0ca65c00d21133e800180801069004668805a080123709f2ac80260e933800640809a250005d0802a0800c07001254806c0800c5b00348c8080218a7c0096080f8dd00363880e4024490007e0926b4022608cf10f00001880181309f8001a82f55c001008001eb017124826003ca9c02e6080013706ac98800e0b4824005838f364000208009231c097880040806443003600810e0801d9906899480c208023dd001f608064267e580030080014b07a41880980806ae70098688030c440c800580803c5b00f468802008000d304ba7880120d91a4000415159c001e0802363007050807a0363f40096080a6910010f080109f5f10008a080e6ad0001bc80060812c2f0009f081acd4c9d8002a02284c0082080016f02a0c0801a080001f115b5c8030,
  0x6d1340024b6b0bc003c080e09f0000fc800608001d3021c6080780807321001b9080608cd930002a8493cc001e080011907fce08030080089b26cdc0806e2446f4002803384c00f211d6d0012407b19801f40800511003b808030080358f006da080600800e2721ffe080160825c43000924803c080da1d002cc48048087f84001e068cd0008c080013d08003d1036c29000a07a4b40024a224e4017c0801c0900614c849c0a1d0c000205eee80016080247900c9fc80081c8a7c000c0a09f4000a0801a6b01f020803808007e1006dd0807c08009e30047288012080007f080022d05d0850096193f980048b2666800380800c5f08b778800c08002c53accd080ae08000b50313fc80060cfff8006c31b7700222083898d0005fc80f408032d10004a4802c02c974002a080037700416880b82ec5a8002c080042700f850803008016092edbf08016080718300036c8026,
  0x800f4703971480602b008c00125eeb28000c08001cdbfead08018522b40000209dbb650000148052083537d0004f8802608bfc4000a0a642800480801951001278803208013370121dc80700811ea30000e480f60806bbd00043883fc08000c75f370082e2080cde500174c8050070c540048080115f0bdb14808e2f1c900062080569b0024a4803404c584000808021f50007e480180801e2b03b234801c080051b002ba480ba407d1800d4081037f000eb080540497d80012081b29500064c802a5f74f0001008000837e5c70800c3d606800483a9218002c080004908002a10db8b1002804abe00020256a20000c2520e800420817a1d00050c80049eb76400481590fc00261043600078080a9d9000b3081aa6fc424018608037a30013d0805e0800c0b00480c80324089500276162734022208020b1002840806608002f902fecc80cc08057b50054448058,
  0x7e5a5400681867cc000a080ad5f000660801a0800b8d001dec800c8add5400c60802fdd01a3388070082bcf10000d880082ba818009008053db002c08804201994c0810453674001808027a701b91c804c080036d2f436c8032080a457000188801c08020ab00a6b080bc12c0c8000a3be764004e08613df00004880140912b31000020804602f58c003810d3a40010080474b028a648054b93f7c002408005e700738c800e0208e8004c0800295026ca0800c64a958001a08016150218448042080bb1f003af080060224fc0018080094f18773c801004dd3c000e080215905a238805e82a4b4003208100b5000f0880f008004ff02ed78884c12e38000a2080019101cabc802e080005903be208050080157f001040801e085bbcd000064800c0ddb640010080040704dd6c807e094c155000030801e080061f0376ec801404f624000a08352930001c8802497d9700012,
  0x18000172f81448058468b640008179d8c005e0800ae5017df080420224ac01d40801591137fdc84762e5b08004e019f9c00221f0578001404f19000c04c70500012cf2fcc00fa2b26a800022176b4001004806c00020830b4d000290806a08010af01aa3c800c080a693003da4808a07eb10019a08001a3008f9c80060841c81000430802e080224f031b3c801408055fd0003348034080144d0011048008082fdc00220800d8b0015308060041cd000ae03fc5400500801cc910654c801c04d1cc001408000e901addc803408003a9d5a62c80ba080a5f7000e888426080521b00e52c83d449c1fc0012080448f00de80802208007b5043f74806208002f900c54880940801d39001770802a0801ab9000c3c8008080019902c43480280811f390017ac8008080a3c700df54800a08114c5001c08802402ff70000e080296f00137c802e0802d490005e8802c080fdb7000260808e,
  0x73f68c0030080001708001a52774650008080da0b00302c800471d51c002a0802beb000dc88176ad2c64000408002e301c5cc862a08014990277e08012080008302d0e48038080312d00b344803a0800d2d02d1f88042080398b004eb48002080001308001f70d3811006c052778004c36c060013208001f3b90d0c803008014b7005b1480360800a85c36ed0800c6622c800380804dfb002ff8808a081f83b0016dc802e0892d430000188008080007f2ab6188064080003d08001855a1f210044080009d1f0e288016c8178c004408017c90e653c80ae3556e8004e0a0d2c05c8080109303c6fc80122a64f80078080cf0b002d78802c08059b1011410807c0800b6500a5d880140800b2d0016f0804808026c90abe0080120bf2941000004809a2580d800620802dc708c79480120800bfb1532c0807008000531dfe20805a4b0b7c0014080dcb50047cc80160804dcf000468805c0a55200006081fbd300026c803c080d6030016e48016414ed00002,
  0x82420900006c802a069168003693f87c0030080282107bdd482882402ac00120801d2300a2d880060803a1502535c8050996124007c09ca5fd00000c8098030df4008a080115f002d8080c0080002970030080a208089f500745c82941643e4004c5b9fbc00240807ead00cb9480189b6d540018081262b0024b48062080ec69002b70807208009434e428c802808693fb0000248072080024b1ce348802a080059306ed84807202cdc0001a0800df303695c80c6ba218003d808015f7060b5080a0035af0002a080010d080033b01212d0024080232f0934a480080801837175894805208003b902634080121b591c00500803e0f00ecd4801e1911400088d57d10001e0802263003894803606f8b8001e0711540066199380003207bc6400040539c4002608001b7020cf880704ba1280042552c9c001408008bf067ad4805a04f71800b2080049d0855248018,
  0x800d8b6b9b148002033cd000640603a8001e05d66c002608016970013c0801e08011c300a5f4819c4c8dd401fa155c480094072b700006042f0c001a0801e0b0db790805808000610708c080380802a97007bd08022080521500186c800e0808bdb004df080b204d2740020c4056400420801c4b0db7e8801e02488c003608000b5818de080601fbaa0002e0811bc7000354809608002d7005b388006080004908bb3c80180801d69000cb4800e6000002791c2cc0826723cc001a080083f00cc68824a08000c70b672480d4150e44017a05273801bc100004f08000ef030d61028808030c70023b080600801445000bf0801008064ab007590802402203800c2080026902ae6c8022549c60001e08211570002048032080035901a38080d20837e5f0000448028b5920c001e0802e330024f0802008010c92e9690800408034ff07036880a80800595012dc8805a07212c00204005940004,
  0x61e7c00343dde740002080298f000d9080040802b7b0006a88050088036500003880546ddd20000c4321b8004e04a4ec00340800ac106c594810a080842300073080360801ac90159f480ae0800dcd2f867880ca08023f305bcd4822a08001c1349ac080180d96d00046077cdc00b408023a7001a94801a080044900e978814e0a1b1402f48c6c1c017a0805dfd0162f080b6081f7d50005a4800ad6aa3000140809f89002fc8803a0825cd90010bc806e03fb6800100800a570e0118801e04ef6c003208000711ec6688004137a30000255ab2400120801471007da880240d95400066080022d02ac4c8120081822100070482460803fe90411688040066d3800140827d8b000100803005eee00070080022d06ccc08006080119b07a18480180800185055b3c8050023a7400ba08007eb0ee07080520820345000edc85a808052e50067fc8016080092b027d508012cf006c000c,
  0xaf5e4024846273c0222309b68000a080008b01a55c80420812d6f000120803018e4c0003e080a9df000d9c800a0569d00030c1adf0000243231404de033450000c0800e712151a880d45df010000a085c9890001bc8024031614002c084840700007480040800b2d001a1c8056083a3ed0004e880040801087010da08002080016100f2bc804008014a100447c807403747400c00dc3cc03a8080137b0ef23c801008038b70020c4802c080e8e5001ef4800411f9dc006e0800175080019102c759000a08287fb0007a4801208847450000f0806c0802e9300118880b00800101031fe8805e0219fc002a830b08003213def400161c3038000cc22620009c080097106fe2880aa6a6c240226af0a2801d4444ba0006ed0ce1400180819c390000a48058080031300747c807a71cb10010692261402ca08004cd003c90806608000ef067d7c8014,
  0xc9a92d000004802a0816ab90003288030415a4800ac056b50001888c860000209a114001e08009d9088720825c080013700d8d881fa08006070093bc80b217e2f001282818000112080e83300042c801e08001510102608068080052f0319d0808a080f6df003a3480407281cc00e0080024100bda4808208005b3006468800c080e189002b208036081560500015c802402c934001e0800167044d908098080246b0136c080160800949001a4c817c555364005a080808d000448800690c554000c05b36c0184080092f003264839808b2f1f000014807808030fd00b0548004080024b08002cf01aed500261968c801720853b3f0001148042187b60005c080a7d70031d880180800c776386d88136083c8410000e4805608001910ee8e08016080fe95000f6c803c0b244c00144f940c000a08000e3181f80801296495c004a3f3988001e260bdc00363146e000060212840004,
  0x75bbf8002a080009705be6c801a4800002d4a88cc018080022308005650070710012080107300cebc803406780c0012267420000c08030d1023aa8801822f3c8000c080445904f740800208013d900ce74804e080003b080014b13b6e1001c0802e1f047f28801a0dbddc000a08006650c16e0801a23ba540036088300000408002f90085388060080a5a9002208809e0803c17049d748012080002f0b4938801608000c10f19a4801e08020a1047370804e0800f2902835c8078080023307f044804e0800c6d09f46880ba4ae4340012497fd0003cadc41800082af23800a27e6c5c004c9e8674006803a3b403341c881c038608000e9024db8800603e51c0012080ca55004e588052c855b40200081ba510005d480300800cc70053fc800a080065b25a1c08014064438001c08001337095608024205e78003608003fd3a5294801a08004c11df69880102e43e80012180384002c,
  0x4e6b280012083dfc002c0ac46c000610f870002a0614a4001603a170002a081270d0004a4802408003d746305c801208008c315e430803c0d9c08000e0739dc001c08002950800355006ded006c4315ec0018054474000c01cf2c0024080032b01d844803c08009a3a3d784802a1577d0002606098c0562cbb0e002900804a8102a4c08060080005304a600800c08004bd219218803a0800449011544801208003590056d0800e08058d5015a1c807e08229c9001418807c0800b470036c0802401a688005427dfb0008c0820b69000088800a08003d1003f3c80241457ac000e080220300134080280341d0001246745400320800fd100c8c8806c08605050001308004051eb8008405ee0000a89354300020085774b00011084ce0804787000d94800a33894003b60804e9b00165481180800511007b54802c08000ad014e9480101cbdd40012,
  0x8001eb16b980802aa4d514001e3041b0001e0801f750c9c1c804202f2f0002408027530083a88004080005908000830580e10048080d74d0015908032080011b0280b4804e0802875000850804c08003c7005e68842008006cd024e28803605727c000e08468910002508016089657700003c8002080010f0da5408060080085f06c40080c008005f303c2808058045bd0003e08001f317b5ec800a0800061080006b68ed41002608001a50473b4801e08027730c9b98800a0822a53000444801808008f500479480b61d92a8000608018eb000b548270080059f00860c8054081a62f000254857c080279502c4dc80120803ca70015b88018080181d051ef8802209158400f611f268000623625c00200c8b563000004802e080102110101080540802239002d48800c080076d0af17080bc40c918003001d8a80046080026504365c802a0b509800b608c93c003a080025f14b5a880300801159014a788044703f100028d13dc00084,
  0x4b0600024602c0c4001408000bf0172b4801e08064c7000eb0808a8c696c013603411000a2080ff9d0004ec8020081813d0005d4800c0801e0705bd2c807e6fe8e80048598c180034080042520a600801e08000890800097058645001808ae10d00009c801a01ab60007e01cf0c00ac08003c701896c80560800269029920801e08384fd0000ac807e0253b800940a2000003208015c1000c8c820a083befd0000f880100802b69003228802008419ed000298804e080041b00439483900e9d1400d87ee09c000a08002ab60a54880060c6a740060208104004855b69c00d80806c9100051c82a808001af0136e48016080010d080031d0196e1009601a7fc000809d204002a0803277001e50801e1e808400164451b8000c135870005a1e6dd40026042e90003006347000a0ce22f0006e0800709007d8c80b81702740414224934003e,
  0x805a77001bd482da08000599f8400801a21f2ec002e08092c50005708008082579b0000e0802e28a844000c08002f51372d4800c080137b002d9c801e08006f1003948800236609400647222a400ae0801d870155d08006080016f02a8c48018080011b0657e480ae3ddfb800080800bc304d7388244ae45c00096085792f0000b48140082cff500008c803653d548005a34f48c0046033d08009208000610b67ec835a186a900072158044003a072858000c0801a03001920802a53043c0018080055106d8cc807810acf4004a0805cbd00fc98803408043930009908024339078006e02f7c4003608b5ba1000020803a2a1044008c0dedcc002408036e9000e3c803403da7c008c0800b7b015eb4801e5883b000160ff48c007e08009a308f2088092288a1c000a081e34f00111080bc0801253016018804c08005958401e0801a096d9c02b6,
  0x834e9b0001a4803606cb700006044f340084038a84004e08000bf36bdc080080800b11009950807e5f4d0c001e0800c7301940881b6080a24d00bffc803a051108025a080ac4f00c2bc801c038f7c00080d6d8c002e08011e7006240800e0807255005b34802a0800bfb0014f0806c0803d9d0326f8804c080092b0040e080440800161016a98827c0be6a000161d5a4c022e0a7a4801861b216c000e042cd0000a081133b0001d4802008009e30f9884800acbc4780056030bec002201ff0801be080082705d85480160b19300006043d04013808b765900003c8044080abfd000554803608002a51166c080e8080085f518eb0808c0a7ab8500000880ea0803a1500065c80c403e7fc0006054c9000020800c6100326c802e2748f00038080267b0008e0822e0891a6b00010c801209b320001c050928004208003734e39e480b0080e16d00256c8228,
  0x5782c00304e14fc009a556410005a082e79f0006fc8018a59a440066080035b0ef2e080a4080e9ef002398802e0800347009ccc8090080007f0c23ac804a0acd0800f4061fe00080086c65f0000a0801208040eb000be48016080a07900ab9080180800517015f60801228fd7c002608039910097908016080009d74ea9480480805da90071f4807409d634003c05574401de0808d290010988060094eb6b00001880f008001612dc1f8808608196750005d480160807e55001a40804a08049ab002b04807e23591001f2080154300cbec827058a02400160802e9d000fc0801808016e50021f080684a5340001c6c25c800020882547000074803a080026b579db080360804937035e748014acea64007e080074f00320080a0080158f000b40803c08027350008e8803208c526300008c80345daf74009e08015110bdc408322029f1c01b00801181000ef4803202bcd800120801609002204801c,
  0x80a97f001ce88004080001340f800800e2a6a6c007008023d500e754802c080137b24a6b4801c0803aa9004284803c080345702499c800c77da8c002608006d900a138800a081753300048c80380801ae3000c348010080a4d1000b3480240802b31069744804e08165290003f08018081348d002d6080204d8b20011406c2c80018080020b014518801c08077cf0102f08074081618300062880e211f5a4065cc1ea54008208010731bc018803e0be2f190000048010568fec000c082c419000804803208016ed001b1081964752b400927046c0006403fdc8003805ab68003a080431f0046a48020081f8c700053c801208008272950f08022080041900b2bc801e0860a850000308006032bd4002003e60c000408003c700516c801a02d208009608001e7013d4481b0080a511000d4c83d09a1d9c01760a5430002a4e0fbc000a080013908006f700d0c900380800b8d031bc8800408009c703c2708026,
  0x800ed1003204803c08316790001d48066080ecbf0004b0800c08018d909ce8880600804205000fa8800e0800c73006fc4800a08000c1589068849859bae800660801e0b0173f483020803517081308803c12827000043a0ed80092080be07003994805402a484002435b31c000a08003cb080047f0088e1001806b1f0001e0803983007af480060814d790001688008080025106e108801808009c700455880482b82d8003a4a47bc0128080119b032984800c0804cf100157c80461000095028410800208002a50185cc805a2eb778001e080a6bb005374801e0839907000040801228936c00160529b0002a09f6840054080dc3f00024c800e08002b30432b88010081db15000108807e18776400600805723001be4800202e46805b276ae6c039008054d1004e44801c0b0f7c00cccd3bb4001a032870002283d75c004202fc88001808006fd00448880300801b730213a88008,
  0x80139d04283884ba080dd17002db480da02d56000720804859000f1c80280807219000594800c080068300336c80120808ebd00021080086388a0002a172e2c0010047a3c00660ac6200008967ab0006a0839ffb000144805a313068000642f8c4001813b5ac000e0814ffb0001708160080001d08ff708026080800b00658c8022080089f0029a08032027c5c003a049638003e080158301c274803401f1c400d20800b11086dc080bc0800a7501926883540802c390129a0846808018b31797d080282eed8000120800095696414801408047dd0004c4803c053a5c001632b23000240805a1100e6b8802c0804bcb0116b08034cf8dd800d8080006d080008b05c239000c08064150039c080120802e3f00650480180d65e400440e06a40010080b26d001d34801e081fc330000d88098587ed8002a09b251300001c802a080226301187080c60386cc002a06f650005e,
  0x81b91f0000e081c01921e001e83637100054027908004017a1080036081be6900009c800896d73c0028080017b08004e102a0e5006c08000837a9b14c0860342f80012083663b00006480281b18cc002004c6dc00c40800dbd00351c80ba7c9c0800aa0690d400040800d0116fdf480200811d770016e48028080108702e824800e3923c000420889dc000c08517e10000ec80120800907002080808a4e25ac00d208004bd0c3388805e080019912303c84560831b470002a082b80801159010b90804a0ac99c001c08012af0098948062068f20001809dd300034173808000edaa604005e0804a390047d080201ff21000c40800c31004f3880200a15455000008802a080491900199c801e0802419002c4880823c49a4004408017f50059cc800a088cbfd0001388024195030000e08e6a3d00007480b2138f3000c008059e302e710809e0801ddb08b36c8276,
  0x285ff00030035a3000ba080214f0009fc80123ffdf80012080094301604480082848fc00f608012c1006aa8805e265a1c000c027114000c08016e5039294805c08ab8f300002c8054a26a7c006001ed940096080008b43d380800a080709101215c80240805bfd001eb4812e991b08003a08006d909ea0c802620fba800c401c080025408003cb0148e883c4080bd95001ad080f608009fd0023dc800e80c2b8001204350400d0080042dc5bb24800e0a1b161000008803a17e494001e0801bc5000b888074ca9f30007e0800ad900f7fc8018081312900074c801815203c0028080754d018b1c800808774fd000154801e08008cb9e5f48805806e238004a0f807400b48c74c4002802b3140012a05bb80050608c6800c633d2c40024080820900ac34805ebde5f800500800a8b3cc278801e02eea4011e7ecc9002a8,
  0x2e527000505b0f9000226e610c00120801dc50fa1e880063e3bbc007e08002390276c08030080006bcd9b6080060834b19000174803e0801039008c78803a08002ab1224fc80143d0064007208026c9001b388006080c8e3003ac4804208000e508005e700ffb9001cb562f000f036dd7000b4679ba8001a08000e9057d6c80660803f41004268800c08020650083b0800abea87400420ba678003e080032900e16480ee080e129000240801a080026546537c845a83bf98035caa28e0002a0fd99400340815f0b0000cc802a08000bf08001a30396f10006080219508c2448012080259d02e7a080380801021115b5080120802f4500056c801c57123c0008080b5df0096d48052204ae000361746e4003c0800ffd2d764480e4064d4c00382e489c00c00805ea5004e34806c1b055c008476f73c0270085282500014c818c02a6ac03000321bc00840752ec000a,
  0x800848001008008bd019398803c08005ab09eca08002086c64f00005c8076ab65d0001440323800160800b03002cac801a0257f800220800f4700291c8132080073796e580803604032c005c179e0c00ea0800a57024208800a75a3ec001a055840007807b790063c05e538022808004fd2c2618800a08019990103d48012072e70001e080f7a500173480480801aa7001c8c806609e8f2300001880060839dc00023bab9800781053280070118518003002b3f800060c186c001a08026dd00285880d00819b790011b8801a43d7dc004002094c002608627ef0000c8803a05144400c201bfe0006408028ed0063a88056644fe4005e0c88b0000c4c79e8002cbb480000040bf2080096080220f0015e48024c571bc009c080038f0800653007c2d02301be3cc00364b568005700816ed9000e608028,
  0x80048b0110b48016080711500429080e0080828100377080e4080005908003d70e8a79003008013ff0302c880180d094800107ac358001422c9f0004e08030d7001304801e0807be900ee18800c080468b027c40801e080089b288a34801c4ed71c003c080177700c0b4804801ae8c01b008fc9402b80315fc00d808023a70044648102080465d0011408060080032b6ee200805c0814ab30008488054147c20005a08021130013e4802484bfd400e40291ac005a049df800dc08069b5000d5080b00800e8732b9108018098e60006008022850038208072058ef40004080c317001b9c802a3a5f6000240787f800a2080076d0ace3c80140800e271c462c80a8028a14002216228800920801b8301480c800c08021f100e32c81023a27a800dc08005ad0938a0821e08036af015cf483ee025398000e01bb3c002e080006b08000ad738691001808009e3053a60804202bd4c0092,
  0x8e8a1b00003880ba097df53000014820208007db024420811408003df2599c8808406ef70000808005db0069a0801208099530039dc800408010bb02eecc8008080042565974480c601b38800060800259794774806a08068ef004b78801208077710013a48002080c9190011308040276e70001452788800a62925fc002a0ddad8019812d9c8015c06c120003223fd1c001608010fd057b70803e08014e71422a480480821ae5000d3c80060800397034468807808089510042b880e40801871001b40c04208001a305f84c805806b3f4018e080112d02e4f08004028f98002c0bf8f0001804eaa0002a028c7c0010047acc02dc10f32c00d2080e3630029d0803008000e308002810e6cd1001244478c003825864c001e080248500256080b49256e80006080006d8146c4803026740c01b4080b8bd008acc824c08000e301b4bc80e60800e090014c0800c0815a510003c88036,
  0x8024cd018c2480c61180e00048080008908000b5031e31002608011f50174ec802e04978800540800623035f40808a08001af00e7548098080334700241c805808250eb00012c80c602754000981b5cb0003c08093010002f880586d8978006808e49802fe080368f0008c4806629469000080806c830002c08018080240500dd5080c008f4d69000010803603b03c0018082598d00020c8010080189b00a98c800e01adf80010080015b00e3b880425a31a4000e1bfe48002a080359b00a94c801c085f8b70000e4805406bb2c0014081b62300055481ea0800283047d488222080c39d0022bc80c00800061080007f0ed3b5030208001af01040080360802e3f0029fc80240801349098e54801808060df0033bc804c15903c003001ea2c002c0800eef00cb8c816808002dd02016480fc049d1400467f82b8004a08018b90be784800402fe5c008a127c080054084f03f00006081e0080040f0319e08104,
  0x800de7003558800e095ec8300002c800a0800d1300b328802c08035bd000b30800c0800d030a4fa8804c080011b1557c080660800ad90b970c8206022358017e081e6e3000ad480960800a13004bc0827c037818030e0aeb1400840800335068444803c08000e5072b748034082457b0001148078235a0400420a6770000e0806b2d000374801e0c28e800126afaec002e82ebb80024080028d149850801408001e700dbb8800a23b224000e71a058002e0800397080044300e00500b0040a2401ce08000c70800445041681013e08644e90001f4808e08040910006788008080001f08c48880580b99e8002408001af08002a1033961004208000ad180d44800c0a6fd7f00000c80200811fff002734808a080db67000d90803c42554804060cbc04002008004c151bcbc801008008db65796c8084bcf9340080503174001c080170f04292480780fe42400740802f1109b84c80040804459030564803c080118d1b95348024,
  0x83ad2f0000b48002045788002a07daac000a08001b101f410804299e6ac00cc08010730016ec80ec0803a7900d37c812007702c00a209e45800fa080011908001f7069dd5008c0808ac7003944801808006d3068bfc801008121d90004ec80840800647061aac810e27bbc8024c080015d6c3720815601d81400ba9ba8400104180000d837838801801bcc8001c080017f08001c90179d100120801ab9010584802a0802a55015888800ece5c3c003a11df1800080824e95000398809008027350062388058030dc8023c08000ef01123080182ab2c0002808011a706fff080c80acfa000420802d1f00eb6c80d808004e148ee648352080a87d000618808a1b306c000208073850009b0802808008a5004560802c08016ed12990881da6be19c007e08027ef0039e8802e08005db0adcdc80200802ba900782c807608008cb006bd08030066c30002c84d918001004f578003e109f640022,
  0x266940018080bbdb00816c80120800067080011905e56100a80803457000bd0803e047fcc039602ec5802941ffac00004390d38005a080269f01401c802426a66c007808413590002f4800c1c11b4004a0803059000fe0802e086cd9700003c82960801ad7067b98806408021e5015c9080140800c610057988034080063d0318c0803c0804a8f033a08802c1c3a500040ac6f5000840800bb7003b28801a8fca8c00ca0801a2f199b608182541184003608000610800269082a91001008005ad0060f080060a08c9100000c808c085e075000094800408000ad0c057c802c6048bc001e38cf3000522956d400080803299001c6c8066080004703751080280800ceb00cd8080b00832dbf0000a0816620544c01920800de502ba70804a0800fad0a178c80043775ec043e0236e80038792458009022289800ba52b764009a72e3a0000e3103fc002a09ea70000a,
  0x8022f700cfdc8024080059f005344804601e1f8012c10773000420801d53003b34801443e184003a0204300078080095f005e80801a08043f9001f34803c081093d003a648024065e24004e47d430001608000ad08000e501e33d00860801349002408800c08008bd002260803008007db2319408054080019108003a1009b09006608004557d6ce480100811e9100012c80a2089538002006a7d800128b4abc000a0800aa9005d308020080540d0012b080060803a870019dc805e0802b8d0417188036080b82700431481400802777043b7c806008001d34ea10c822287d59805ac020e60003c04f56800b248ebbc0026019dc8000a0800b570d6b54800208229810000a080220803ec500192c8014086ccd10000d480040f741c00382912a400b208007cd0d9c9880082d82780040a296180036197fdc000c0807ef7000ec480540daacc0014063a7c000a100008312ada08036,
  0x82d853000588801202d6cc00480803ebf027174808c02659c005208000c508001cd016459003003544800260482240048063904001e075020002e082d7930001448126082db5300019880663826d4006c080422300069c83c8345f44012a3de390041ab4195c00380809521000bfc8064544224003208206ff0007a0802203081c002a230c5800020822a5d000e5c803008030370018ec80128b7c00000a08023f900075c800e09903db000010800601d744002a06abd0001e08030290028b4800a045060006e080003d08000fb0a128500220804b4902fa00829020f620000c108c28004845b128003a01c98c001a189cd0001008003df18b67080082b1fe0003a0800bcf0133bc8162080152506cbe880080801475062dc8803001989800168b5f54001a3659c8008e0802185015d748012080074fa5e598857208011832ee364803c,
  0x80254b01a07c80480800fbb34728c8038031f6c000448fcfc002a0800c0b001980801e38000038a187c807406052c003a08043f100c0d8800636744c00181eecac0014068d8c006a0800a3dad415080380805e690008c08030084eb810002e0802a0825caf0001f480300801e2500121c8006080566b0003e08018067fd0001845d84000480800373091e5080946d55e8006208020690008d480780462bc001205035002160801b4704bd1c8060080242900322c809c03f83c00cc0800fa70012448042083d075000170850a080265307265c80040f9294002a08001d307c38080123ffd14001834e714005c08055ed0183ac80220804ce1000db0800c0801af300fca88020080ecc3003008803a08002c5019e9c80ae080033b08005090059b900680dd8b800dc060780000e784804000a08001af009db08020cd65d0003a0384e40056392030005e08001df025c148096,
  0x6b28800661f39cc000a0803079001038806c080134912930080d20800239062cdc803e79c8200078086492b000170808483f67800880806f1700d54880124a85fc003628432800c00800ab500388880360800a610898ec80023eef18002a1c7eac013c08007cf1822a480ce08008cb1997308060039490000cc488c804c20815f7900134c812a080038b00c0c0800e08003f5008e64803ab64f90000c080028707fde88062110bfc005e083c82d0000488012080037100dca4804e1bcee8007a08008c31e884c806c0803db5002d14800c0800c6d0065d4804238ad70002e06addc007435b8bc0052726a3800da089b33b00006480162e1838004808014a1077d1880740800eb11e2710806402b18800023b2c540064053f6400420802a6d013158801a09425c001014fb2c0048080b45b004dc48060080095f012fb48108080188502472c8684,
  0x33aa5800d808017ff0357488024082a3ef000360807444126800120229540004080179f0b1ec48006080028d9c4980800208bf240078b1a06c005a081638b0000c881200810c3d000688804c08007eb00ab00800e06e32c00900b8d84001e02480800340800649088aa084280800511043e50819608000e90188c480120800a31c7bd80801411c4b8001e080aa830005d4801e08000ad080052f016961007608001d30558fc8032080d84d0029908036085632d0000bc80a0082085d000ffc801a019730001c08007b5007a88800c6613e0001408026650138f880b408023f900073080e812ba00009c080227503da58800608000e30367ec802678deb0003c1e5b48002a08001bb080023b035d4d012c08010c1001afc84740804ded00b17c804cd8174c006607a10000489abab000260800f4d046004813c0800bb92fc5a4800c08f0e1100003c80020801aa7000a908016a3371c00308cc2440026,
  0x8003f12079848012182958006608000290800191153ead005a08004eb080059f00502900302477b8004a51685c006a080001f080005928f80100240800d8b2dcc18803808011390654c8801e080357b001d24801c0cb43c00602e7d2400180808a4900525c805608001b1109c888028080028722d1d880600525a800140803c11001400801e22892c001c651c3c019208000ef08002a501114900aa080052f05855c849008008ad3c77dc801808140d1000a5c803c089c21d0000e481a40f32ac010e08000890800115060199002a08005993d6eb4805a08000971c05608086211dfc00060803080024080064700c0808018a52f90009c080017b00f668801209910c006004f5bc001036d404005c080022d2ab2ac805a08001fd047038803c096c69300001080e8080059504e9608068081270d002230800601f214003a080883700b91080560802c23022fb48106049728005a080032900639c835c081578700026c81c00801a35009d5c80ea,
  0x28192c00668f1688001e7446ac0036081a2bd0003508070080042751171080360873481000024800e0d51b8007c03eeb000300bd8d0002a16e98401be18e2c000b80819f7f0005d080142434b8005208004e104e984807e080026901e078804e08e3a400e608002ef36dde081306a86c0054c080139f004158800c0800fbb01fb3080080800125203b00803c3efd980018033b680048081d1e30000b880280804c7301453880140e0db000460803c0d003a2c803608020ff00c438805a318dd40038089e0c011408002f9080064100a605004e08091ed0003b0803408000df05593880320800943002a1c803c136294006c0803cf700040c8028080110b04aebc800c080195b03ad04803e080085f02f9508012039a6c011213243800b49a26c0042808015110026b0812c0b6ed8028e12616c003c083853f00009480786308540082080155f19bb108012,
  0x4bf2e400be08004e1323d90803250c06c016c08406fd0002f4806c080095900180c805a0800b2d005148802018941800180808641000338811408009ef041830802e0800065080037307344d02700816889000c9c80120805bf1009c30804808006f11df7c08026080708d0005ec8024080a1ed001eec80240809a7f00021480126fe440001c08037ab000528805408008830253208014080c51b000e68809c115580007008004bd0196208020081412b0005e08432082bd7b00052c80220e7ac80008080dc99000c588016028c5c0006080277f0010b080660b9244005c080008b083354803a08037df000d98808a25269c0014080023b00bef480040806cb300bc64800c862e0c007e0807a050005a080080801ebb0012b0802201ccbc004408956c900006482469549b801985deff800220800c6d0845ac80e608016d901a818806c9e64e001f008024f7005f408054080dd87001b488024a56ab0007a7f5094000c,
  0x8006b90e497c80120800281381b9881300800db72de958804e0803577000a2c804403e29c0022115680003208000b504be14809c0bb10c0322231f60011a22fc8c000608119cb0001e080140803bd1004448801cd3b60000380a666e90000108102691ed40042071bb8007c08001b10160b08050080962f0044b0812a08058ff01863c834a3cca2800120801337002bfc8004080006b041e44806e08003710cce80803c0827151000088800405d900003c03631800020800a8b276014805a0527b0003a01c374000c02d4ec005408001cf5b30a481260804c79002eb080fc03f8b801440800d030108f0800e7a3494002abf08600094080269b01a4a8801a06adcc001e9e8b88001e06468400040805a4d00db6c8074084a77d00004c80880802429000dd483e621b840001e06122c0006081eaf7000238807613ffa400660800e8f000fc0801a,
  0x8002c51e60e080520800259043614801e6960c0003c03d09800420f8e2c00240801ebb047d6c800e080ea850010a0802e08059b1000c0c804e0802fed002b08803c0231300008080a1b70074e080460f297c007a3b8de000309fd5800046083aed300021c801e08001cf0423d8801ea9f86c004e7f87e0002a74ac0c0020081869500040c801002724c007405429c021a2275b0000c080dd890005b8804e08005171390ec80020800dc902157880d60800755a6bc0c80f02c8f2c03a2027ac8005c08002d7008c508054080fa9d0003588036080442900a78c80160800509595470805008001df37aff0805404b9e8000670ff94005e080034700a980802c0807e7d00729880180801615007c78800609637c002e08087cb000390805608001754a414c812407c14c0114080023bc541148138080016f02646c8080220e4c005209696000080802d1f0b8cf08072,
  0x80337900324c801408449a500003480d8590e7c003412807c00a409c45400300d7cfc004e0564c8010208044fb009d4c8034603ccc05b807d79c00120800e870019f88008020008000c663850004611e224002a01b150000e05c894005e275e6800083a4eb8001202548c007e080247d0016e880180b220800180811953000da8800c08014e71b1eb0803c69bc68007e05d55c001c0806f11000a5c803602da38000208021f11203ac801808011050d748c8046072648004256bac40042081d1310002d0806c080b9b70095e880180800a492f1ca8803809ce75500000880d208007ed01467480f60fb4f800300807a2300c4d884d4080024b08002b3035861000a080283d000edc81c40afc1c006c6f80fc00220800eb70053b880846df4a00014178538007e08005ad033cd480040804c1b005a54810224c8100008,
  0x58ea7000ca0800449080089f0041dd01625f8b1803d21d7abc005c03391c007608026830579f0814a08017e9002754820408045af0019d4800c08015bb0a698c800e0b62c0001836acd000045b774800380802a8b001528801e0ac13c0052080009d02aaf8804408004810058d0800a1dd0b4000e9c890000661c64bc010821948400cc09ccc400b4034a3c000c01e87400244300e400220815a69000480801e080463904bbdc800608003c74424888020080059511237880e40800c11005410800a080016752899c800e080091d1bf20080d06ea2a000240800fe902cdd880961469ac04980329dc028e08019a901f1a08180080026508004450076e1003e187a3c00240800ddb08e24c807615bd900014080830b0018c880100967a4f000018806208702cb0000a4801c080570b000b0480144d1afc0012080039702d3a0800c672de800121802bc0004,
  0x128e1c001008002cfd1e284803c081345d0001bc80600a4934003e528d18000a08001391010048146032318005201d754001808001a508005930090b50030344754002008005ad0053cc80242a0d64000a036c18000e0ded4c001cb4360c000c0801f9d001adc807e0348f0004a080a91b0034c48118081568300042c811621e2c0001e189cd400240c4fa53000004800a080249b005ef8802408032f30031e080500a2d4002f86cc210003008105190056d0805001a6b0001e0808f2d000374806c08007b5029644821003b3ec004ca02f0c011626d66800b20805fb3000474802c22c4440058080079d024ad48038080020908002a1009a3500420fa4180010024b58000c11e5c0003c08005d10033a880660800ce3250bb4804e08000c10421e08062080044f007d3c80ac080095f089c7c80b607691800100803367004f3880201613380024,
  0x8003cb03500c8034080089b0038ac80062b89d800d2362a0c003e08000b5080013702762900723bbcf4001208080a500416080460d60bc00780915e40014080a4d100c23c80165f0a30010408033a300143881b40268e000c80441b0003a1681bc00609bda8c004406a834003408009d90061d4849a0800bcf001f4880341df6d000e40801fe1082b7881980851869000078807a19a714000c083c6890001c480780c84bc0060080215b0006f48012162db80036032a74001026fa3c00325231c8003410662000c60481140036069768000216931c009a0800359732db0801e08005290217d4802a08000d3729660800205bbd400340b5c44008c02041c006a0d1538008c3d7a7002ec0800fad04dda8814608030230025548040ba3c2405100ae1bc000e080030101643080180813c1b0009a08042,
  0x82745d00063480460827aa9000090807e555b0403ce4e3cb8003a08003fba1b34481140800b65032964803c07b3b4004208002f500bc408038080317f0046f08034082a14500019880440800c890aea60823e09fff1b00000c80600801b7f035afc8002080130d008320801e069634003008001610123f4800c01d354002e086f703000150802a080006d08639480f208001fd243d78c0ca0800e1700b40c8092080264b000be0808208012bf0086c480087618ac01562a332000ca080093506f3fc80603f606c014a081631f0000d8815e08081af0023a483a208089cf003238802208037030009fc80020800aa9472f90800608001af028fdc802a0808e8d0103d0806c0803599000a28801208aac6500007c80100f4aac00360802327001f988002ac167400041ce234003608003b901fbf0805a0800b510224948042931c68008008017c90022a88166677514023c08063e900ad6c81d4080a4ef00058c80640695640014,
  0xb7cf0002c081756d000458809a0aff5c017408016a900bff480200803e5701e0348006080828500a8b0804008002e76bc550801e08030a30028748020099394004c0800287010af480500802c5900cb84800c0439dc0010a36f5c005608008050489c8801213734402a00801b910207d481da12b620028008001b708002d70086a101040804f2503a628802260caec004497d704000a2f9ec8005a0893dc0078081b7c100012c801802b0a4006e080042710c8088028061ea8003c080006108001a32f8081007e0803ae100a44c8032080011b02dfa0805a08020fb004394818448918c0002025760005a36ab8c005e08248110010b080324ad64c01960e736000c808008694a8990803009feda9000010809008f738b00001080340824bc90005b8804e03f05400aa02dc38004802f768007608038650005ac80da080095501f2e880a2231d04002e68a0180056,
  0x800565434f9480180294cc000e1e9028016814ccc801140801c45006d908358080041b051600801a0805435003f5c804e0800061061ed08004080594b0189d880380cef780010080c8a10049c88006925cd4006c0804f750002f480480843efd0000b4809808000c702aa9c801e06ba68010651581401b21e1bc8007804ae58001608027a7040b3c800c080c9b5000e94800208072170005b0802e043314002c3d0e7c00580824ac10000848002080042d024c68807608024c5004c5c801402428c006a08005930dfbc081b00800773938be080180e26b0007208cccc5000054805a0807385001b78801a1437ec0220031df402fc085b1c004c0816c8b000f0c806e048338009a0801d7d05b524803c0800047094fbc803032706c002a0802ccf077328820602cca4001218a25800040801bbf00156080380a518f10000108022a57df40032080146b385d98801c,
  0x9636e0001e08000fb00e1d4805a080067f00e9908036084153d0000d4800a28b21000b00d5670002408a7b8004c080015d08002dd010591000e03aed4049006483c002a16f1a000b47208e800c603bc1c00ec08002230f092c808402920c008e09da10005601a314010635b998000c28692000c60801f91040704808608020b10085188042030ebc000a19857000b6b2696c000c083a7e3000134803008013370a19a48006080122b001580806a22c94404145b07c400b6080055102c5d8813e082d6f70000f480ca0800611005118801e08069d3000294804808012df001efc80301ba92c001e080005303a3e0802008002e300e720800a03d56c000c03099c00380800fa705d64c802a08043a90089b0804608001a511f13c83a408005b3013a0c8012221218001c0800949033cc080260b8953f0000048006b33588001205afd400e8,
  0x80022d080052f00a6d1005e0863b9f00008480480800d3f019a1c802c0800a6700220c80821e730800b00805f090036688186080548f00bb0c81680bbe1c0036ceff00002a080006b11aa94800408013d50cbfdc803633bf88005439d350000c058b4801704893f800ac023ac0003608002a5186fcc801e038c880002032b7c001c08073c9012924802a08a2d15000078800c0800fe900e610804e02b50c01942c7904025e0801871001c7080340525780492080112d2d72cc800206f5200018080040947771080f00801fe105e91080340800119016c38801e512214000207b0c800be1da06c005a0836f85000648807a082ef0f00086c80120800295009b208064080a4f300841880060b15640006082119d000300801a08096650008d4801208ef880022b6784c0084082c1dd0001d4822e080002f4a25008020d777c0002e0801d1b00e7cc803c0800f5b01b2c48026,
  0x39630000c096a141000018802608018fd03b3148010181dc4005c2d99d40012052010000a01faac000e0801f75171ca0806a0a24bc00929268b80004080089b074a60806e02684c002408002ef0d2934807e080080f3ebc008070081053d0011a0803cbfd6a80032080016104ed9480100302f400242bbbf401be100001137f460816242416c037008007790029ac805409b04c0018080037103153c800808012af006f7c805408095b7004bf4801c04263c02580819a4d000f848024083735100051c800e080015b0a0220801c080151f002e688008123f28000a258a74001e054318000e03223c00280803f3b00660c801e3e0d60009c088fbdf00004880560804255002914803c51235c001e9365f800040800463253200804a080144528ca148178080e6110013d481a66e27b0039a0802abb00147c8032083b5c10001d880100801bef001ed88014,
  0x3c3d14006209110650000288018b78ff8006c080c4c9000530806c0818ce30001b881cc080016f020ee080086ec5900034080040f08a04880480d10b8000c0800047d7e800803654945c0056080031d00ba28804c09fe70002008146150008b0803401f728004a86fc5c004c19d22c0152088ef800848794f0002208000b3080032b0d4c95007a086a57300002881a40415f0020a08727d900007c806408fba400f009e52c001a691c600034080562f00d548801826242800140800653034ba0809c0802359013f8880180801bf70186e880d8daa098008a6c5c9c001008007c9041b44800608079f3001518804eb2380c01be66d2700118100000da22a00802c0802209005f3880040370200024183d68005a5d1d04004202286004ca083d45700008c816008136b1002ab480de0800c8301d49080060fa8fc0020030f44000a,
  0x400d100054080006d02caa8801a05d58c003608008dd01feb882c20803f7900224481580800af116172c81fc79910401ee0800049c9218080280800cf12f0d30802c0800e7d261368808e08773270000b4800e08035bf0014e0805a87b624003633d280003c12443800100804c99002448801808008510482b880680802b99020c68804c294750001873ff20005a0349d4016402a3bc0034081eac00fe886c40008aacb614011e082abe700051081d6100006159df5c82500800f3104509c83027946e0004e036f64000c0803d0d001054801e080267b00d750804008008bf02ac908012343d940006b3fd00006608087f70007bc804a08000d3067d20801008000250a1b80800802c57000220800b47058554806008ea640032094b680072080e90f00090480160e7b2800901c7ad8002c189080017e9be56c0486080017b01b048810e,
  0x83636b0005f0801e08012310045ec80280802ed30008ac8032080094f078c80804e3e92e40072080316d02d100808a538b940094061e6c008c0a49b4005e0800dfd002250802a0868a770000e4808a080623b00bef8801402d620001208021fb044f5c801c08e08c020a08006c50da9d08612b43c9c0018080044f0035c480241000355012eac8014c75b5400220800a390202c8800c043ad0001e08006b92b1a9c800208d43000240809509000e788048cbac28005479331000040801b37004db88068092b4800420802983005a3480c40808af5001104801a0803059000b18805e08c8d0b000054800e05d92000060a92ac004e120fb800340800d87041d90833e01f81c01f802905c0010080368f01e7d4803608002872bfb48800209083a1000014801802ff240010080010708003ad044cdd0012080047f4d14e0805003bf00008e504984001e081fdb9000078806c,
  0x10584000fe168f2c00520801085393f60801a021dcc000c0266e40064020d6c00020802f8301c508805e083514300060c8048080b01b000654800e497720004e08027c50076b4816602ce98018e081556b00190484e44b201c003c04d6340080086b2a90000448022080008b4b3fa8802408000e50930f080068ac1140068087036f000034800a9b2560003e080013d08001bb0934cd002a080565f001970801008024b50859b080240820c950000a8802615d06c01ea0800137b643488002268264002405134c00120c9ed8002a092e20f000014805e08011ab008838809e0802c2f006fd4804c0800a2100615c80f2299e1000820793ec0012080283f0afd5880908e7838005c0800cb32d82d085ce119e140018080011b01e8f480060803745004e48802a42c894004208000610b53e0802c08001b1182f4880281374180020bc1748000a1084ec001a,
  0x8015410bafa4810616cff80042080312108b824801e08070e500a3c8808608015bb0d9ffc800c08045e3000814805e080055d07972880a40774a0005a0802a9d00214c80123f48c8005e0800b03003ef4802c08011ab4ba93480e8d985dc003e0824e6500036880de080445100ec3c815a08002d708002e300fac903560314140004081293b0001ec8032027320004c08001eb00e988801e1f058400d22a5ad8002608125b9003314804c0800aed9abf0c80380c2e6c00040800f25003c6c805c020f6c003408000b303a38c801408155c300034c80126e816000841e6b980382c747b401ec2c475c0008081e41b00008c801e080d495000550801e08020a1035aac8036067ee801140800e2748bde0802208004090a83fc80140802a250008bc80040873fab00005480140b714c700000480360831d69000068804e080c51d002fbc80a80802ccb0210f4801e0ac910005e0802b4b00f2dc809208110c90001708028,
  0x3249c0021c08ccfbb000078824608049e501c4c48174080d655002fc4809e08000b37105588006da084c000c080095553ab74800a0800829007260806608906f1000054806208004cf5da93080360824d7500010c801208005a702578080e407d1680084080228700fbf080a801e820005a0372bc003408003550045e4800608008050028f8803808016e50dc148805878df080020db4e68002e08001d301827c802a0800fb356f268806c0800851634890842e09532cb00001480280285b400300803191000864802a0863c530000f080120803dbb01d8d480142dc79400ca0805d6500087080f00800c5b055b90828e087327900009c800808a5b4100005c8042080017bbce780801808016bd001cd0800a6da58c00b6036f7000303463f0001c08001df00d18880200801c2d001358800a080049304f74c809e330658005808010a500469880e6529bf4009c0802db5000fa4803a667c80010e0391bc01e8,
  0x8015650132d0829a6fba1c00040802ac50029dc80a8080010f080bbc8038080048b9dff84805e3a71d8002ac616bc004208002a10079e08072020f0400800800883005aac801c04eda4000e080037390443880640803e2f000ba0802408003fb061c38828a2bb04c00121362a00016080180704ac04800e08044fb0003b88046080096b00b18480120800fb501a4d8801a080f8d1000194800a691920002a08004c7006054808c08005771d3404808e09262802d80801b830505288300080006d08000a313743900100803c5b00d00880ae60555c000c1164e4000808029470026b48022080161501a1c0802a39bd9c006e21b0300042439ff4000438b5cc003608018d704f728802cb1c34001ae080f047000bac80d40803b59000524801206b5780052345fcc0012074df0000c0840d150000d8806001bfa8003c026e8000500804a0f0017208144080a7fb0094a8804c,
  0x80015b0aa24480320803c89029680802201a2a4003808001f701a39c8018587944009a0800b650fb23880b4080055148240080f604cb9c0054123d5c000e01b7d000760b861400080835a6500078480460800cf10861a881100804d830049e8820a080726700174484ea02c4c00012029c1c000e8a5d80003a080028705d4bc800e09e4981000010802805982000360834c1b00060c8032080a8b500029080420584b40006863bc00030770da0014e080298700dbcc805c08010c9004a6c8076080055d013f2080480907c8100003080081760000028021990004801a520008008000d301d260808404c3e800881a9e3800e40f0e40016a080058f0800647002bad0030080475100c76c80220800653003dc8801208011450169a4809ec98ea800425830240004080340100581480060805d5b00fcf080324d7eec000a17e2a800861071f4034e,
  0x800649066608803c082f0ff000a30804050be90000e738d3c04da0808d0b0002e08006080047f06ded4839608028c1000bd88006038ee40004059acc000608048550038e8803c9d9f50008a080026908003730126fd0026081ba150019f080967dae7400460801c810029b8802608007ed021d24801605a000000e34e40c006c02b54c002e29ac90002008001b103bbf0803491a1a80074305fe00022054fcc005c081fc4f00032c805e021af800240804e85002d60804208004b1030804801e08001255146e080360800ac15d1aac801e40d748006c05fca00032088f22500011c802e08003a10e78a082ea7a2e140010080df690006cc803c084ccdf00003c802a08047dd036c60844c0202b800061244e4002e0802a9d00f8a080500801f49000740802e05dbc4006603e778024e080033b00fe3c80de0800fa7020b4080060802d89000cbc800465f4e40024,
  0x8001070a1c7c804a74dfd0005217dfcc00320bcf980136080038f00a8fc8098024f4c00160ebb6000080808c9f000a10807e10de3c005e080028d13525880080800e756337d880400836a9f000048800e080ac7f00657480600804fbb0003c480725c78980004aa5a40000c0800ceb001ed880d802f148000e0c433c00400842d6d00039c8002031a3800cc0823cb1000440809c080577d00b2e880ccd274f004c80800ed10644e082d63bc5fc001c080068300555c800608001e7008fd0800c08001330530e8801e08835c300003c805c08001070800709013cc500b2079e00000c080092f0475c8801a08003f5041a74800c08000350800283064a8d00580844da300051c802a080986b004e48800c073f8000780813913000750805a5b7b8c000c9835d4001a088bd00022080260b0df20c803809336df00001480700803aa5009cfc803808f3fc0022776ad800a808062510080e88068,
  0x8004bd174aa4847a0828d5d000d98801201bd44000e08dc6a500003880640800029080010faa71b1004421315800b8bb7d48003c0800de7006b40804408007c900d76880300800fb30b44d8803a080229d0b3a3c80140808b2100137c8096080006b08000b505d0d10064080026b010818801a08004c1036454801008007e1002b5c804408bb9a300001c800c09d60c003608006f7467668805808020630b497880140801849005210802e083b09300015c8020080009503b18c800c08026d5007bf4808212313800f8081a08300020880405d07380054c16bc0006e082c9c000c0801003006b4480c68b6840001e0826a8f0002ec807e0800481030ed8800a0800241da5bfc80360800397006078801e08008db04121480200ed38c003c52858c014808000970421a482a80800a57001dbc804808001eb024a548028080006b1c81bc8018082171f0001bc80d208000ad0e5800809e08437400761b82f802be073a040006087820f0000308006,
  0x800757079ea4845008047e10010c4803c0808af1000224801608016c3001d888050106eb8000a080058f02aef48012097aa0005c3f39c8001e0804fdb00b6e4800a0810399001ba88066080006533fd2c802a0222d800422880fc00365ec4e800120629ac0002353ba0003008017b9133600802808001fd0800463007591015e0801115000e0c804833050c003a0843b0b000150800c08036e900d8a8805a080db1d0060848006267ca800ae0802e19002244808a08000e375bb98809e089441100006484440800a6102d874808abe8d9001900a63b0002008553cd000070809c50c3a8003c08edbdb000040800616d50c00220806b1100153080180836847000540806c226578003c080003b079d108050080510d0028f0807008033cb000db0801e08040c009c08000c70800125034f8d000e0800ce301792080b408041b700a088801e081e64d000b0c802808002cf5d8214806603bbe000ba589ecc0180,
  0x800bf5088b00801208b4773000024805c081037f0001dc8010082a2270007bc8032080058100d2a0801603a35c003024defc000e48ed9800100343c8002c0800d3d07f180802208000bf6e5d04805402db3400204f239400241330e4009a08002dd2a98288060080113901669880a20823f1b0004a482ea072a000006159644000a07c0e000360840cc004223c3d0001e43e18c000806fa2400120e9980003497eb8802fa02a354010e0825339000858823a08000df038ed4801e080034700e3b88068115b38001805d7a8000a3afb3c0006033c78008608042d300682c800608000e90135e0805408001bb013d18800608034970023bc808808006cd14b32c80180801de100117c800c0404ac00203d26a40030566d8c00e415a6cc0060713974002e2d2fd0006e02c77c0030179a4c054c,
  0x4d16c0092026d28007c023430003ec3eb64006c1289ec004208009eb0a982880d0080236b00280881a68f372c039c08003fd18404c8036080f4a30051988088080042d004608803205ec6c000a23364000508e90a0002a080112717c79480760c5e200018045810008433c3d80006b85c5400a8027474000e272e1000100805917000b70801a0bfd247000004804008002f905c2d4800c08d433b00003c805455517400542a24cc0032080089b003f1080780803c1f005ae0800c0800ef9001e28800a37d1240140083753d00049c805a0801e07003340822e04b844002808002ef0275f4802a2ac9c000c650eadc00420800551006c30806c08dd98027208011470e1d1c816e28f2c8001c1673a000a208004a900869480140800071057f7480880809b590001a480120942c000061e25ec0014423ae40046,
  0x1af398003a080fc41000654806c08004630101c480b6accc90001606876c05846d3934007e4cae0000520e312400a208002770800355009079002c0991c0005202bd7c000e141d00000408003fb010b18802c11fce0001e08348d10000948034080018d02d4d48006080011b0c0b70803068211000740800709002ac881cc08dd50007e0800175024cfc80300809c2b000774800c0801115117dbc80020818daf001e588012034364004602a9180002080026500908c803a08000610b26b08030080061f0034b08006269cac001408003f100b23c809c0c53b40052080928d00cc00800208037f3000784809a0801c2d12607880aec1db7404bc080006d02175c8060051aa40026080af7f008df880960c3121f000004800408063b300771c801440843c006cda618c00540805a5b001ed480040804b590099b4805a2afc30006808001cd01138080e808000651280108072,
  0x1a748007278bfdc0060080015d372f6c8138066dbc02787365640012357e50003408181990000d8804e08011810275ac800608145030004e0802408089fb0022c8802c080060782cb8080180807f8d0056f0808408f3f8002201dba4009008000a705d2ac8014080b2f900519481ae0800d876658e083540b4c180012081c23b00018c80440476e40034759d2c0038263f8c001e100011902d9f880285c0448008408000bf080026901de2100680800373036d70801e0289ac005408007eb0a244c805411da0c011a096950005e08c9fa7000084812821b534003a087ed00012063d4400080f80a4002e9a08000012494d9c002608d1657000050802a080974300fc74802e0819495001aa08018084e0cb00021080b0080337f0029f080c4080062fd56c48807208209c30000e4800c8b0ac4004a08039790101788018080387100171880168cabf4007a,
  0x8002dd00bb548012080033b00f2f880180814057000ad8801c0800335006c0080480911700018080dbb90039c08048030390004a1d55dc010e194800003008024cb007be0802e080130706d83c80062239380060246288002a7becac009e58c4d8009a08173d5000ccc8012080002508000616bb0b100061679dc00320a382000b80921177000030803e18fdc40040080c4c90072b482ca082c309000a2082583694b001dc0221a800245f9e3000c65468e4006403c54c000c38388c002c504a3c00282809a400d408d7275000014804e08044530013288010080187d0081788116080051b3efc5480160852289000060801808001f30139b0800608002ef0c789c802408000e33dbc24802c02a28c007c08004c10a488c800e08000f10393b0806c080268f0b8df880540800b8d6febf084f2081af5300026c80780fa2bc006cb43eb4000408000bf0db0848012,
  0x8022db00070c80a0080013700ef7c80660828d35000690829ca9e8d8009c08011271cb760802808aab000cc1d9b68006808002f508553880c0080028700cf388076022eb4003c0fc5dc007808002596ead8c809276d35000180888d4b000040805a0800b9b00160c807601a5e0003021ccc0002a080037101458c8036080006708000b3a95001033807d210001e080d55f00013480340801f75007d6480200267ac010c154cbc002c08010a300b084801c080cf1900234c80421e4f80002a08010a51b51fc80180847f6900017480080800be90b05b48096080235906e5c0804808831730000d0807216546c0034cd4d6c002a080013900ddd08006080e4d3002b74800c0822237000294803e0802ec10088308358098f4004a60cb104004c080222b00701480420800409ae2ce88014080059f018a108096080025906e97480040803455000bc480181bc294009608005ab13a5e080480806c650013b08002,
  0x803e29043468800c081876f000260808a08021730294dc8018080602f00328481fe08044f90005e080a8091185100001083660808dcb000afc80460800bf5004ea8803c397080008012b38000280b3d3000a208023d500840c808408011470286ec81700800af304d91480121c64200040080116300c5a080440de5c800101f4928000c080283d04c8608026080788500146c800a349d40002a0800fd908082c80a805c46c014c1da6dc01540578dc00c00323f40020080927d000434809408000670dc2cc80260801bd90991888118078438014c08008f90684e0810c080008308002c505e7b900ae19bd2c00140696640012081098b000da08066d71104005e0804f67000fd881be24d9e4003008006230032fc803a280c08004e528f2400a233f978002013697800c40800ec30644a0801408089d1000bc881ce0f5bf400c00edd9400420806521003bc8801e,
  0x6dcac000438d51c00de080340100ddb8804a081eb15000494801c0822aed00062480120800eef001e7880123120b400660804339000438804814afa8005a080366d0009b4802a77b890000608172750008ac80087ab6b400b808046a902ba948066083ae610003a8803008001df14f9b8808408000ef02019080740eb8e800223a47fc009207562000940b473800062620ec0014088120f00003480ee08000e503a428809e08467ef00008c802a080059f04c1c8805202979c00740804c8d000884808e080434f00e430847608026dd0046f48004080013d04fddc80022cc8d8009a0b8734009c78d6ec00e40829b1500006c82cc1114cc001e080afab000770804c080006508006550353b9000c080229d0015c0801a038e240064080014b42c15c803e107278000a0800ad9019794800c08013c30ae39c80840800a3d038dcc800603e058000232bcb4006a08004bd146850805c,
  0x8447e500016c803c0801f67007484802808004c7033d8c801e08017bf0009c080060814afb0000b480142db2fc006c080bf0b0011ec802a9db7a000361bea4c004e031258003029b5f80046496d1c00540801c3d00663c800808acc5500005c8084080db170064248004081268f0000fc80380800dab068414801e04568800be077a6c000608010511e3b1080021a8c4c001e080eb610003b0802408a441f000038802808006075ab3e8802c183f40007e08924ad00001c808408000670c6aac80040809bc500b6048062080011508003d7012fb103900995ba5000010807e02272c03ea0d1a8000a808003b90046f0801c080a37300bd7880321cbdc4002208012d1344430806c0800035080010108b7b9004e0802c2300240c80062c02b00024865c68003c080002508002cf0aff510018034920000695d4a4000e08022ed003e38806a0804b25003804801208419cb00054080b468d318001483c7700042,
  0x816b0d0003848014088de8d000104801c080015d08003ad037555002a1dcfb8001808000d38680688006040e0c005a019cf8001e080059311565c80320805761027da881720526d4057c0800a9701070481c8037c44005aa6e61800080807907014728804844a2780004093d80003c080010743edf880140802383029c6080224826ac002c080205100476c8012080003d080007f15df6100160803feb00071480140810259000b8c80d20802ba500f17880b4080018d00cc408042cb97f40010080017b08001b103f4ed0044d8896c0010080038b7881fc801e1ef64800c83c564800160800be93c07bc8002080b7a90003c880163332ac00420800e5d087078806e0802beb078cbc810601b6600456089573500002484687d8b9c000e47ac6800280811b2d0024a88038080036d0ae8a88064080be27008ac0800c0882ed100004880c0080cb65004ab8800808000a3998318800c55750000060815f85000adc8018,
  0x805d17000f68801c0800c5f001800802a0892929000024801a88605800663fb684013e0dd2700288090d3630000208060080d4a50012e0825c114ee8000c080658f0004b0849a0800c5b086e6480040800cb9007254801e4725a8000c08003f11bc000802c0805d5b0287388048087486d000118801c0800223024960800ccac4e8000c11ca30008c081544f0001e880820800067080019103c115004406b92c002a0296d800300805cdd0010b8802a080986f00155c800a08000b30800595029eb1005a0800c4100458480080806f610003d4801ed287500018215cc0004c08009a9003f4880de28b5ac032c29617402080e25e4008c082378900014c807e08004190113f0818023a010009a08001fd046c2c81040825a4001eb0a6b8003c08ec00002408003cb06e4b8803a906ffc002408000890644dc807a227018001608001eb01cca480241ae7dc005c0800df30226dc8028,
  0x805a01001020800208007db02e964807c0803b9b05eadc803808008410a19b480040803d730061ec804402e3b4001202f440007c5943a8000e0800269015afc8046083b20000e0d60ac008823d7bc002a08000a7080026b038d610066559be4006e0809deb0006c8802e082dbe700041480b4048b1c003c0821bd50001bc801a0800337009f2880280803aa50613988096067d1c00240800737d1def4805a0336300020065690008a0803379001cfc814806aa3402900b878c032e037a1001ced59f6c00208746f4000a055bc0004408002d70106a8806419a190004a060f14002e080138126f700801e586e0c0036d39f6800ba84da64000c097829100000c8012031128000845911800dc5482e000481d4750009808006bb00ede080480231d000040803acd02b69880c2080024102c0b4805a09a62cd000010800c,
  0x9bde6c000a080102b001a40802601dfbc005408058b50002d480ca08131dd000198831408001b73636508030080e963000730801e0ba2d4001c3ae45c0084085742d0002948032081790007c2340a80006cc216c001802a63c00a41c719400640803f3d001efc802008096e50001cc800c080011500f19c80520800be1001ad0805408003557164d8801a02079400120815065001d50808a0df78c00f435985c007e080c457000708801403abb000640801025057dc8800e080410904b55c801008012b9089ea480c827633401360807e430011d0802a04ebdc0042080e8eb00013880b0080c7fd0008a8801e0b5cdc056a991fd8001c02a1b00066080306700056480540800851218754801845c3b40006098640006808009a958b4d0803c060f2800640e8a700018080038b0135008038028f10002a0800b6500337c80e4854744000a,
  0x4da580004049590004a0275a4002413ad7c0082114c90000808001c900a180804e08005ab0a90c4801801daac003c08023b110e6bc801c0814fef0002ac828208000bf08004a3019201005ac95754001410001150262f480120802f5109770080520801223081c2481be09772000700800095a2f00081160fa924001e919718002a6cd3fc0042087eb290000408046019d7c00ae3762a8002608612cd00008c808a0e5b0800de080143b32af64819c08000e58a216c8056080595d000368800c08068d100f640803a08083e900ac74802a333ee800bc426980000a08029bf00165c80ba0f634800080d0bb800347cf980001208008230bdc0c802402e79400b48a092404921daca801b00ad1d8000e081068b00581c80180811327000fbc80060802d1d006730800a020a0c0014362a14004208006c52b68d0800408008ad04e918801a,
  0x8025b10041048098081f0400a0118074008c082569f000e3c819008640990000248008319fdc001008003d10d614c80686cafdc0016cdf7b80180268bd8002a0519b40030080067f62e59c8098c2bc1c00040801b73028764808008009c7bb337c808a080035526fc788234080c46f0001a081bc2d3f08023a080013389f3ec81300800503028f5c80120801ba7013a10802a0801459006bdc8024081c8530002ac809608002bd0fa90880029eb7cc000c08042e30007c4804c08016d3004cbc803869f86c00220804165021180805620d7c4002e08021c7000e8880b614921c004c080028307707c802a081a96b0014a0801e0554c400aa080141b0345d080660db55c010c080033b3b1a8c80fc32d1a403d4086611f0000348148080fdc90051cc815608000fb01f47080d2080742d000dbc80320f19d8002408417dd0000808006080092317e43c802205b8900024025ed80038,
  0x8006531ea4a880a0080cd570004c8801e086a72d00008483b408016cf087744810208008a5006fc080ae080042700a524804401c28c000a3cb928001402a3a0007201bc2c00760800e7d0fb73080080238c00052a041e40020182f4400600329ec00485e265c004e0800b51384230800408023d5000888801a02132c001c01a4cc005604615000186056200024166f58012c0803db5001700820809b13000b4080092f00a12880f68bde2c01b20800b030063e8802408b8b79000050801c085ea89000108802c0b8ae00030080011b476300800408018550079988018080224f113538800e080c1450072ac80245b373c007e08004930310a88220080014b3d63f8817c08004a310fb7080460c8034000608ad38012608490b7000354800c76463400020800527024610803c080010d08003f104c16900062d9964000a077fb801862770440018,
  0x80266903017c801608003b301534880060cc98400de0800fd30015f08006419b5c004a0800443581c3080600816711001df080160800095059574807808041cb000834801408009550a67fc805a08000ad0364e8802a0c11a1500000480100239f400ce081a6090000988024080095f00208080300804783004120803c4b43b8002e08007d3006d8c800e02081000e8080016f0c4fe0803e0803c2900316c80c408032b305f16c802a0800a9900412881020801a4d02262c80860800115080028300d61902aa08001bb00d59c8132080000d08004d5388ec101e0080823100078080480d1cd0001e2bfa64000893b4940012080007f08000c503ba810006cecf8c003c3ad18c00362e3870003c0803b71005db880600afc7800301ef8a8002e08009713b9db4800e08016d3028b80804602f4b40020080259306748c801cae6b940012080023b4f639880442a3b5000ac080e84f0008e8835a7cd67c00020710c0000c,
  0x4177e0002c0800f670305c880240804603025a0080102c48a000240390a800020801c3d013dfc80120ef6f0000abbfe5400080800d4f250294802a0800529004df880f408018350139508014080acf7006578800a100003d049cec801812df740038085aa2500005c803a08037c9003540807e080501d000e0480720807c490002a081640804a870098d8805212825c003e0802ed3001e98810639488400ba0832e6d000078819a8ae65c000a0803b11000c3081920f3f9c00ba080061f007248821e1a5a5400fa0802065001608805c063670000c4c3348002e3b255400260806d73012e90801808011691ff9c0800c080ecdd0000f8801c080158309db908032189c04009c3b9b3c0070483b7c00e002233400466b7be8001a08e8717000014801601a6b80074080246b0e28a0815454eb98000c080551b008ca0802c028d68010c08019a30d75b08686,
  0x87aa740280080204d006fb480543daa0c00500b66b4000a29f910001408002c55554b8800c082fb5500013080460800dc70091d4802c2e4c2400b804689c00300815e4500012c803e0c442000a001f32000c0080004f0a0c208180ab5160001a110384009608146030020c080369d559c000a0800409100ec0806806f9b002aac32304001eb01f6000500235400036035cd40028080083f003dbc80d80230f4001a080099b5867e082201025a0004e0c243c001408004a3715f4c805a809518004c0801a050a833080321c0d9c0006080058f0031a08058940d1000200807a690005308030080015d00f83080be0732b4007a6b1320002e083c09500003c81c208000e3080040f033cc1006e08026650060a4803a0551d000180877d1f0000c080426ddff4005c081684900024480d0080017505514c832c1321940436,
  0x80121d0231c480420802a8b00062880ba1019a400be080080f40ec7881f408046e500311080340800119080014b02ce3940120803ffd02a6fc808408036610009fc8008080006d24b38c80ee0805beb0023d0802a08003c7010be480e00800a631d3bb480b203ad8800c008002ab020a488182080cd9300418c80ac02d9b40164028f3400188ad724001e080b4f70031a8804806f86800100ab2e80036bf19b400a41b14b4008405f384028c25200c00300858f0100021c808a045b10000e081c4a100154c82aa080118d007c20816e3122ac004408006650034dc809c083029f0000c4803a0803037003f3080da084274900010480661317500048486c400010080762d00fd20800c040b1800080351880072c14b64004c0800cc7005154805a0800b4701e9d8805a08068c50035ac804408002cf00c0d4804608001bb18f000809008021d70064e0808a0800bdd0a5b7c814c088c71d00005c8204,
  0xae6c0014408001b121d57880143204d0001c0d84c8002c0804045000e008046039b04000e08001df00b948804208001510419a480060657e800820786cc0012c866a0002a932de4005a0806c31000528801e0801e2b00b0f480320a322800040801c4500081080420802a0100378c82ac0802c7704dcf4851e08011630789f88024c5bf70001208115630027148042022dc8003602b42c009017435c00065380d0000402d048002408009490a710080600809e330023408024034878003033e958007808005c91cd6e8802c09d69990000108010080357b01179081aa1e6f2400060805597001ef0804a506204002429082400cc032054021a080084100550880d403928001002ccb8002940800bfb42c4f880140c9d10002a0d5c1c003004557400040801d23000aec800e0e56a800220801645000c848074,
  0x5efef000020fffdc008a0801147007dd8800a0801e4913d07c803e03d47800dc08001c104335080a208007b580760c8014034da4000a08003b30bdf9080200802c9f02d5b0801e080247d00969480240809cbb000bcc801e08008cb002990802808027c10af500804a082e94300093480a802386400b409c66bd00001c81c20db05001c008000c57d145080c813b0a0004008002dd3ac3e0805a01c20c0014088804001ebb6d480042036efc007816a1ac001808002e7007d7480220803703044fa0807408ce58004ed72394011408011d72cd9dc802a08000e95bca20800408016071ce70880f60863eb300003c801202581801d6081b14b0000a480ca08002e7009858803608012df0017f480180800dfd01056c803c0800c2500ca74800c0800e3b046f8c804e08004c100eb8080f2081497d0007e4814ada72a8019e1123840058080008b2950d480a20802417001bd8802c81508000a0,
  0x80055d090fa0804c08098b1001578804e257d540012131a78005c0a4b300148080770500e10081760447d400123fa3f0000609e5f4005e08007bb0084d8807e18d524001803dcec00600804e3d0008dc80382018240012080099b775f18801c08008bf00da70800c0812445000a98811a7c893c01400752a405681556f40096070a880032c6ab5c001608000ef1e45d8802a08620f30001bc80801a604400ca080159700417081a069a970001e0805c87003a7c802a021520001c08a9805000018801421ce00005a080476f0005bc803619a8a0001c490548000ca38e70003e080031d11c17c801c8c43840050080650b00032c801c08009ef4469ac8026022e38001011ed58000e4b6ee400661995b000d2080008908000a70ab73501ba0802051000d688062896fd402bc08010b100ce7c809032ef5c0306,
  0xc28b8c0052027a80001408004cf2776b88078082fa5b0000f8800408001cdbcc8e080380808cad0021b0801c2a7428001ecda7840012080007f080025108f9590068572e28009a0801f1b041fc4802c0801837000a9c80b208045f500d728803c08004fd009060802a08038050254dc817a08001f311c08880c8100001d18a49880360801541000ebc807885d53c01182de9dc002412690c000e08004198a7dd8802403b510002207e6b40050273734015008004430133e483cc01dee400a6065328003e038644001e2e0130005297be3400481a4d2c00680f33d400d808024cd102cc480420809c11000668800a0801f4b02ebe48012080455500198080840800a7f002b9880360e8f8c001e157590001e163d4c00120820b4b00027080300801f91002a308030080610f001c50806e075844005a0800aed008ba0837c08001cd027c18800280d85c0042,
  0x7e2bc8005a0800fa70041c480241904f400180c294c002456ca54001a1652f0003a0238a40098080096b0e8744818c194bb402920801aff02f61080b4034218004a40e4c4005a080364f07e34080161e99cc000e080ca01002c0880220800d0f00723c8030080492b00288c804e0819c2d000198805a4200e4017c0801d23036fd482f252eb280008080236b000848803c08004eb6153a080220800191a1ab4c803809a618f0000148046080cf5f0023a08030080008908000c104e78101ee0800f5900ce24802a0829519000250803a08c57d700006c809602b3b000ec5a3cb800540415d0002e080e16d00027c805c0801ce104478c80720806a3d012b98801c080010f601b00801a08014e305203480340800827003a5c80080801de10c2a0480040802da900ba248026080166905320080b81748d0002c35508800340782d00036095f68900000c80ec080033b04e64c852808000e30bf2ac800c,
  0x80477d00321881f00800455003ee882120806ff50002cc81260e26d80096024a24011808008e101655480120803b9b002328800c34a1f0000c08001cf0f45488006080150521ddc4801408a722b000064803a08053950003f0802c08d18a9000068800c080051500c32080420d044400640803761010dc4803208006df00839080280522600102080adff00027c8416428b3000180813747000100809a08650b7000204837208005cb371808804217abc4000808f3d4000608008410a8d88802e080013905517c804a0325e8008a04e6bc004e08042f1004ee88046080057706147c8036080025f3593d0800808c4e350000208042049e7400280328bc001406c6640006080325d00db98803cdb14e0001209ed34011e080012500cfc08066160a1c00840803c6b019e3c81dc080025f1971bc81d2080017b00b7f080da08002a125cb74802a2e80f8003008053fb01d8d881021e1d740016,
  0x800cc7001bac801208023c50008d8800c1141600060080098910522080300800907039200805a0800dd308071c80700b6274004808033250008dc8038ac67fc008434123c0004d7e67400387f55bc004e08009356cad30802a0805bf300382c802a08001e7cf4bc880c60826b750000dc82a60825c13000130812c080115901b8688022080001f0c04bc800679d2c80002080008b080010101b5e500647e1bfc005a0803d850125e88012080077901cecc834a0800277009790828c08b827d000048809807a6680030080b111007a688058080025f02afa8800c0868e0d0001808008026cf0000ca79d08003403e130004208ba18d00003c803c0800d0100d8cc804e080035f659d188002080007f4180fc80340800a5701cadc803203ace8009468be6000487faaf0015c080002b080003b5c9b09001e0825dbd0000b48036742bf0003c01b018020c01f4e000420800985138fa480a610000472348d0814c,
  0x1a0d400e2041f700048048a80002c57ec1800580800cc72fe6688062080264b019dd48034087a2210000248030080162506c35480fe298eb00030080547100fd90802a0804561003d4c841a08003cb20f818807e14ebdc000a0807f31000e8880185ef54800440861829000040801c080033700bbf8801209ca8c00480801b410008ac8066080058f00e6e880260d30cc025608002a5c366f08086393434000a0800ab585f7d0805606a0c400a208000ad08000c5c311810072a6088c003a0fdc9800b009d9bdf000008801e63bfec004007ade4002608427e1000140804e51f2b40294065a94008e080024b00df20805a08000b323e704806e02ce70007611daa40002061ee000940579a800fc08001cd02d3c0804413b1a800340800025af78508090d9a6d00378080020b009cc0801e0800329436824803c08002f948e10c800202e9e80096,
  0x800eb900111c800e0806a9100bee8800a080144502c07c803609485650000188020080385f0004d8810c08054eb01d55080d20cae0c02fc2475ec00520806c5f0049b080120988440092087148004007c51800660819aef00023481f208d4bb500004880da0813b790006a4802808df2f100003c802603f968000c08005030cc790802808000650fd5c08086403a8c005ad98680003a08000d39a503c8014080664d00c73480161b3c4801321a3f4c0032043fd00028821d60002c08012df33f7788010080085f018948803002035800c819dc48006001b3f8003c9c980000107274a0004e08003970ba65480980806e7b001b94818a08013df0b3d0080920802ed300526c81e4180000db1902480802451d4002839387c00601409ac009801c3f400dc080d77b006e64812e0874c00244073278001a8e1984001608000df0e9a488002,
  0x80a8970054d4801c0805a13000354801e0801e7100e5808030a7d1e0003c080006708000ad0aa119001e0806a4b00d764801408008ef416054814a080042d00a19080fc16c6a80010047aa8003601ade400603cf144003c081e22900027c807e0800125020958809e27cae4022855125404680802f27015ecc8046084d7190000308014080033d0a25988064080009501ff20805cbab818001c08713a50001b08056084e01f0001348034695e7400cc08218dd000bac8042080007f080013905be01005a09089cb00003c804408013f911e6dc80060afc933000008803a080078b00db3c801a10d9b000040801c190835f8800c08001191348b08060080b46700339080200800043080008913a7b100dc22a7a803500cb90800286f3b2801d608021e500161c80907d94ec037e03bf80000c0803eef000398800408001af03d320803c0d213800ae1edfa400905512a400920b487a50000088018154768003a,
  0xf508000660800c07002b0c803c0803e05010f04800c15a5ac007608000ef1a4438804e0f7fec001448a00c006a08000d30800443016f210056081a3f5000dfc824c7a3f74007e0808c3b0030a08096ca967c01200808acb00ff7c82a60804f2d0052a880160800eed04d334807e0805f4700a98080ba149c940060080158f051144807229e51800300d291800145e1da0005808000c108001af28e6f10018080002f33f300802c154088002808003370265688078080a079000978803651432c001e0552c0005c08047cb000508803a073b6c00480818bd50006fc809c080051778fc6c801408210190002e48036036d8800dc052c80009e08016c3009bcc813e080055d1dfc68820a0959b5f00002c834e18699800100958980006083d09d00003c812e9455900150085853b000130800c7a8208003a080028d08002bd00615d000608016e51399c8801249e0cc000c0cd3140014,
  0x81cc0007e10c9a4000e0dc17800a20800e9500afdc8046081dcad00007881047df5f0011a0831e0b00004c801608015410015f0804e0802f5101c11c8006737c58001e87e88c000607650000787637d0002c2b2788000c082a109000aa0810e0801e4f001b44803a080ac8b002e50805a12cccc00ce08ac4000760800ceb002f4c817a08295910001e0802c08019b5007888805e55b9240006081d5270009c0801209513cf00000c803808005c921f194805e0802e33001290807e0803a79009d1482ca0830bd50008a084528cdb44002a420ba80034084f3630001808056080047f0351f4800c0800e5700ddcc803659839000226ed63c000e08001e7017f9080284e2520002641ba54000a080015d00f3c080140801c4f0097b880843c22f000a60975fc001893db3c0014058e5c000c0d86d4006a080817d004380804e08001c110bccc8032,
  0x52ae40048ab1c34001c082f8a90007bc80661eafb001103bd0b001800903100042080016f08001fd0b3c750088216a74000208005ad04fa0880480c2278009a0a728c001a0ae140002e080032900b4b48036080009d0aed9880ce081cb0d000424803c08000b5028294803a07b270001e080c76700051c8276080119b0019f880380801bd90c13588042080015b01f34c805a080134903ec60816c0806227000df881140802dc706d560802c080026908002dd00f8a901f00f0e8800ea080048b42491481f2ba2a3000060800a75b29d7c80548b00440014081b149000344801c080614b005424808c0652fc003a08018b903513080021cd5cc0018080d9d3003ecc803c088c01100013c8036080167500b4e88004081fdd50007b080980800581003ec080a8484510009c2571b802040800c6101c970810c08009e3010a28803808020510349a88168080386500a138811876e6d8009c084c2c70000308018,
  0x27f54007e0801529090a808006080302303d20c803208028df000cd0804008dc2bb0000308104080008303be18801208004ff3886fc8348a37ef4001042bd0c0014080017b080061f015495407e191e3000b815fba0005612de1c001808018df0029fc80481a647c001c080457d02d24c803608099d700a59080240801b730aced880d40801a2f0181a083fc0800133011f0880160800971005b44801e219240005008003c70072208046082d4b7000144804808000c707a12480060803f0b00331880b40803bf5019f50800807a680001e05dfdc0028080125f1d864480380cd19c0010080157f006c0c80200800be910ea24801609dc717000018806208071cb000cf4801e0811fff0009f8804c0803533000ea08096080295d01914c8002049bb0000a080fa4300443480440800ef900368c803408000b50140dc805a2ddae8026a08016b501f704800e08003010125c880c41a2b0000360a5b5d700000c83c6854dd80002,
  0x8043e700b3a480ac0801a8900423c802608074b1017330808a67915c003a08b21f3000048803284d2d400360b7d5800d808104f9002248805424d66000c008070ff0111e080a8081df4500031080462e835400302dd7dc0032080229f03a840802808000ad018150800e080c72d000be4802808023c900b9c480067e6dc80036080139f0352d4802608731ed00004080100852d59000060803608213400500803df30003f48124d1904c02a80574c402a60805a85002890824079ea90000a0855f610002ac802008158c500116c801c304bcc00180802fed005db4806c08fbc1500003c803c1ccc44001277250000540801c5501bf4880243cf990005aad0d6c003651c810003e080a03900a19c809c067d54000c080b40d00b2dc802455e73c003410e30c014008018b900844481da083b99900004082a40801b9d0009d880f22ebc44003a0800101123ae08012,
  0x8004450182f8802808149f300046880440800b293b8670806c08068e1000248806a08014e71aed9480180806791007164812672d27800480f9ac80062080496300d51480ca080010101350080800809ff5008800817a09c769b000014816802d884031ea6ac000052080094d08460c800c080a1fb00330c8030080045d00542480e00a14f4010807c124001809edac001c08002a1048ef48048080013908002a506294d009808000a70800101027d65005a08f40bb000058804c08014e312f2a08012080fe63004734800c06156c000c08190f30001ec80129ddf2801440800a6701ab20808a08000fb03acbc802a0862e610000a8803c080058f7ce240802429e578001215fe7c00b40801387345654805408a2065000054807a099770001c224358004e19d6c400320803229000b18808a0c41bf300000480e8080108506516c840a0816ba90006a0807e0800bb70039bc805802c76c000e2a0da800b408000fb021650801e,
  0x1bfd2000e4088ccf500007880083003980060029d5800280829719000888805410cd100014080026b007e58800c080018d04033080ea8f290c012a08001a3080087100be99005008eb88004639aca400267b7cd00030053d70002e09a61bf00000c8044080128f003a3c801601b600001402e708000a02967c01fa0802bf9003e30814e0824c4f00024c801e0800337004548812808005576dc478800c0a23feb000010806a0800449318ce4803e08002a19b6540806421aea800540807361015c30811603559c00d2080042707360080ee0801a9301b7ec804808052e5000d2c800608389930001c88002080085319936c800c0800ae701ab3c8024240d84001613b7f800a20fa5cc01161149c800ea04115c00d008008db0043748380080655f00133c80ca08003d7061f80802a1ef3cc003e08003b90837d0800a6a425c00120800b1505c3b8807808008e13b34788050,
  0x53fbe0000c080392f000c78803834ea18001841a3c800420a27b8700001484e408001c9209e4480563b4a3001b008003550384508022080010d010b0c80367d5ce000560800c311a911c800a0800d0300eee0801407eb38004cd308600012080151700f2ac801a576cf80042080668b0077ec8082080000b080026516260100021261cc001604e45000300bbb30007a0599b400300c6d3c0214080caed000b1c810a087460028e0803a6d0423f481de0801727008dd880240801c8106c3c080660800c91007e5480660d72c800260800bdd005b5480ae08012b5001d8080400d5f00000e077c5c000a08d454b00003080140280a800100beba801565b1094005c0352ac00340801253080cf480180803109003aec804a0827827000ce8801e080317300529c803a08007bb0e878880623bc1740072080015d059720808a023474008e093cf00348,
  0x1acd0001414dfc8007c268fb0015210f324017e08073850190b080c034a4f00068a5004000ae08024fb0831a480d208005270031c0806a0485c400aa677ea800a60560c40008080808d0005fc8012080041902f3788018080285d00fe98803c080892700e5f0805e0801ac90009fc806e0800fa30011188064046e3000684853c000944053a800680803623002518802806f43801e80800ad904c6288088080a98b000df8803c915ea0001808005a71835108038048e00002e082f447000054801a41d2f0011808001af99e1c080680800ec33dcdf08328080528100bfa08122087b15700005c814208000ad081828801408002f9527530807e835ff4004608068450126d8800873065800480804c990176d8801e080121f0edb8480340d7e8c000808001cf00fdac801615dae80030080011908001b10de0a900a4080026935d380806408044db000b5882400805b1f012d68800c,
  0xc5c9580020537118000a02c2a4000c083ed40062034288000c08001e70261808024c126280046080043f0c3ccc807809edfc00e008030fd000c5c800a0841aad0002288092237c1c01c808070a500038c83d816eafc0160080534b001464803c08a264002a0809b51000378804e7a90f400028f92e8014a0808da70095a4802a080016700d150807e080205108c80c801e080d62d003728807822256800220953f4003603fee8000e2d27a4002407331c002808003710041ac807e01ae08004408003b90048a08028089528d00009080320751cc00be17625002cc4bc17800608855c8003a13047c008a133350003009fa5001581e7b400010080ba61009a20802a0805c0f0085d480c208ff24700003880540803ba700b8a080220800a972014d48350605f2c000a384d9800683fb3d80004,
  0x8000d39fbbe8800408004c70c9780805008312c50009e081aa08016c30fbcbc8702318478003a084604500003c80080ee24c002e0246d800180800269028f98800603ba3c006e093790004e0800043080073704f49d00160800115010d28805007b808001c02c9d0003c0806641019ba880f8362108001c2f3fd0003608018eb0405fc8030071d54000e4c031800400800943026d78800603495c001808035d500f894800c0804db100189c8018a65024003c080042700d104801a312fb8004608003131241ac80680800dab00256480400802db3012c548066269df00138027d20006226384c029e08003d1026520845e039d54000409a564f00000c8006080011508001b7018d51002a01a96400020eece8005a2ba2c4002808006ad03a9ec81ac0802ff900085c800c081173100076480460800fd90469f88014081cb250008b0801e01ae840048080025108004bd006a3d005e,
  0x333dbc00a4537cf4001208025930005e08012066fbc00fc080195b06a7bc840c08004439bfa84802a080035b01033881801c15980212080149913b574814e08003f103a608800232404c002a060ac0001c08001610547688002085b11b00002c80a808000d301b274800408000ef0800101017a9d003008015c500249c800208303e90000688018080043f08004cf009bf9000c38518000fa03339c0014b19af400045a8ab400364c1af0001a08002e7093c2c803a57a9f80026080002508003550a832d01fe080098544020085b8080326f0069708010081e15d0002d08048080135d000ea0802a0808eab000e94803808054b3010bbc800a08000671acd188050088a6cb00002880160834da10000cc808a081e917000078808a080010108005ad021295002a080011503cb40801e0800b8d01b4a48116687f9800102395c8008c080009506aa60803a3270fc004203af08002ca36390001216d38400040803b59000aec800e,
  0x800ed100281c84ba088488001a080152b00805c803c1429f4001e080055d05302080b40801093001928805a08064a300f17c801c080e2bb000b648090109824003808006fb004ec4802e08012b91b5e2080ec16e1a800460358a4000c0339fc001e027eb8003c08000891092908044069c08002a0801a7b00d75c801208016750028f08018084646b0001c0801e080337300095c8010080001f0c6ffcc02c617e2400760754200060080122b03c7e080060800eb900393c801217fcd000ba16de44038a0852e8500037883500801d890510f8803a080051706bb5c800821286400100803a87001ac48030080092b02151c805a04473000240803bad004c3881b20fd7cc007e08054df01dba880280f85f80098080051504f3a880362c0174002e08071cb007da0801864f4d00006020d3c001808016af01707c801402999c0076080051b005b20801a01b0d40070,
  0x803f650471a8800c0c64e0007e08006475cc73c801e080f40300442880180a77180008022bc80030021058000407254000240802f0909eda88020080df990005c8809408001197e1830804808021b3089d00803c0800f7f0057a8805c0802c2f05425080100ac2f0002c081c6db00074880b20800107ab5acc806e01b2d8007808001b70094488034080004308000c5048841000c08007d38d1308805494710000720803571011a848048080a9a300ce4c801a080026b4dab48814e523224061e0800101074b8080200834c310001c08042080782500460c802204dc5800380be0b8000408000e5182100809e75dc1c0054134dbc000608f3eed000050805e080549d0002c480121a055000029b6b54003a08001990418c8802408004c101d490800e0809fe5001714804208003fb482530803403dd8800d20800c95005244807808002d707254c805008051a10262b48022604a70004408068630027988156,
  0x197e00064080016f080020b043219001e0823d9b00009c800c08031430040ec806c08013f9004a7c84ac0800b8d02026c80060adbd8002202e0740030080118114c39480300cecac006e08001f349bf3880300bf45800544f7da0001c08002bdcb1588807802bae80018021528002c0802a6b0bf410808e08694b70001a480260a3aa7500000881302ad33800f80dce3801300800f070077b8819479f910014207bbc400d40802be701a2e4804c080064d04f35c800c08013870203dc809808012233d8424805208000e325b9c08060795900000e0803085011884805808037f7000f6c80120800c3101cc5080320810a8f000104803028ab34013c0800065079134819e08001b70138d880325b3234000c08003a90068ec8022080f4550001988044020bd00354756d48044a353f24001603ca98002c080253d0074f080420be99f9000004803637cbe0002a9ef0fc000a,
  0x2e2b4003816fda4004c0800a9f261dec802c0269ec00280ebcd400f60809bb1004ed880c82634880130082b71d0004688188083c01d0004d8859a08008c3036f14801008000c508002b307ef55004e1dec08000e4dedb40076243ab0000808007090b76a08070047f40003608025cf0008f4800e0802a83000ad880ac08000a3080027701cb61001401f92800280823d7700016880262363a40006264290001c0801b47002448800c0801981001bc080607cfb00003608002ef8527ec800e0d9118000a080443b00042c818c080006b080009502543502b801dc040072081bdc100010880800801f0d00153880600940a8004608007cf081d8c800208002ab9b994880041e1b600030082ef0f0000c0815008012c1002fa08068081bacf0003b083700800a6700f030800227805c001217d178000c0800a81533050807e0800a99674f448046080aa5900304880022c18cc003c333b9c0006,
  0x8022b70dafcc80240800b23001aa4801e0800d8d010f18801e0800dcd00dfac805e080094f3b4e108024033018006e08e094004608082cf013ce080a202595c004848ae0c002402f01c004e080108500ece8803c0800239080030100e73100fc08076b7000708800e7bccdc000a05cd1800448ca5c0003a09a52400024ec6f8008e0802a9d034bcc802c072ff4000612b33800220800aa94a6cdc803e66e9c800960801e71000f8c810e081adef000140803c063308001e03be34001e03c7d0040888b64004f202315c00180a286c002a508cd80004082e931000630801408028750644c8806a0801e0701b144804e080214f000888805ad0926c00060800a49c17a48801a22093c00402e29cc00180802417002a54800608009893557588024420e40001a080da0b002b0c807033ec4c00480800119075f0c8050084623b0003a4801c,
  0x800e2102b08080020831553000104800408020e300228c80260831cd5000638804631739400963a09b000444f6bb80028085acf50000788086d4368400360800ce31557a0805a0801bf7001c4c800a01ed68006601c7dc001808088eb000f84801a0260980078b18ca8023408003fd10a3908588080045d3037c080340802b31040068801e10b11400800806d7b00e89480b202b99800f23ba164001c0e0124000608014590522308024080022300ff7880140800c7704f420802a05bb64000a0f5358001a02020c00ea023cb000580800dd5192300802608065b90028cc802e20467800c2080092500236c809608c8d2b000098801e080103d004654800a767148005a080a2a900072c800c08017e916f314800c11238c006e6d5fe8010e51c094050a0af7d800943bf4c000660800aab12f3fc805a021e40000c0802329008ec8806e,
  0x12e718001a0330dc004209a6ab5000010814a0803b810038fc81b60818467000250811408043f9027cc8818008030290036988052080072703a5cc801a0800053080051103f431000401d23800444a05c00010071460005a0801e2b0021e480fc0828f790003848102087e151000030808408012bf00133885003cdb380034080025108a300805c08036bb00ea288054080051b009b6080060803367006bcc807c080010f080029504f98d0018081c2e500018c806002d20400920800f9502d7b8816212541400820809a1300084080020800cb300355c805a128f68003a72d11c000c35a96c014ac3ab180090080058f04b6a88008080438d010898800c3f512000180804faf002c50809c0801b2515c748803008181010001a880520809203007e6c8342080172701647082162afe4c01e208006f7025fc08006080014b0c6f3480040800de700216c808008002396db5bc800a08008690bd9d880481a6e08008601d32c00be,
  0x800511090f7c835e0749a00032ac69e40004a281e400680801999005ac4806aa514700008cbca400034080457d012be88006080142132f0dc803e08873a9000130802a03fac4007ec23f80001e0807beb0179e484da081f7e9000c50801041d03000a206084c002a4e1698002a080127100624c8036080015d037368801e186b4c007e0804b43000de0810808100e1000570803699ec0400600809b6f002d9c80180800241011964805c0800101080011901f835004c01acac00547d981400323bab3801c60801307051f9c80180803eb90100748020036afc000a0800a75003c18801a080056536ed2c800c033ebc001e9ad780001008125d700102080981b17f0001c0828411000468800e2c200c004e564640015408003d1008c2882c408079b10006f0804a62882c0066b58a3000100809c4d00d6b0806802a3400010846de0000c,
  0x800685061800808c080010d29b558800ac1d07c001e08304c700007880541dc1f0004208003ad02d03c802a08206ff000dc880120815fd9002db48084037dc400da047248003a08017f30535a481f409cc9400c008006fd20db54818a03547800c8051188003008001d3080028700b1890120031948001608019ed2046fc800671bda000483a0c50008c08004cf0e5b2880e408003cb04de308034080013d01a838817a21066c001402f4440028080fae70004a4804854d29c00020800239038038800a019c5c00a803035401560800025092c2881be819b3c01da5b59f8008208017d500156c817a080015d0aec908012080772100240c8014080055701058c80a208000a739a1c080b40806a870002f880280808e7500052880200804603001ef8807605cae4002c0be2ec004606f708003095f928006e08005f301a77480ca080007f080040f084c7900140399800072,
  0x8011150ba1c0806a298554019e0807895017b50809c0803bd10023e8808a31dc640048080b1f1006bdc800808087cb004dd4801e4f3ac800b408009712b6c6080120d7c6c00182b198c004028230c0054875c7c002a0bfd9003ba08156bb0001d480360802cb70049b0801a4e664c003caec94c0006080d5230008d8803c0851ccb000040806c02ab080012080015b08001f300c29d000c0802309002824804205faf8002a09ee89700001480965223f800ca07575c02a808070f900362c80c008010030044a480400806a370007d480480800b7b1feb7c803c080392f000924814c02251c000c39ab7400060b0680000a0446c4002008006791feebc8094080005308000831ad90d001e01dda8006e043abc004003b1e4015213830800600a6f19b0000088052080260b001a0481760803a1f02fa2880b8080014b080018d06b6b900360393e40002081192f003758804c,
  0x5777e0005808017c914a2108018163a40005a0a392c000236f6380004099f00007a4bb05400e40835e8700007481da0823b2d00011082a0027950016c0800503021948804208d81c0032081ca03001670800a44f01c001e04eb40002c01f1d800cc080022dbf27b080e408016ed0c0c88806c18d39000480801a23005e6080fa38e71c000222c4d80034125940003c071f580024084300006608074a70019ec805a080e177000180802a08000590800151029afd001824cc6c005493cf3c016e0356580254036af00036555034008808024b50114e480620b7ad0004608089f5000f2480f608000e3162be880180805b4901522881520c13f4003608002c519cda88010080c0d9003f48800c08044d700042080121886ac005008024a10097548130081df27001614820606a330005a080238f07b08c804e0801387004e208030,
  0x80327b01ce8484ca0825abf000b08804801af68001c0800d4f001380800c081d5d50002588096080187100ede480442caebc009a03be8000c64b4efc00987ee6140012d814e0000c7a0858000608a07c0024158e4c00061cabd80052099984000244f18000240801073001298802831fc6800140865f2d00014080e80510300030080003d03ac50801e0818311000654802a0800cfb06a200806014c34000a20801b0501b7ec810805fd9c04c89f59040048080f38b000ce48044080946d0089cc80280803c6b000a2c806e080696b0006e8805208001a301863c800234dcf0000c0abd13d000008804e52e40c0046080010d08002ab02f9110014080056508006ad0040b9009c08041bd01fed0801606ad4c00140801c13001f04802ad784d8002a085f50d000034807c024e9401e008292c0002091e4b7000028801208b6443000034800c37a03c001e,
  0x8006c500ef1080200750500078080416500a120804e1576c401609600cc0012266a600050080008302530080480800b230056f0800c080024b0077a880ba08002ab01d2cc800cd93fcc000a3b1c1800487c3548004a08019a300199c801e08012bf0f560882d02aedb803767335240024080018d117e34811aa382d000c6a36d9400140800949ae649c801c6fc594002a2bad900032084d89700008c805e080388f049f508126050f040014080052f0af4848016082fb1f0000f0802608345f50002fc8016080b8a50010688068856fb80006115a6c00160842f2f0001b0801298ab34001e08062fb00cf30800208000c50800137025eed000608022630e2460803ca52ab8004008025d9001c688050019948002a08001cd045ecc80300801369032aa480521fc770002408031f701ace88014196900000a4903a400d208002cf00a0c8803c080161b00ad7082fa,
  0x108a5c0032080d2590042c8802a08144410024048082080040f0041a0800c02fb08000c0b3490001403eb78007c080006702fa90803647c2ec0080080213505909c801c19575c00380800409699eb4838216f2a8007a09bbb400100800049080019906221500120834e1f00024081c2083418700006c8140146c2c00060800469596b1080220843e0100053480380849343000254800408023ad00db0c80ce080b047000418808807924800302417e8016e08003b3004d64800806bd2c005822b38400800800d1f001dfc80fc080055723a6a480780805d4100094c805801eda401504539fc005402f28c001a516bc800727ccce4003404d01c00540800a3d175e0c82f444280c002c0804643007e4480b2c2b0200002080029506d8f4800608001bb30bbf0801808010c900bba0809005cb400070656ee002520838d95000084801ebef80000d8,
  0x801d3f01621480a6080049317b9b0811a0801edd0008ac80de080013908001cf1654810024bfca78001e79a75400180824cfb00011480ba08000c79bc1188014080103f00887080900802ea50073308030ac7510004e0bd114f000004801e6d64a8000c8f41c002700912e000ea15f97c042093d54c00760800871018120801e09f684000c38c61c00622ad88801b0087af65000068800a099c35b00000c800e0807e2b003358808808007db008508806008005990878e8801401b1c000be08005cb01539c80120802e93002e2080366533340026081365b00048880160805dfd00f93c803e5874400030080068300d6a080420801471084e248046025a70001808009c748e820804e42e0dc01980805afd00b1b480a2080018d0296d0800208018a71c826c808e080259f0e2e9082401000125031830826002d130006615a48c0058080187d09dfec8122099fba300001081da064a540010,
  0x800305008f08800408000c5036480801272f3e40026080a6df004c1080183693a000300800e7113ad8080300200200042bd87140072081d44900056880ba080438b004174822e0800761003ff882f408004fd02c000819008649c3000060800608012b322788c802408002a5069ce4805a080153702fd7881349bde500046080521b004ecc80c2a425a00088080d2e30001b080780800191080029506192100380802c81000970804c6faba8000e0802d43007c6c806a0802d0700e448800c0383d0000825cc40004e498df40016081e1850003488020a101e80042080b27b009f94808e080023b08003b90064c9014a577164013aa6b59000b8080092b00ace08018080a6cd0003f0806e08041cb0048d4842608060bb007b88801208b7c2b00001c80840fd454027408009070a329c801408007cd06ef24801c08003b32614d48014080014b08001eb083c85001e1c98500022080006108000c7048edd003c01e15c007e08000c130df68803e,
  0x2e2d400b80806c3501599c831a08004bd063760802e08006ad0296ac803c2a657c000627c540003008c72cd000060800e0e3e4c002a08022e111bab080ea1483dc000488f04400300801da70f05dc801e4f22e800020b4df400641c137c002401b3840002083a71d0000a080760800f5300104481f808000ef080036d04cd0501160b5bf80034080010f08004e101773100380801369001100800c0f683800829271ec012c0800c3103fffc80da08008ad37004880f4618c90049e08071050111cc8008d9c774002a0803865001df0804e08108d90052248012050f5000360805940018082a12b0000bc80220812d0001e0804a0f04620c800c083306100032480320807bc70149f8802e1000025080003d4f9c15006e11abc0036a080894500ad7c802608718ed000020806a0a8a14000239aaf80040112428006208b454001608001852033288060458b980008,
  0x800167a6ef008020081a61d00034080c0080065b01e4c080822619b401b8d16b34027a08008ef05c68880ae0800a3d009834802a0295c8003c2eedb0002c08214cd000548803c0819f270005608066055b7c0016330e880030080002f1ad948803e0801d35003f74802407c7ec00c008048130079cc804e45e0a80088080b2c30012a8808c0802911051c8080120f2c54000603f7d0005208048010128f4803e01ebf0004c03049803d80800abd1a23f88362080059900a18c8010080f7f10002c480180802531033684804a08000671b46c080460801bef004c5c809c044dfc007a020e18002a03139c00100800be9007074800c17c51400020832bcd000728801008c6e0900001880b608002c50098e4802a0809a250010a8801c01a9a00062161ca400d80800f2502840c81980385b401200805ad300f08c801c080064d004af4806001d9f4001e080042500a2d88182,
  0x80023b058e0880300309b80052080010107182c803606aff80038080061f0059d8802208254690005348056080141b09e31880120f2f5c00060eea78002e080690d0002948018080018d1c7dcc8018080057700b88c80067e17400024080038f0134e88002082be1f0001dc800a08001f3027a20807e08214e50000cc805a1aed1001a008e2d3b00001083ba0800d01092804806433a2e4025adb97000004097a07900001880060800281022ac4806e30f7f00018059360001c081ab6f0000d88060080acab0012a88036355d3400120f1ba8007a081a5610003c480885b9e5400920813b2500053080ea080d5b50012ec803401f4dc003201abd0005e081159300039c837408c264000a5356680002080904f0002bc800c020d2c004610b6f0009808e700002208002c51f93ec800c5f88cc002c080033b07b334806a198048002c04fde00010,
  0x8001fd040d948002080309100fba8804c0b46600032080b281003364805a82a338004023e158001208009233a10c4800802743c001802350402280d2af4029a082e2c70000a082dc046df8000a1d9154000ca44dd400320800061058378802e084e7c004a081199b001088800a0800c83042e1c801e2d54180006080250100461480140801b91000c1c8052070380006c08000ef06f888801221f504003c27d2cc000208000c508c2588028080017b01141880720807a050002ac8008080085d05b24c80284e383400241844dc00ae202c500002080023b388bac804c08002c51bb2148054080415904827c808c08045f700339480580805f330060e480206fdd8c0046164e080068080357d01199880f62e7404004c0560f4000c443c0401e608005fb00ad4080e00803bd100070081060801ead00354c810a08008830186a080540847ef70000588498,
  0x8000950800469018e29001a08007e11cdf9c8010082d6d7000294803c080107906453c81222505f802749e2830000c0800277066cd8808a08019ed00b37c81468d35680148081293b0001088096089e77100002481d6080100303ff50808808000e30344a0803c08004bd05ca788072080c24b0013bc80385d123400e20800e710080d0800e0802ff900370c800608053f3007b688004b17c20001a0801f7b02eebc803a0e209800140823783000250800609a6f40024080c8db000e6c802e080069d04e660807a15fc4c004629976000b00800191229000802808828b300003081583e630000c4080015dc910c8809608011ab01d5d48176080071f00dfa08012080e0350001cc8078a487ec00a86db9a400704aeb2400080800a7b0870f48022099350d00001880481202b803da08000e5517cdc812416bc24006c080024b1005cc800e08018eb1bca4880362eb0a4001653d2700008836b600052,
  0x804a6b00913c80c00805435002194807688ca70008608000a32e012c80ae080004908001397b83f90186080034700ce5c801803d29401d408016d300314c81fe321bf8028c08032c900969080260808c3b0003ac801e10f4c80034080010f45d980806608036ad06ab548072b75f10000e080153d04e52c800a5b21e00012080819d00e93480260aa3f00016080055719dd5480bcc908cc00102d156c007808006b9090f0c801e2f25c0003c0800335004ba880561ee20400040805d0b000b1c8090039c54011c18164c01060bd93000a40210f801ba08007732a0d8c801e082f90b00007880080803215005ba88036081909f0008bc829a08009f509b6088172415134009208043b5003b00800608022b710b1fc807208000d301f430804e05c1ec00e40803259000974804008e34c500006c801a08037ab0011f880040394b0001863384000023fdacc000a080003d19edf88030,
  0x8050290022c880aabdcc7401126af350003e08011a70017d48018080ada1000ac48006080001338f978805e08003fd0358bc805a14cda800086d99180046080328d0337ec801e57bf10000c080026b117c4880560803a1f000d0c80940802e19062a24808c029354001e351a900006022a5c0010088325d0000b4805a0883b006ea0805da30178a481860800e0900a5f080260801f0f05b334802e181728005609c10ff0000148030080317f00064480160800161017250804e080607300c00c803805888c004c0801499076584808a6c98580032025bec008808013d901a5bc8008080c395000214801246e65000160820a4d0002048014321aac004e0c9680001e0803899000c948126084b29f0000388046080016f0716348012b707f8004808004b1076f38800e0469dc002a085f4a3000208805a4395040012080412102e370803614acc400ba08002570e8610802a,
  0x8025d9052468801ca4fdc000066c60fc007e05b06801a6085c1d10000a480a208123df00090880460fa83c005a08070bb000c18802408005bf116ca08198c33d5000500801169019f90800a0801b73000aa48036083646d0003308002023ef400240802b3d03c1f4803c0809b7700995c8136080008b0a9560826c080118d22cbf88198068ff800480870280052080284900d86c810e01a508000825a558001808005f300992880040804e1d019080805611531c007c0800d55656754801e0773a0009c08007cf01af28801408000250babc0812c9ec4c8007208129fb000efc8004080045507df7c802408100b10002048048080b4b50001a4811c08044bd00931480b4080092b00187c804003bd0c00660803f0d0037c880480800611418e18804e049d04005c051d0c00160a8c4805ea02e7a400b408024bb0015ec8082080279d0046f8800214738c0016160cc80048,
  0x800d8d0043ec800608018b901315880b4167130002c6a4b28002e080037109204c80ba080065301ef78812208fcf070000148414a3103c0018080095f003464807c01aebc005617a4280046021d14004a0802c2301ae58800a084b6710000548048dc2c84008a252cf0013808005810180008030080058f00b2e080422112b40018c0d1c40048040194008c08041e7009b0c801808001c908003a903b8c5000c0801d7500346c802899e904001204195800c20b0b9c00280805a1f0017c4801208000a3080028d14889100020804783001dd480e808001670540cc800804ebfc008408058a300542c80060329d8007c080018d0800223025e61010a0800d3d00445c80dc0800c5b03f96c812c0800067080010d26837502ba091c9d100003881140803469001a20802403e1e80096088146d00008c80220800d8517f6e8809e08006bb9772e4805a16c528002a080a7d70002748064190df4004e0e89800044,
  0x1d6200002a03845c0042089400f00002881120800151080031301689d00a80800a215df7d4806c09efac004a0808207011608801c12933000060800ceb004104805c0da084000a6d6cf800660800083c57c8480260805d55001720831840a1b0017a0350840064080047f00344480780801d6311a4a480d21b396000540801b37003a688018080a099001a28805001ea88014a1e3bb400340811cb3000564801e08007450779708044080173301db488034080008302d00081040802065003c28803a085b78d000174803c05f1fc005a08001df080023300862900786f9048005c080007f032b90800c6cf308003a19f2e400a408048cd0262248280080078da8c05480427a6fe8000c080f29300054082d0c0cc60003ca51d58009e83fdc40054080132700d334801c080012503b9dc8026343b40005481e3380012072b6c01ec626c8c004e080008904a080802e,
  0x8005a71a6da080580800bb917ebf080420801c27001ac4806008011a1355a34809008086c500663c802402c40c002c3bb624001e3851f000c408000d3024798809e1e4d9c01cc0801d1b108a2c8212080059f002d70822214a46c00d00800c9d02490c800c09c36f700000c822408d4c5d00001c801c080068300882c806660b7480014,
]

theorem S0 : RSFrame.seg 52065134000000 52065134998004 0x410400000110500114000155140000415450015451115514441441551005451455515451545455450415550410401455451551054551451450450551555450415555555555555554451555551451515555555551545554551551551555155455554551555555541455555551555555555555455555455555551550555455551515555555455554455555554555555555145555555555551455155555555411555515551555555455554555555554555555515555551555451555555455455550551555555454555451555555555555555555515555551555455455555555555551555555555455554555454555555555451555555455555555554555555555551554555555555555555554555555555155555551555555455555455555555555555555555555555555555455555555555555555551555555555555555555555555555511555555545555555555555455555555515555555555455555555455555555555555555555555555555455455555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065133991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52065134000000 52065135000000 52065134998004 0x410400000110500114000155140000415450015451115514441441551005451455515451545455450415550410401455451551054551451450450551555450415555555555555554451555551451515555555551545554551551551555155455554551555555541455555551555555555555455555455555551550555455551515555555455554455555554555555555145555555555551455155555555411555515551555555455554555555554555555515555551555451555555455455550551555555454555451555555555555555555515555551555455455555555555551555555555455554555454555555555451555555455555555554555555555551554555555555555555554555555555155555551555555455555455555555555555555555555555555555455555555555555555551555555555555555555555555555511555555545555555555555455555555515555555555455555555455555555555555555555555555555455455555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065134 * 1000000 ≤ n → n < 52065135 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065134000000 52065133991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065134 <= b) (hhi : b < 52065135) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065134 52065135 RSData.cov b hb hlo hhi
