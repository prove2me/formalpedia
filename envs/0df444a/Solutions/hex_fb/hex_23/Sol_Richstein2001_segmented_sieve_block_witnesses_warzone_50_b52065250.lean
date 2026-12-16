-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065250
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:53.926604+00:00
-- url     : https://prove2.me/submissions/c3af3355-0221-46cd-a85d-48aa24f02e4c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065250. Every even n in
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
  0x18e27c00b402342c004611143800d82e8828001e080058100383480065c8d7000c008001c908005cf009ed1001e0800e7502c88c805608028bb000838803408002c50d4760807a080a88f00761c802a0807057012998801c080028d012ba0803c080018d009e28800c0801fd30102f0801e180000728fc7480300827d7f00042c806c0c5904004e08005bf0543c080066bd11400865bbe080048394b080036201724004e072490004c09307805ac53c8200336080022d05f07c802a1a89e0001a20fd64003c098199d000014803006c92c00400803fe9001104805c6dbb5c002e0800b9980dcc080500820fdb0000a080160800b3f2d6d5c800c08006830032c4800829d4e400060b78c0001e618b6c002801d49c0002080058f00a550803408efdb5000018801a02eaec003616bce8000c149f30001e05b2ec003a01bba01634,
  0x801993000d3c801e0c0520003c080035f4dfc1883f00800e750010b882140e2da0000808001eb67fbb08034080069d0041588024080124101b720801446532800064f7ddc00640806ccb00275480360c0078001817c3b800240804ed7001b00801408002f508003b3011bd900040d33500020103c3000ae039a9c008e08118a3000348802c08002ab0307c0818608293a500013481960800b5100e8f8828a0800b6f001fcc80cc0800c5f874474811402c68c00460fe448006213a7ac00c404913400fe0803ec300cfe08118080df99007110800c080031d7e961880022521240028080063d03471c80080800649da54bc80160799980020193448001c8b15b0002a67275c00180805ca700746480547ffb540060c75bac0002080474d02d32080ac08338b9000198808c2bc6d002580800dd300b980837208024af000fa4805e01d3a000544f2b8800ce,
  0x61269001020807b2b007d6484d6080074f00236080469d81ec00360800f4f0015788032084844004c0800e5d0dde44802c0800347080037700edf5001e08020ed0008188012126934002a036520001621f39c0012080020b0a143080980810f1b00196081fc0801727030ca880960802d71003234801a08000a708000e9109b2900240825877000080807c099e977000018800e08003fb2570bc800608216170007a080040800aed003bb88014080045500335080300800593017890812a0c0aec006608000d308001390c9db10032108b8c0072080098520f0c8832e0801ead00888c816e080079f017d30811408ca78004e01e9cc0002808b080022080022db4b19c801a0800bcb017110801e08188b9000974803008000ef01a2e4808e0801a3f00133883fc100000b0800053d61641000e800c6c00065082c8000426cc7000128a17ac00127e6af8000219c5dc001e0805a95005d388046081d9450009548026067390002a,
  0x8002957c560c80120802b990009d880c208024df035f3c801203e36000605a20e000de080006d08001eb0f9e0d003603e518001238c144017a384fa0003a08001df30c3cc81460800e5d002020801c0cc01800840803a2b001620805416d238003c0825cb70000c08072080025100b2bc80920809343000d88815631865c00180296cc00e4085b4110001ac85a086906c00347f647c002c34b4f4003c080f2b10003f480040802db500069c802a08005d54578c0800808006cd127c70801c0801367078ca88066559f5c00240dc554003e5afc58013010b0d801dc097130003606b41c00820801b4f0052208018080156b005a30802421c2b8002408019c700906080506e8e800048029e30030408007bb00328880b430c180001225d2ec001e083b6ed000060803808034bb0008b0802a0800eef0d613c806c080024b01a09c802a08000650b86f08070,
  0x801efd1699388042081a57f0000e480445c2e140058081d1fb000ec48044042adc001008099cb00024c807208001b103b220801a080062b51869c803002e8ac00063b73400016080654b013c2c800e069bf80030037e580010055458004a080319100670488be08025070041c8804608004d5026994800c08000710b3d54800c096a6db00000c80d2020bc8004e08004b10312fc801a0805c4b0026f8801802fc18000c081d37d000110800403a2d8000c1012b0004a0801343021e0c806c0800a9900f97c80a608044a5000588800631380c002c1b833c00540809c2300029c806a0806efb0008888114347490002c725a68002a080a46900017c804602497800c8080030500764880be080004708002570b9d0d006c08008510028bc812c080060d187e548126084452700021083000803b21060270828e4b54b4001808015490017dc800208000350a7f808078b23bd000122c557c0040,
  0x8567cb000040804e085f2370000dc804659ddc800026866fc000c310f64005408756ad000094801e03a808000408002b302505081020801a21008afc805c4b59140208093bf0100000c80080800dc903c4248022081091b0005d080780812f05002a00801a08345e3000154800425c02c003c0803e0901a5d480360589e000aa086c5cb00007c806a0800083080016f1555f90062351e44010002481c00140612d4000601db400010142260026030ede000420802947002e84825e0805b1f0029e080220efe4400740801915226e4c80700803d79028734802646fc58003408072e300cae0803e162e2c0172080037332358081a008007cf003ac0804e080072706e87c808803b3c40006042d38004e08018f500278480ae080244d122610807a0800d81001e7c804e08028df068500803432302800362dc1bc0002080079d002378801802d5180196080016100c60c8012,
  0x803bff00ea7880e408007370089d0800c0800dc9001578800c08053b90027c0800e080ba5f000b1480b8282eac003008003fb043314804416d82400040800047195bac807a1b7d500078081645d001a6080420fa604003609841d100001080600806a9300d07080520806dcd0006e480020802173105818801808072fd0006888006080047f9b3ac480181a677c000a09d502d000018808c4682300010080107b001a1080740802e03003688802809ba78000e080037309d934803a08650800386db17800f60589cc02ec080028301256481340803ff1055fdc80ac0813a2d000f54821c01b9fc002a08b8ff70000a880120c65040014080037101030480a2080115f332ab8804c080066502a4e0807a041b1c007608000d305e380801e8b932c011610e968002e0805bd50072cc800806a81400420800977004e5880780838893000188805a082b591000c7c80aed4c318038e08000ad080018d2f1e0500e6,
  0x236c7c015066fe6400c6c4ef900116080006d0641a4801c0805b8700e8d4800e68d010004608028130051e480140802309001c94802e08066cd0017a0808c08192110006c880044ec480000c0806f65004b48801a389974000c080036d0069bc801e0801e070035608030274480002a0806bbf00358c800a0800955014ef880440801f3904b55080ae08005990800607005205013c11f9f4002c0801ef702b0b481781c7fdc0194c3059c016c702474019e0a2948000608005e71d0f1c802c01af0c0028080780700327c805a08003a98337f0824e08e9b400d00804fd902277c80360804cf101f1b88008084564d0000e8800608013f31f4594802e02d6f00026080e3770009a4802a221c900060080872f00023080340224880048080184d004428802c0a090000a008002812322c080ae08029e901bb94810a0800f47002b90800c08001391cb6c88078198d18035208009ef06d68c8336,
  0x8004c7459ed480580800ac100306c80aa08002590191c8800a080665b00024c80481abb54004a080a3d5000340805a01e494000c08000b39bd494800a08007e1006ea0804a8f1ba4000601aa40003c080214101d3f88018068eb8001e052b040036080016702723080880823b490001208012081b49d001614804208000c101414880d2079d1c0002045970003008056890010d08024051b7802440800097080009d01ec6101e808002090080b080de89c0b402700a321c012607dc980094080010708001670438010098094e36f000010802a089f0fd00002c8060080018508003f501aa05002830a494002a08002cf06bdd8800608029bf006c6c800c0801c5511b4948026074ca80052080058106aa04805408001b7028944801818e6dc00682fc1a4001006009c00500a75540022089e5b5000018804408003970078508076066f3c000c02bb2402100800107022ecc81c408248d500035c8364,
  0x1e79c00040ac4dc002c5fefac002a04aa58000609c964003c0802acd002b34805a087d68f00005080040800287104ce8804a048974000419ea2c00060800277005e208018700290002012bd500120080107342bf5082fe5108640240081385f00267c80420802e8505fcd080087476a0008408de07d00002881ba0803db500129c819a0b7fb0000a080405d00405c804e080061f022740806808021c707c3f080420801d95000b548064060054005003767c0004080e1cb0006b48054080ac570001ec800c080933d00021c800808237f70008bc801e080018508005bf00e051000c080060d02f64880781ab19800841c03600058080032b007cb0803c0800425035b3881741694100002080473500f2b4807208060230009f88016080015d312cfc800e087c9f9000020804e080b3270082e480e208009050ca5c0802a0818b9f0013ec862a0800d8704fd28800ec19e1c008a08001910b9bb88036,
  0x5e3ea80072110f3400140c6e6ad00000480120824dc3000118801e0808a490003ac803407b2ac0044080124708861c808e080009d0a4520803c08d828001e0804f0700219c801a0807e670009988018047d08002e09f395b00000c800c08004eb0053ac80660d378801b80801a6b01f16881841fee10000c08058df012978805a080429d004ecc81fe080028102ec0882ba08020890024a4805801c62c000c080008b40d6ac8008080491f009554805a9bf2b80024042ec000240869629000028804804886800460800287011fac801a0800a67a452e880a008121b1004818802c0ebd300052d4d41400b009ba85b00001480220800269304ea8802c08016e5001150802e09bbd4004a0800959518000831c0b03b8001894f4b800e601f09c000c1d171c00e8080377f02f52c807894d1b400fc03093c004e0844d0b0002a0801201b24c049a3cc2980006,
  0x4841c00527a0f580066080038b16d484801e080058f028440805cb0dd18001808047710488f8806a0ebdf4002402592c002a17b66800081655f8006c08019fd01e08080f608027c10065e4811401bb0c004e080510d00031081c60800dd5058e9c80ba08065a500a890803ebae8fc00400208d4004208008290098d0819e08008dd1208648438080849100117c801808002bd0182ac801a0800161080024103d841000a0809da5006e4c80300caac40030289074005a0801dc5004a88800808000e508001b10153c900061168fc001202a818000c9877a000368885fc00b840656c008a2c41b00008086d20002a0803ebf01b5e4804808000a303722c800a0487c80044080001d08001150e70e100e408196b10001a8809c08013ed162b20815408004c105245880321b87f40042080013d01879081d40a0d24100000884480843871000048815804cd78000c08000c108001f7042591001c,
  0x1e3ae000c6080019905385c801e4cdb080060080fe410010088020080277302415880c00800355008d98800608628510000d480060800bcb02020080900f21a0001e081943b0001fc802e0802d7100b77883d4080044f004760842401d5980134020290001203f91c003692d760006402d5b8000e4a4514000c0db394005a080014b00b6308046717fb400200805d6d0006748006080170f001fd8803c080130d2d11608016080043f00558c806e3ced0800280800337080047f0072d90066080010d185094800608002930063f0803c0819cb10001f8803c0819c810000c08002080169f00b6bc802a080cb710001488012037ab4001e0800ddb079b5880b40b1ee001660a35b4100000c81e20c409001060801127009324802408804d900005480680d3abc00ba05e468001e0b52a4000602dcb0033a03d3ec00ae087bc3100006080d203a1f400324946c80036,
  0x85d7570000f4802206160800240800cb974caf0803c080469d0037f880cc0232e000a2080187d09054c80080831d6f0001c4800c080079d00283c80542b8e54000a12127800ae080164500597c821c07404c002004f0c40012080109d438bc080220800dbd01ec9c8014080094d004bd4803c0800e2f003ab48070080ac63005bec802c080199300343480340805cd7003ffc809803d24400ba08018e5078d58801618458400e4080c9110027b4800e10b928001208ba8e300006480162e82e8011608030fd01ea3c80220801fff00f198817c87a9d0005a0801edd0ba16480ae08050b7000f40803c08085b7003938847a6a08f400dc080064d002e448036085c62100009080cc4e01f800146f1cd0008208013690012e4802408013d91b603c802003ae440082080013d0126608054370998004208000b3080019131f7f5001225e57000145a731800240800083038020801c81f7f80084,
  0x88bbcc002e03b988004208002098915ac804e0809cd90007c88098080260b017f9880040800095019e00803c3cdf0800540805aef001e608018034b90008a5a0d5c0018080059300e01c80800802ed300a36c802e080147108415083da080013904caec808208000bf045cd880a418fd7000660802f75002224805403f544000a0800a8101819880080b2b6800820802c2f01f9ec80bc08009ef26dfa480900800f5b03d56481660800b5d1d451080aa03d2ec016002994c001a50f61800280802975094ae8806c08064a300192080322a4afc000a0805441002178802a080052f07740c805a0800083038d60802a08002511158e480a8080364d002f1c8110080088301ac54801ec260600046309ccc0092080366b02467081560801b8306b5e4801e081f3fd000578816008039a70008b88488309e38000c02bae0002216fcbc00061083f0000e080253d00097c802a0804d8d0006e08072,
  0x8005fb007a14803a080001108000b52a2f4100060818f9500084c806058284c003608048b90008588048080e2bb001e78800c4588e0001202268c00360e85900044083c8510001588064080042d08007f70046810048082a74900081080240800f312d5c58803608008519be79481e808002c5006674823a0800f5900a538801608067cd000a2c8030a4f1e4005c0808f1501054c809a080018d08001cd00f18100725789dc002008002a10800665005b25000a08000b50e79a88018113b0800320800c6d0122bc82260800e21067698801e14cf7c001a04d7b80022080038f00462c802a10bc60002a0320c400080804b0d01b134800a080084100e08880146214c000823435b4000c0317c400743393ec00b408869650000f4803408005cf00459c802008000fb025dec811a01e9e8024a9562440012c98640000e111acc001208031ed00c58083b408002ab023f388052080129704617c823c080914f007eac8024,
  0x850c450000fc80927d66b001a80801d4104d2808002d7692400600801b73041b7c809a0801b550051a880180c439800245b19d000362bb684000202aee0005808004270844b0800c0800dbd0057a880960800f6b00756c8080103c2400a608000d3096ea083aa0ef4bc004801cec400280248f400440800a3d0f895c806608000b597e68883a0081443500013881d4100000d303f9080140786b8000428cec00014080080f02d24880100828e2f0009d8802a08008f900a1c480420810b550019e08066080022300f474805408013bb000e1c806c082fd430007148050083212f0000a480060800d2b233998803c080319103b7d0802a02c1dc00dc04d79c019805757c01f4a5c35c001602e4a000e6080052965642c80c008002ef01e914806008001e77976bc81501cbf3402047c9d54018631682000040800713002ec8800e232e7400160800509071f70800e,
  0x5092c00ee024a98005a080028308002cf00a0a5009c24492c003847591c004c13fa4c005ca5496400100b505c000c08000bf06defc81ce06f768008420e7d0000808096310073c080c6d88f740034081b6970000848026022d80005208004a90817148110b3a71c010e3dfa60003a210654007a0a87e801f028615802f0028c1800280a97880006109a9400320262a80010084067b0001f8801a067ad4004008010b10ff39c801a0800eb75531b0800a08005f3390b34803e107fe000303749c0001e3bc5040082080028303f4808030080336b06b8e0812e08000a7118a3c829e0270d800981e3118010008008f5003cd880140802333014ad08010043470005a0801337002964806207e2c801ce08250b10010fc803008024fb0045bc80fc080448f0452d4800a0db4b0003c080159b190d588012,
  0x27f490001210279c0012411ba800ac0cf570005a08128bf0017948008080394d0009c480ea0a03880006080b26900134c810208003c700cb7880d24997a4002223b200004e08001cf6c73d4802a040a70001e05f03400300800d2d31b21c80260811fd100491880160800ac1aca544802a080c8030004c8806c07daf0001812f4e00042080103918b1cc84d05adf9c001c08002e30057e4803e0f9b980114595960004c0800fa316402880b4088df11000120808008000e501f7e0801c0800fbb02cad8802a41847c00b010d26c006408011ef21a31480024774a8003a080b5a300015c80c0081a7400ea5341e000ae080b65900096c803204e6e00010080011b04a7c08038080008346325080540838b430001888198094f7803e44e6e50001e081f5e300011c800a1b52e0000c0808333005f28802c08003fb028450801005b1d0000e,
  0x77ee800180800151059d98805e0822543000cfc802a086ed49000078805c1894a00042722fec002e080017524fe4081440800c2f02f688814a1bdd04001a08080e700029080420d8bbc000c0800d8b4eebc4801c0800287c6f69c808c08000610b6c74806608011fb2e47388214745f500450080254b012f30800208010fd0014b4809a0803f65001e488080aba7c8004e099df400280803469002b5c808025c1d4001603fde00014080037704e188804808017d5107948803a084fb9500038480c2091b7000040800c4107daa88056080042d0507ec801cadfe7400300a0b5400140e223400c00800b1107c4548006061ff0000c080021d028348803687d184010838bdfc0004042a44001e2c97d80044236db0001e091221900001480160806b0f007c0880b40800047055ec0801e0807f4b00a11c84a6080019130f8c8800608049ab002dc480182bc18c0066,
  0xfa63800260811c17001334807608ccd000b60bd90400300800bc32e6a6c801e44d65801020add44039c089db8b00007c82e208014b7009e98808211001c00320800e6b004c40801c08be12d000018800e08040b1011104801c0810e07001fa4808c0800a211beedc803aae8cb80002139e44001e08004554946488034126a80003c0216a802123e989400163469680012080a651001014800c20fcdc0030084cb73000144800854b294004e06fc50000a080275f061944807808021b504c7048038a6475c006a1800005100002546e0d900140800133080089f01040100e408001eb02ce2880540801655050b10808208047cb0006b48006080103d01ea80800203e38c0028445764000208da48002e0798b40054080038b080041901599d010a04f49000fa0800aed005cdc834e021180001801fcb0000c080580f0037c8801408005bf002ad08012342e2c002a,
  0x9fd9e7000008805808017e100460880380806d610055588016080181d03e6ac800c080055d36d3ec801a0807105001340800608004a3061e1c807e524e28005808001a509598885d60a24bc0098080146b00202c804608021f511d66080360a1d0c0032080143300ccd08040085d10001a01e934002403e6e4000608011ab007eb8807c1bfa5000260801475022b9480e20800b9b114fc0800cb5ebb800025d2464001c0308f40110080336b005cb4804e083e87900019080120802735001c04801e08018c1007a90808e215fac00200804031002adc81c008000a3b1a1ac835603ff28024408013af0015c080c6a2a254001e0ffeb8006e0801319001de48042922f88003601c52c002e4504500020072010000a080058104b834803608001a3c33d508006a2a0bc008a08013bb2124f0803e0803a1f000424803ac28200007405051800ea0800eb7007354802e,
  0x80647500fd3c80d6369f780050080017b00fad880be044d84008c02d9dc00466ab5b801a610d5e4002e0801c8d0e6550805c080029500b2b880101d86680002914a74004001bbc4004e02191804266d8804012805d2140054081d9ab0000a4800a056280000e14c114002a080253d01be908054041818002e0885bf700003c800e06c5f0009408010390059e880e4080943f004b0080f00800095228c60812e0c94fc001c0808d0b0004ec81b05fa5c4003e081058300071080421e9c2c0052137328001a0d2d94000603d058009608006a3183fac820e0800fad016800823c023e18010608000ef080041900f1d5001856019c00140802fc3003f1480043ad094011608012230027b0800c01c2b80010080274d000678804808002092a1548806e0800161019d8480180803c17052f7c8132aad6380226081066d00567c804a,
  0x80529d005e1480263643a8001e1e3d6c001c08022a3001af4805a080e34d004ce0801e08023f300f6cc801e080059310fba8806c08016d300a2f0800e080d91b00782c84b6cae4b800fc08022ed000cd08250185df00008080024badb420802a0801b6b075554801c080058f0729fc800205ea50008423a71800284bed48003c1455c0000608008ad0299dc801e588798006803d598004208080db00026c803a080e203002f7080420803e87014fac81760bb84000060800fad1bf6bc8058a2a1dc001408015970053ec801c08053ab005fdc80201d362400a25373a0003a0809095004b6c80ba04a7a8002a081df1b001a7c80a2a89de0001e08001c900d70480c608003e5bc392881fe41c3dc016205f778001208180130000fc801a0831e0d0007c0800c087118007203b17c00fa08036b901017080860800071072554807c026334001a0235e8005a,
  0x800e09001d38808208002f942cb4c801405c7ec001627525000060825039000174805c01d524006c3af604025804b1b401c225f7c0000c08001f700d0e880340483c0004e080a5f7000a8c800808003050086b480107654d400360801cf300fc78807208001d304c25480bc2c4e6c00701d2c44002608001cd315880800408000e3213588801208094630003e4806208001e74e6970806c0836c2b0000688036577dd400420811489003f38802e098987d00000c80ae067f5001880800125545600821c030c2800b2080062300d8e4804208003fb0319e080aa078e2c003a02d28800c8462d8800b225eedc006c0f3a440122080378d00549880600616d8001c0801813001290801a0b59ac002808125c900039c8018080044901218c804e080cd5b0003c080020818c9700079c802a08082f100149880fa080052f00a05c80a401c1a4000a089a180042,
  0x800fd90cd56c800e02b72000100804fd9006fc080542676a8001408032f904b2f08024181fe8001e08b49bb00001c811e9ddcd0000c0817f210004f88044835bd0002a0a2f5c003402d1bc010a08006f103e6c0800c9e7db8003004733800cc080edc5003f108064080016f038fe8805602bda4013865ca8c017809407a100000c80fe18a1e000840a844801660805fe701fca48042020718001a080109d03c8a4802e7c5fd8001211975400320c0f700022080ea402d00a37ac00560252200060081cbcd001ca080720826a2300016c801e08004fd1c0d008066081f9f90001f4814e0801d09021f7880060801a6b05e1648368080011b013e6480340800a93025254801802ccac007a080017500dbb0808a21a954000628147000360ab47c004c2d7a04000e08001c909131080100c1ef000321854ec0042,
  0x800095080024102a7e1008c08413e10000388034080092f01ce608018080438d000ed080060639e4001208003f1187d40804418896800dc08000a701608080120223a4006801991c000c0805ae500736c807e869e58021008435470003b884c8ace1e8029a080011906614c8048180de4001641cef8002049ff1800220813199003c24800c08003b903f26480020800d1f015a2880520800607943ac48060082dde50000b480028c4770001c1026d800260801c45001c54802a08002590269f8803c332480001c256e7800240acb000024045b2800124190dc003808003cb7dd844802e0825c4300034880721f7fdc00240800151080028300b8ed008cae671c000a08006bb00267080120f25a4002408024f500066c827e0803be300074880e80802f290aacb8831408089d10079108058080007f030660805a08018550017ac80da08000c5080017f0744e900520802225011e2c80301aaef4027c,
  0x83ebc02540800239023f8c80cc08005b30214ac84a408010930065b480242bc69c00b88ce9ec00d208140d10000d8801e080015103912c80560c9ee00070080033b2a60c080507efc20004608b9d4000e080050b07df38804e08c879700002c804c028854001a04271000100825f00008080f4550003a0802208009fd003dbc800c09eacc0072118c2000720a2c540014080329f00049480120803001002350801cbe74a8005a090d5c00ea080081517fdf080200800577043db0804008038c901ec90800205396c007608001257222808006082a80b0005ac809c540f24000c4ad08400488a561c003c063384001a080046300408881cc08001a3078c3081b0b27fd0010a0802add01d92481f8035954001008001013dffd480380807b5f013ff480300332b4012c11516c003a0815e59000c308012080187f002964800c0802f570004ec802a,
  0x802a650235f8807e7863b40006076e30006808006070eae608114274598038208042e300063c8038080207d036c34801801f084002208013190a4fd08008080016f1e2800803008055c90017e0800484742800327ac5e4001e080432500885880120800b030603ec803004ba54002205ffd0001a08001b703afc4800a120198001e893b5c002a048cd8003c081d8130001e08054b588b8013408019a90089f080fa08018f50070d48002081fb9100119885d6080002b08000ad7228ad023e02bb9000260805aa100049c801e09a9e8004002a768003806d1c8000c08001b1071360800c08013f9003ff880100833133000708800253449c00160892e9f0000a8803c08b8c00080080397d014540802e082022b00071480020800b1501bda080400800de5003ba0801883ccd0000201ba9400160811ec90021008066080394d03d6ec80606b153400b42ac27c0090,
  0x80080f18a6048048080671300094c806408011fb000d5c802a0803ba70004f880260810133005974802208015c103637880060802fc300990c8018083620b00018c807e0467d000d2033edc00140c92840022080d235000c008026019b94003a02db40000c08014750a6668803c623070000609777c00c0080008b08000e903ba25006e3d0748005210e444023a08003ad01ecf080ba08ee9c000e7bf460015c082214d00011881d8080059360e5f881560800107080044301fa1d01b62252a00032340bbc001c080009708001a32457fd001401dbdc0018080144d00eabc801032600400021bc7e8006c08004bd011cb0801e08020e70115e48030b7dc0400f60b23e57000008800a12b064001a054e20003c08146cf0000c8800a080772d0009248458081a1310001ac801c5ac51c001e380000358ea3080360800f591ab1f4802c8a0284000a08076f10027a8805020652800a0,
  0xc58140008244ad40024080518f013874801e26ff18027608000b31d5f3480fa18cbb800300800c910039d8806008033f1019c388078080222b008c88805a07cc8c006023334c0044026e3401000815a4b0003e485360800e2f0597208006141994000c0801c5501115c801808003370c156480b20800a7f001cf880320800c11322b1480580963840026b989e8000a9b511c000c14a564003008005512a9ccc8068080161903f52c801039cb1c007a0807225005cf88046080001d232044807a0807e7d000548805a080015b0195ec804e08001af57cf88807010822800020a9d740004040674007a9a01c80028083385f00007880660854f6100005480c8072604079c080018d262dac804432f1ec00180800eb11fad2c805a572ab8004c08000591d30408002595394003642841000ba109e74001e08000ef046fa08048081669f0001d08006,
  0x801a7b006774801e08003fbce3a008006049a1c00424f575000b402d6780452080d4dd00143c80ea01f4300298080a60027202a91c001e08001cd01c540800aa666ec000e0820a890000d0803408001bb01c9088036142fd400301b28d4002608004a90d9b70800c02913800060a379c000a1066f800201c707800340833d0002a100254001a08000e902f468800a080033b9ccd2c803e0806703002ee8802e37b5dc004808005bf244b5481f2080150508a5b8810a080094d0030f48432380b700130080009d080010d119af100126041f400182013e4004e08001151b87008030c1a8e000320439cc001676365000a8022740006e08009ad0028b480ae07932800100803d03000528803208000bf06618480180802395002cb48022866df0001a08032cf0174a4805808001c10126e4801a09e6631000008800a0ce184000c,
  0xc534e8001801d9c800ae0d97bc00ac081979b00011483c8045a7c034608001150e332880500800c5b00be78806608014711a494480102080a4000608020c5022d1080080837d09000040806a20a8c4002a2c7a6800320802b6f009ed4807c0804d5100051c806c02802c000609ab480032265ff4004c080ba7d0005c4800e08034010007c08078080002b12e810801e0800fe900352c801605f988012208f87bb000064844a080120d0c1310802408181801da782aac00720800a57002db0804202df4c00182c5d74002a08013df0020d880280802795065898801e098e14004e0f6d80013e01f89c0002080007f080009d06cb0100286764d0000c0ae70800060801bf700bc34801212b1d8002a0800a7b05643c802a3173400020080a4ef006c808010081183d0005a0802a0856beb0000cc804e7d1db0009e06ae4c003c6b320c0040,
  0x8000e508006f1021765017a0800e3b00233884240802c3500810081280801da50d5010806004f970000a0837a210000b481b201e7b8001808823a5000158802803c94800145ba0b00022080588d01c3148002080032b6a3ac88004059b800036d5dd1c00129a7a9000b41d9a4800a40800a9f6a1d4080460c29940072110f70000208024d90434548108082064700011c81c821e06c00e40800ef9009d64832408014e701abcc82d6086b8df0000b08088039ea000064746cc00080b6524002208040f701da0080248968f8002008156610000c8800a0d45bc000c0800685011c04800627f0c0007e8cb56c00061e53e800ea101cf400060800d3f07ae6880120e2aac002c01f28c00300801ec500f08c8054081b81100020c80424d37d000220800013080017f5d0835003001eef4018808004a3685744802806551400185c6e5c001a,
  0x8015c508498c80060199e80058440da8002a08002e30194048554080010f02ed14832a0800c9d00600880060800c73001b14801c10000593e82848012d79c40004a09205e100001c80060befa000400800025080020926766100360b316c003208012cd0c8c5080220800d8132078480c608000b5210480801209dc9bf00000c80a22e9578001e08007c372e0348014bc1e0c005808012df00e3ac802c0800611869164803c08000df042064800c083b0990001348058080036d0f588c8188081826f0000a480a6080b9b70069f0832a02504400aa087c5250000c8800413a16000680802807011cf081c6080518900033c807a08005650aec10807e080063d2434fc8030948b0c000a080019100e22080c009f7e0003e04bf1c002a080195b0159b0809a08068630017c4800c08001610205bc80180800a6702d45c8032277010007c08007db00724880b608fd28f0000148034080064d01ad8480060800167037c68802a11f10c0104,
  0xc0b527000004805a080011b0205a08036029bfc00043f516c003c67e93c004e080eaad0007f8800208019ed00901c81ae080035b00b898807408009ef00283080040802b6d0006a880241a6880000c0800c735c1a98812608035e703f42c80560800a31010630802ab1fe140016035df0007408332e70000c8801c080059f2e755081260814d73000f0c8588038c7c007a0800083080062b028781000c01cac8002436d5e0000c02f78800a258c0e400482ae9bc001eacc228001008006a1297b88803e1127b4000a082065900103880620818c17000244802a4a0450000c08013490064188018080009d08005d10426e900220801327000e34801a1329d000102f1d50000e22942c004c0802b3103cb6480c208060df002278802a08017e103c60480a208115570005808006080024b007f2480465bd6e8008c11c4d0005a080038f10555c800c080241708d0f4800a3aabb0009e,
  0x8000131847a081b0d64b80018c3c424803240bc760000608006d90e292c80780823d770002c4800c0ae45c005c0f19040006d70d8800041d97c000200800035da3600801c0801e71006378802608005110b368c8012083582100035880060800755008b348012081ab4b000f888084080050900aa60803c031648005808002770d3998807e0e502c016a0cc7b800de0803b210006d4804208010a5037538804c5dd7100158080b2c700602080844f88c8005a1948e403de0819727000578808a6eff54002208001fd08002230462f1003e1f57c40012080078b0047508010083cd1300009080181c6e6000025db40400580a9434100000c805a0800df3007bd880421841dc000c4a84f4003017e85400c016e054002019460c040e3a32200004080030101f39880424caf04002a083537b0000c08060080047f03cc0080480801a4d0ed210800e,
  0x80622700dda0802a080096b01536c801e08004cf1599f08032080310300437c8006080033b0055a0801809230bf00001080183ca4c0019c0801a890d978880781ef078002a08000830280ec80aa6164b00006080102502089c8016080025f0bfbf8800e213fac009612b090001e0e26ac004c091285900003c800c0800a99002e5c801a08032630095308070080017f44fbb0801415d3a8005e081d4010001bc804e34881000501000043a0ab70800a0801087463bcc837a57f7580184100000b6273c080c022674002964cb5d401d208001251185f08002080b3ed0042bc800c021154004e0801c55000bd8804801e2680024105220000c08131e30034188064080015d022c80802a0800c6d008a248054032cc4000201d380002808000c53a02f080360806f0d000c0c8078080a2c500023481ee0827e6900030881c60a724400482f36dc000e08005290e4640803608046df00a1b4803a,
  0x801183001d38805408002bd163580805e0800f6b106e8480cc36d194003e083c3550006b08024176f38001202971400180801e3d00f16480100803c6500060c800c27b0640014147bd4002248e9d000360800517009b7c80e00800fa10095d4804e10db7800a2080074f9a357480702514cc0402a8318000de08005d103fccc80840818dc011c01ec7401924353a0003c0462f8009008007c9009db880180803a13007048801e08004b1024cdc8010080235900e6ac807e08006d900b7c0800c080467b002ad8808441ade000600ce5e000b6080019901166c800c101b540028080009d080051104d04d006219145804ce08069f7001294801204d2d800ac0801b590bcf108006080007f0970bc801ebdb2c8000626bf5c002c0d364c0046080e2cd000e5880b40800251150d5080060817ffb00144c80e608009ad005998803c0803a27064ac0807e21da2c0052,
  0x80f2b30008c4817c082e7a10005bc8096080151700455880540805491034720800a034524000e01ceb0000601d7d4000408574f30000e4803008000c7024c8480540803d3700267c800608008f90023288036081fed10016ec802c0802bf300061c8036080ed5b0008c880d00815d9d0009d8819409d19000c40800139044ef882340801567005ee080ea49d55c0084081ade30000b482c6080021d11f738825062fe3800305b4d48000208092990004048006584408001608aaa7900003c801e08000a706aa4080208f878000100b62e0002a080018521bd6c800e0ff1300012218dbc004c08001eb016104800e0b4f303000008808a0801e0100132480225208c0001801c710003c08002d7059a78803e17398c005a139e08066003e8b8004661a73c002a05662800060802c1702a7ec804e0819d5900042080ba0453cc00240800bcf013704805a08173f30000f08104,
  0x80a40f000b4880762a9f540002028da8001e0800eb900262c802e0800fbb233d0080180800049080006d031771000c1ad438002c080055115a3a0803455e85800780800925004e4880303b0e68002401f9e000501c6ac0007e0d099400d20803bd70030208004067d28007809481db000018800608017bf09ca2c8054080edf700159c804408030590013fc81320254f801a8108f78005a01e45c0500135bd400160581e800da08010a505d5e480240801951055c3c801658f6b0003242f7fc003ab8141800384fe538000a0803a6d038274801402176c002208009890063488024080390100cde0800608016cf0014dc8002155cb00010080008b0210f0807a084d0e10002e480e80800ab501c224804808214e1000264803c08814f9000084834e089730f000078804a085f9c30001648150083d3cd00010481660800097080020b0538c900020806b9f01cd5480c00b320c00ac,
  0x853f7d00010880f00800af300e6b8802acfe5ec0150081e4f9000b04801203a05000688dae20001c08002d70d49b8804a0871c4003c0d5bcc01b6090e50003c0801d7b0a44388564080013d0fa3d080a8080001308003353fc82100ae09d90c00100808da700666c801227cb400050080f863000d6080340824db1000438801e0e7c0c00300806bbf006bc48042152f58001a0803c1f0023b4804e4ca498004008005cf1ef6488024080184d001500803e08222550001f48034097869700000c8098080d9910008a4802e0800ce532feb080480d1a00008485de98009c0800cb5060cc080308c022000a208011590025bc800c4b82bc002a0727b00012080f03500267c800208003552961c8806c080453100689080b208028c002a03ea48003008b56f9000078801201e024049409a38d900001482e20800493008888807e064a8400cc0372a4002a08000b307e4a0800c,
  0x80028d1d7474807e080002f2f5878803c080023b51c390821e1607bc00fa08001df01470080200807b370182c082e838f7b001086cca6000c60a0e0e7000014800c0c78c40082080815f001128800c08000b30800167017821001e02906401e608020b90d720880260801cb71175fc800408007c900858c800608002dd08de88800c080012524d560801e1d6514002602fb88009a0c294c00080806221006fa480722d9190003a0808d850016a480a8080b82d0001a4800c234714001a0324a0000a01d10c00360800b293e41e081020da124011c08015f700d75c833c080037310d20c826a08559800b4081d7a3000730805e056a9c0030053c7c0026665af8003a08105bb0026948018d36c2c0006081861f000138800c14b2c000127be2bc00320807295006cb8804c080006d7d8320806808084130106708010080071f01afd08026080b9990046048066756d480058,
  0x80385301355884e608026dd001fc480a201cbf8004c08006cd1d33a0800271029c006a0800c7704c8488054183f600006186c54003608015cd12f6a8803c0859e7300015080125cedc40044080b5bb0001648016080f227003b88801408004eb015950808a0800f0b487964805e080035b008220801e080aeb90054cc8006020a78000208017b300d7b4808a080144d01ed0080a2367e140004134484004a35ae20000a08034c900045c8018080018501cd94806029d5f40084080024102e46481c40801f4b00414481241cd4e4022a08006bb013bd08304080038f0044e8802008022a3004fb880480800f17006a48800a080a3ff000a5c80740805cd100053c803408001fd02af54804251cc90010a082707f0008448040080034700a05c80b001c7fc000a08078e5000558800eb67d0c001029bc2c004e224e500006d6e6cc01102c842c001c6326f4001a1247c8000a,
  0xa09050007808093b5002be0801408d398001202e8bc00305f2c4c000a08006a3018ba0801e1de14c0104090078700001480661a64d0010008000a707f6b080b008033790712d080a602367c005408066610160d4801e08020a110a700804a1c3ea400ca0829e27000168806c1746000024080009d0c289880140802ce10004f080300805293000bb0810c080016735aa98812c08040eb0047408242080010100eb0480cc04f6fc00a808068e10010548016080023307e64880300800d8b0012488086554b0400600805035000ba4830a2e20d8001808041b7000c78801e080199900d554801e08022090009c080d4042f2800780270f8007616fd7c001a0251d800c4081594d000900800e03928c0016164bf8002c0800b2d004360802846a01000c6c0aac4002a080314b002370808a046cd4001208023ef009b28802c0806b230036a08042080003505440c826a,
  0x8006f102661c801a2624200022084638d00009c802adb27d8004a080698900034480160541c806540800f07024ea0826a0800e8f31aea48042043d580024080194903e940805008000c708000e509cd61003c080d157003958808408036d104f1608016550b0c009e0800b65003e78801e081c2e5000434802408561c00462f0ef8001a085117f00010c8036080188f02385880182724380016662f640042080025736f0d880021bd2a4000c0822c150003148064080202900fb1c801e0fde48004a082830d00046c80068b2728007e0805d17006464803c59f72c007c07602c01e808015c5016e648226080127300162080de29c2bc0042bf63a000542d6ac8003603c894006e389b7000060802f4b001a84808808016f7002b5c820c080092f1ca914c07e0803d0d00ed80802208006ad07a4fc8030080049d007e2481fa0825e410000b8804003c3780008a96ac80004,
  0x5f3ff4001408044ad024bd4828005d384003257d5e80010282c4800060800f4308535c804e11511000084625800016025ac400120803659004a10800cb974380060080040714d01880380801237008c38824c08006df006eb080fa08024af009594800c0f55440018081ca7100162c8054060eac006c080069d00f99c80020cab50000a08a07e7000054802001e22c002233cb2800fe083146500004c8012080004fae0088801e745c8400182f32c40046080dc3f001260809208ad5400520802287005d1880bc080023b00b4a0803a7132ec03306bb3ec037a08577090002c8812c08000fb08002950bd68100243293080048660c58006a08008c3004a1c802a08012c101c980803c08173570007f88014027e20003403be68001e048dd400620802e8502d0c8805808cf39500001881040800a7b354a40809c0809073011608801207be2c0028,
  0x80020b23cd208048080068507fb70805e900edc0008095011b00002c80480222d400240800ffb004d44806c0b0224002e5b1da800bc08003b908008510056c100664e8f14003a080e7cd004800829c0801f97001b58804808006b900a778832224c6840038080a355001e648022088bf9f0000c0802c080015d080041b00c4a9007008007ed002418805418a3e000e4089903d00001882be0805beb000d2c800e0828fb5000200800c080264b001f18801e08016d3001d2480041e5d54006c0e102400741b11d40042484fa000120800b470d1f54800a23ce080014085cb3300010080120221b400340700ec0014080538f01fafc804e080031d1a81f080040afe4800180800199012d08805608003df318554814808009250580bc81560802e010008d080140816d53000b08809a0a179c015e01b9e801b005d278020a129c1c00d80800259080030101b1c5006a080085d11fe80802408003a900e8f8802a,
  0x80112700b6e8803208e4e6900005c801e641a3800400ed078006c0eb500000208040bd040274807608001e73376b080140543080030080215f00af48806408004bd0324c080380800a7f0266308042080078b548a9480040801529006e7c80086d85cc00280807b01005b148066026448001a08000ef080035f01d25500840803a1f000e3c80160804d0f00075080080817ef90027e080162f37cc000608003470066a8804e02bf2c010a4e7a3800220840505000414815651ff1800120dadfc0636cd89d8004a08018f505408c800608008595546a8800c01ae0000221c671c00da0a369db00000880425330bc002a08006233bc5908012080090500a1e480061d0900004c080005955d4a88036080022d07610480263d5d70000608066cd00088c800c143fd40124080d1950001bc8006576288002a08004cf011cc4802c917b3c00060803865003e808022079c44000e,
  0x1f432800060800481374e5c800808476d10003f48016080004f04cb30802c01bf3800121c72fc002e08001a3009a08804a082aec0046a15128002a08001f712659480180418ec000e08046e501013880584ac388003e080cb170025ac821c080283f000b44828808004eb088c34800c91a16400be0809373000d508030027330000c0829b870000a8810e08000bf08000d30340d501340800ed501a11c80528ac75002060fa154000a08088eb003ed0800807b6200016080095910d5ec80f0085fefd00012c803c4156a400660ad0d0002008013eb0097d080542f64880004034320004ec450cc004a01c810001808046c700af40803c488918001010e7c8000609f81c005a086997f0000788066095ff4003e080091d04d4a0804008f8149000060804208018550017c481bc0800f472e41848024080398b003a2c823009370d7000034843e08000a34f4c008184,
  0x2e6c00012d9aa34003c06370c002a0807255000fb0804208334df000064800a080008b16762880441ad61000ae0802c5702a7dc80be08007cd00c2e882222d02c401800adc1c04ca0800061026800801e081069f0000ec8028441f84003e08008213270f8805a0a120c00120800a630043a0801e1f3384001002073c0032081ed030000e08042d50b74000a7474f8001403b42000521000013080002f2754b500c8624cac001e0800b5d0018d08034080ac93000d38802403c78000140802fdd008408802208002f9006444801a0aea60001e2bcba40198a5cf7c001802932c002417981c0010080187f02cebc80928bc01800a008054a9000ca880e4080195b0d4b50801e1ddf240230086c5c016c0809b950003e480ce04e22002328489c4002a08003a1012018815208f26c300001480180801acf000df48072889ab0004c,
  0x5cc2c0232344ef800cc0bd6900002a7e23400160800b7b82cec0802008002ab0077008006080a32b005f8c806c02da6c009a080295d007218827201ff94000c0cf56c001828681c0042080015d08c25880180800829017df8802208005db34392c809694cea800200803a0300ac58800c0805b49000d408016022f14005420586c012c0fb7e40032082d30000608fbac002815f3cc0006d11528005008052c3006248804604d10c006e0802eb1075940805a080019104bfdc80120bfd5800400808357005cb880300808b0900043884d6067abc01cc080112d3dd85c81a01efc7c000a0805411000ab08008080e1770009a080300806f8f000c8080d60944c4005a081260d002520803c01e6a80006080f2b9000294802079e16400280802275000a2c80420587b800c00801b590182b880440803bc300ae80801808083ed0003108048,
  0x634770001408025810070d880404db4b8001a3e2cb4005257b250001808005b3d8e580800601d40c00780800c7778981c802a024930002608bcdeb00001481741f860400105119bc0162179898001405305001e0090ad17000010804e0ff6f40016ab3018000c08007790058b080247ec5e8006808007c302a908800ab0bfec005a2883f000540801f0f003708810808c7a5d0000188066080393d03476483980835f9b00040480360800fb50e43d0801e08001e700924480f00800eef003efc80220802a8308a3308038262d80001602f364006203ea1000364674740010056b140006081489f0000d88026d004140060080057731d77c801e08079af007750803608000a75eb32c807008019790ac674801e0800133035aa880240800191080048b029d61001e080134905d804801e080325d002508804e08089b90006fc805c080610f0269bc80fa08100730050a0825a,
  0x5e05000f0845eb000320801c8b003af48072080160f05c588804e0649c400300800ae5010de4802a1be1580070080026906f3a8800c4020c000422e101c0008bd4ec40022080ec7b000be8802008173330016188012080058f02fefc80d04ca16c00c6080156b00e56882be6eb02c000853ec6c0006080063d0fdcc08012031b94002a080ed1f000d18809008002f91ea8f8816c1f1d90019a0801b830061dc826a0803e2f02b868803c080010f029810801e05cd64004e01d318001602c6640036aafb200024080033d09ffd88012082eff30000cc8014080c99d00230c800a34963800240f5e50003c036258000e0805d0b0013548010081a8c3000114804a02cf1800420800c5b002eac83c03e206400285bd064003808003b300eb64800a04be100048080047f005040805603236c0276080986b0029d882a00800223014168801c,
  0x832d84001008006ad09ff9c801e0800c2f4f5678802c080cfb30032308006043d3c00220801499001800801e081b4af0000cc803208051a301eca0801208002513092b480b2080024b08008410093a900800800971004f28800a0a7a5c500000c800e946e58002808032cb02a40880bc0800133103ba0808a0800fef009124802a3f5048002a0831ec100016c80100800b7b0cddc48072080187d00b4608062080033d029e3c805e080073706c720868008018f500d7e081a80800509007650800235bb4c001008c8c6b00003c803222bd4800280fd8180030080b069001638800e5b188400160801231119250807e025bfc008c0c6304005208002c505bdb880080800d3f0073788022080250700588c804e0718980038772fa80024080e58500043080300803bff000e3080100d2c90000e0bc57c002808007571adf0c80140805fb3000ae4803a0800e71003c78801e032f6401620803ed7001b1882a808003f10f204880f4,
  0x8086a50004c880fc082452d0002d083e6080158f003f1c8028d709ac003c08010a31a721c807208003ad09952880da09945c100001480040800cfb003414805611f21000180801f0d0069e0802808026f5019b3080c204e5ec0024067c9c00420800355189340800c06a1380046086a85900018c806608530d7000030803c038688004e179bbc01be080055d167e40814e081c08b000504802a1d37900224050c3800b412286003361b7edc0090a036f4001e42d7d800160805afd000d5c800e091632f00001080880f7f800020089af55000040802850f2b0002a3eef5c00062d78f0004a0800ddb004cac8076089a43500003080600777f000487452c0001808003fd014bb080500806253009d7081620801ab921603484080315c400040826c53000144803c0805df100156c805a0803d0d0102d8802c0f5bd00034080094f2262a88372045bc40020,
  0x8012470ccbac80922f38e80022c911dc00120805d950019b08056080032b042244800c140dd4001c0804c1b01d09480660801e8f0d6a8880c808001d321f5488064074310042e0800cf100240480fc02dd4c00940efc7c004e969e88004208008ad016cd4804a0800c91002aa080040800a310132d8801218be740018bd0084004e651258005008016191b2ea880960b6204024c027fec00220807621000240800e096ab1f00002c807e0800b65070ad881142c588002d0272ea000b808000c7015b7080080801b6b0010a0803c08001b100d50880760b142c00961e339000120806d31009d14804203a998004208002834ce0b4806c225444003e0800b1b07ce70801801cd2000c408001bb960078800e2142bc00043250d40072227c10002008080ff00a810809a080574d0009548054081042900375c8230080033d13d85480d8bc326c00be,
  0x30d3c004608004bd0139e0800608008e9012e1c805a08045c7043620806c62ba280066db58440120080059527525c801e0800ae722d7c0801e080055d04b9fc800c08011e7002274800c0832a0b0002048012023730003608ae101000054801208006f70112e08030278940000e8246e40018084cb9700038c8042039a90000a60609c00780dffec00188497440054020a54001216b1b0000e7397b4000408002410f74ac80ce0424d0028e18753402be01fd38001652cc5c000c080157d0f71f4806208002871037b0806a080fbe3000114805c080364d0521848004d1f364002465ff7c000e05da880006083ba1d0000648058867f6c00a4033aac000a0800f7f223b008084489738003604bc8400780807d09006d5c81ee0814f3b001dc080c085c1c0000a08010c90163ec8024080006b08000719e84dd00306758ac0024,
  0x8017c903ec1c801206b3b80024b14fb00018287e2000b40529c8000c080ca390011a080420801f9d0f0f3c800c080075500903c807a0800ce3054d9080a606b3dc00200bb00a70000048028080006d08005ab06780d001e08123fb002c58801208011c518ab3c802a0803085001bc0801a8d919c01f80812ed700068c81f02258340018080363700afa480b4080143300122483c01664c4006008011c300702c80380800347044a7c802ed2dbd800c6081669f0001ec803878cd94003abac1980014080689f000d00801c080800b004998800836cd78000a0834e4d000054803e0801c090008488030080754d0007b8802a07a60c001e08024430007a8800a185934003c0801993001be4802c0804a81024f34804208005810063108058083ee0300006080200dba600096083083f000884810887c4dc01da08010bb1b8b1081f808017f5052c008186080220900998c81f2b3f8d000540817cb7000098801e,
  0x815cb90000e480020807b350031d8808a0805e4900025c801805245c01181140fc005a080100308d99080de0800053080017505bd7d010aa5b36000cc073c1802a402aa80022808008210065d0800603d1ac000e08014b10010a8801208017b920aae48072080315d04b100802208080150026048032080229f004d188046080439300057c807a08001375f688881a2080006707d6dc80de081216d0005288026928fb4000604bf8000a80fbe90002808210eb0004e0803231e7cc00c428ef840024080151f01bf9c805a3c53b800500de208001009e0e8006201df14005452d67402885044fc010202c2a8000c080026508005ab00bea104fe0663ec00dc0895b6d0000e480540939b4003014ac6c001e08027170011588014057f800034081430b00076880140800b11002590805a0806f9b0008ec806c080bfdd0002bc805208020ef00d8c08080081503d0008c08022,
  0x175214005408d0f5d00003480a0333654001e8d23d0001a2ea7ac001e3442c0010c190278002a0870e6b0000b4809ec5b378001602b5fc00e40801d9501143c814c0801795013dbc809027f0340094080099b0134dc80020800cf74ee84080462f2e9c0018a00ac400c0080085f05472c80ea035190004a576a7c005a080e2d300033880060610fc005e06ace00068025a5000ac080229d00775881aa08005e707e57c82ac08073930002f4801a66c9980078061be8002a4aa1e4000c5e319c009608000710559d0801c200000789e5a8c01a198a9c009a08027b3000cf081fe08008530d66a480f67c096800b00800ed512f3f88054080013704e800803c2dae08002408012df0130408072c34ff4001608361ed00069080d20800b7b09e6c48002080065b016358804603231c00aa08007f7002e78808a08001b1625c3c801c,
  0x101034001808126a700039c806c10890c011009c8140024aee4ac0406080d51f00090080240802bbd001758801e10000b50ff2dc80306d17840032105178003a04c1940036083ae6100049880180801aff0010c8801e080ca93004f44800c08000d3051dec80201cb6c4001e08000670a7608802a043ec400820814cff0004808086080001713bbec8072080134f002bf0800c08a0acb000038800a08052e50091d4809208003cb04934081f6080091d00285c80d40c149cb000004826208003d70070688074080015d74c20080300800f4d174160803608000c5080024b08f985000c0801763000b6c801e080183b0152e080180801a930b71f080d2080048109bddc81240800071136f8c801e08029690009d88030080035f0440588018081fc1f0000d8801e01d5a4027678ce10000855154000fc08113b7000458801c028050003e047ec400a603dfc80032022c1c02320800d03001e00801e90de5401b8,
  0xb118000ba02324400de08007b5191df080020c7aa93000004806a0800515002b98809008002bd08003ad00bef90092098b2e700001480120d6eb0005403acb8002e080022d006e94800e0934d0000c0942f800543741d000840a511801428efb9c030808082150010e480700376a400260800b93016c7880060826b9d00016480c608046b100173081e6080e79100211c80c0032384000a020fd0001e52739400300800d0f0845ac802a08002570b1a808002081cf0f0007648058080ca8d000294808cce81b40058083118d00006c80143c725c00fcd20104001c080594d0008c4802035b31c00280800115080028101edd5001808001cd08002e701542d00065e01a000180800a39027270805a080bacb0002dc80b408040310009cc8036080010f059898800c04dfd00014080008b08001f703a7c9002208588a100009c80249f6f3c002a03b7d8008c08004450042d08300134e30003a,
  0xb73714001401b4dc00160806703000a98806e080e0950002cc804ea3f6f0008808006790090c08162080007117165481ec080ce4d0061148152080118300380082ec05d31801e208245b9000d64802802379c004e080109d009c18800c045de00042085cecf000084801a080036d0147c880d80813a590008988012080857b00025480180800dc776a54c801208017e121868080360197cc000a1000025bade00c10a0854a1b00008c80720801c2b08ef8881e408016330333c080fc03cf78005a080015b3caa64807a0800cbb001a2081c021dfe002840804e17000338804e094a1400660810079001eb08006ccd9f4004e3ebad8000a535b0c000c08184670000b480360807f63000750808a79dd2400560800dd504507080fa080655700140481f406568401361607b8000617bee4001e08238370006608044080be75000f6880060820a1100010c80240803bb900b83c81660691c800fc,
  0x313ad8003a01a2d400b408018df103bb4803c02bee4000208008830647e0804608484c000808000a308003770badc5002808001154a0664800c95b0740020080766f00e08c803a0802fb3003be88012026cdc007a0800ed1002ff0801c53cd48005008004a9006c98800c0801edd01492080100806317002100805401ff080012037c440134080649f0036a4800a08028bb0029288006142a7c001e048e7000ae080127d09264c800e0800e590280a8801608007b500257480a40803899073ea48204303fd402401a424400180229dc02f837ea440060100000d08000f18ad4dd002a08004e10398b8800211e744001008002ab14b11c802a0e1330006e8197240160080186703c4bc800e01bde8000a08000b30eb0a4806e080ebd50008a88004080094329a5a080443ffae8006408000890c3690800c08001e7048798801e080fa97004e3c809608032c9004e30801a081744f00025c8040,
  0x254d80016bdcedc00780800dbd0010a4800e08000df080012501d321002e081c05d00173480504379d4005802cc640036c8f2c80026064ab4000a080017b028578802a0e3b8c005a08057d3013aa0801e08000fb0800115238a95001219014001b8056ef002ce0809b3500078c84a6877d380052080a757000384801427dfe4001e236fe0001c0800e750102a880600800a9900562880140805c0b000ec0804202a38c00400cf654001e0800a7f008400803c08458410000d8801a68836400181d43dc001e0805cd10036988036080864d007a9c805e08002f500a74080240802cef007218801aad6e9c007208004492dbd20802a08017e90ed904800a080016101033880143c4790008a080035901e2a4805208007eb5edd78804e02add4005c0922aef0000148018080abf1000284801c026f1c00d8083679d00006c80c8164f140082080082786f6e8835c906ca00414,
  0x80044900b2bc8032cd1b100078080166d00fc4080ca1681a4001e05ea100068080387d01c42080466b328c027e0802b690008088030080c2ff007eb8801c0800f5b011400800201cbec0048067edc01000800751034374838405d1a400861c49a8007e1ff0ac002255afe800562222ec008e3437d0006609a9c4500000c80a20800abd013bc080f00a0f20000e0fa3e4001e1e5788001e080f977000a24800601b7c0005408027770189b8804808111b30004d880540800529038f608022096f0c009c0814a4f002dcc801402cd4c004e7e7f60004e080079f003a84806439fc9c010408002ef034a6c828e273b18029808006835371088038cf8ee8006a0801d2100201c803608004190abfd88056080158f025d8c80ca080463d00ec28810a09f4940072080029566bb0080520818ebf00018c8068365c6c0006080366b0005808054,
  0x8022e102dc80810228754c02460800b03001450850e4edb0c00120760b0001e0804ed100036c802a08000ef8d14a0801e08d8040024076944002c17734400a8080103900a234803a09fd80000e68425c0060080026508002930162ed002809449400080483bc00ae18b18800280800b11001a28808c08791c90000808016034a7c00801501f40094080a1050001a480ae08351d700075082c629e004004208002a142c34080820816055001374841412c00c014a069600001808009a312519080146bc158002e01d88c00389b5e7400120801a0504c9a8802a20146c001c0800d7902451c80140a02a400061d5648004e05defc003c08ba49f00003480060805c1d00f368801007e288006208006d90056b4801c16c2cc002a08949510000188014080009d019f40806609ece40088123f5400540acee40054,
  0x315260011e0469d400aa27523001180280e000a40252c8025c0820bbd0003608422084c52f0001f48030081b1330003f4801008549170000e480500800aed0cae5c801c080067958671c80021e28c0001c080146f00220880126e2b0c0008088718700001c806421abe4000e66b05000160297e40024080002f080013705e435001e05d0c0002008002392bd800801c048dc8000e24cf94001008002ef01f73480200800745058f5480280801669001b3c822403210402dc080e8510047d480fa03f1c800780e5368004856d28800140982a000c41d2338006c080170904170081be081d7bb001bac800a08016e500621080a40800abd0036b88036086528b000034803a08004250371b8802608024290c5f5c800c9c23a4002a64b9d0008e1485e400240800f25006fcc801e0df4d000720805723002e44806c097ddc009c04b69c003e,
  0x28604000120801d750a71dc800a1977a8005408002411733a0803c0800293014b088030454818003008003df05eed8800e080042703eb3c813241c2e800ba01a8e4006002d76c00300c500c000a06d2000006032f040006024c48000808013450784b8800c0800da30305c080700804339009a2080300823bd50007808018081c361000090807e080312d00524480bc920da4000a08004ff0083e8803c080738d001e90807252935c0042080d9330034c8823a0accd4006608002f5080044500cdc9006e08242e70002bc83ac0338c4020002293c003a080005310c20080484dadb00080d5fe30002a08008db15473c804802a5140028096f9c001209d1421000018801a0805c050005ec80f6082a2cf0000e880280801a6b0b5c388012080001f0efacc80140800d85002c5c80060803cb501d4d08024080203300164880cc0800125c76fd0802e0800d1f03228c80f60800f59000e888044,
  0x8a0518001617c154002a0800c95004ff8803e0470ec00100800fa100684c801438f93c000c325aa400120401c800c0080026b00684880be61f2cc0006080046908006f70045c100c0084ec950003c0803208007db00e024801608032090035d08080080ee190034d0800a4b4a4c000808003d70808b480366b5420009c080534702c04887ea080696b001adc8008b2319c00060c9e38002408012cd001910801e08a896500002c803c080047f02ef0c800408008f5031dc48032080074b0098b08036080060700860c8012080003d07148080d008188a50002a0800608049b500048c805a080017f080049d0161a1001202af2400a81aba1c00020804d290027e88034080c55f006e408014080023301cb08806a08001eb058e6c802a039ab00012080014b0182f4802c0c8ccc00062d4cb8002802b9f8002008088f300d5b880c408011590fb43081a0555970065a0800eb7004fc480b80893f230000548056,
  0x3bec6c0016b859c0003608000c76c68c480b40d3b3c00180817eaf0000cc802a080d973000258802a08c3c3100006c805608260d500008880160d398c00960800067029e50801e4da33c002a979980000810b71000468dac5c00b60265a8001c080013d080041901284100a80800565007dd0807208019db02b7f4803e0361900058080040700b16084fe083bd5f0001a480aa08026dd003e3081c202e1440016080064d686d60800c08000891a8f98804a0af78c00a6080022dcd9068803c0bb770002c08003b334ae4880b8080b16500b8c88014080dea7004480801e049abc004805b49c000a080295d041d6081b6080065500252c802a6991e000540348d8001a0801b9103fc94800a0951db100003080124adb7c00260800dbd05a28083400802a9700a200842c08000955bd358805a20aef4003e40c6e8002a0690d4003a0800aab001f508032096ca2300001c8042,
  0x106544000a080b7ef001950800208092ad000194800c0800c0700307c800a026a00004204ee1c00320800fa3006658805e08005b30b9904815c0333e403f210084000845db518001275c7dc001008000b5019c14802c9f4814001c15d2cc00960b362800086d8fb8002412326000240908d33000028801e5cd9ec0184080d50b0002dc818808113810001cc80127674e0002208013bb0ce85c804208005f30800745002719001eb6cfac015813fc94001e175450001c08016f70009d8803c080046300a500802656c62c005213a79000120808fab00057c802a06187800f00810439000d9880440807a9f001690805401d5e8003a080122300c24c808031eba40004080457d0086ac80b02fed2c007e031630021604ad140402c97880018c04b668010808001cf097e988004121950000e5cadc40024,
  0x5d238007608032f3023d84800eb18bd00166080474d0007ec800c0800623003744806208008dd02c9788088080043f109a88801e228e3400aa0845d800280b37780104080db730001308024060e38011e0807091000744805c0800a1f156514810c080015d080021d0267b50008080035b0626e4801008004eb00462c800808016af0444ec8096660370002e08795f100008480ea0803be3019680803808000a30cbef080280801b6b000840809643a61c000e653488018608008ef05bd6c835a55a398021c080005315568080040800ab50055f880300801a4d04ae6880324314a4000c0d971400101c625400183fa9ec002cb3348c0010053bbc000e0800107645178802e080cfd1008dfc802408026b3000fb4804e138ac80018080a1fb001128801208001b10c08648030029de40036991ff8010e08fea43000054841c0835c830001e480127e1ca0002e0800bc30035648020,
  0x2e874004623aca80158080690b001048801204642c001208000ad4e5c0081423c8c94003c2dccfc016e0801da7000e58801a9afdfc00cc52b9a400460800e9b60141080560800751020f0c8060080485500035c801c08001b700cccc800208031ff002af8802a06bd04003c4824c400be63c420004e080039713ac7c80480478d4005008fedc010e17484800580801a7d07834880860c19afd00000481a8080074f2131ec802a136a280012080745d009f8480f208025ab090dd0803c08001a5210c28803a0812d25000504801e0801e2b005058805657c8b40102453ad800fc0803af300964080601aea00019e42eaac0028080563300b66480607cd274003c08012370a0a64804408774b900004c816c0800e7d526e3c8012030228000c0802033002d6080844115e802840f9310016c08001df054c4880140e3c9000161e0c0c0026,
  0x8000e30353bc83c608006850099088010081f75d0010f880300800fef03d4b88008080e4eb00020880180793e80094102420002608a67400460839d9300016880bcb834b00006045f640046087be800140800c2f24d670800a09c774000e0d4a200046031b84000c6c2064000c0a95cc00240800af300249c804a08047b10003b881d82d298803740e67100004042a38007410708000346f82680444d4151001340f99e8001e024464004033ee2c00080800de70173848016026a30005602a45400340414e4001e08003df010e60803808003d70147b0803c08007ed02af28802a0800d8100184c803408023f300c3e480022a16a800ba08000e308000ef08fdf5005e4bf5b80024044ac0016808008ad37005082c408014d5015498801a3d9fc4003c3acf040054080045503001c80281950cc0020,
  0xab2c3d0000088006bddb340082080059303856880b4080002508003730875a1006e08006bb04685c801e0801cc90988288034080008b01dd6080c80935b0000c080177b0014a88082095ae4009ec3fae800940bde7001ee9d68d4046e35fb78004c0d0e000006090a74002a0a27e0005c7841380046080092b002c048012080004708002691e3349008401e090006209d9b4013e084d9cf00005080189c5fc0004010000435d3840801408005cf002e48801681888c004e39b97000142a5638000408005bf18c4e0806608049e100303c8012028ad0009c1a575800240808bd500387080060299dc00120830f41000480807408000a30d2ff8802827fa08003608281e10000cc8020ae54d40070c1b33c001e17058000660800d3d059ebc804e2f38c8000c08007f700cf00839e08000c70b95b4804602ef68006c1a0b200086,
  0x80700f0040b480b40bd3140130bc04fc00ce0804799000890821c01f4f8008e086846d00003c81c4080061101b6bc802a01d5c0001010d6a0006eb2ef44001e5be028003a04131c013204b810012008000df3b733081b00261f00008385a80001e0800137080017b05a4850006080d7cb0071788004110d30003008000c1020df080080803229000ec0804214027c004e652b200154c758e8023673f64c0040080019908001f309477d0084080011b03cf0c8014051f1c002e08017f300528080140377a800300b09180034080001f08005cf0b4e110026080038f0ed9d4806608032b7006158803a0fa05c006008001af0fb5d484b008001df122ff4802c089f671000034805208001d38d79f8801e29bc7400082b21b400420803199000b4880c4080028301a130805008009252c64b08022278b7400443bf33c00240bc0b7d00000480340801a510ab48c800e,
  0xa8114002608956dd000028800c08000d3404bf080280805615000de080480916761000030808c7ccb88004201b1ac004802122c05b20800b930878c08180025ac0005808001c1220ef08030080045537b63080a20276fc006c0802605000bf4801809c60c00320807d7700c4008058080130d0749d081f41d5ce8003c0800283d685b0801608002dd02403c80060800e27286e7880080468c8006408003b9098be0807214d7bc004e89d9600020080043f221f20800608005cb6d8a4c8060107dac001c9c5ed403e003a424000a102a080014080800b00f0e08022080072704512c80180813483002d54806608002390068a0803c03754801c20eb56c0104116a94003c2d052c001c080910300063c8156021d800042080028d08a0fc8120080397d008db48018075a5c00322cd448008a04630c001e6a14b8005a080426101ca5c80a8,
  0x8058d5003e88805c100000d08000677d8e810004053298000808297b90000588042080759d000fa4802e0800a7524df68815208062ad00037c808a08010fd033ef08018080033710d72080225d4a4c02ee080006b340c8082722501a4001c5f061c003008034d30034bc808004eb14007c0248dc001e7288b0000c08025bd07afb8803808000ad04b0c8806c01ae30000c0801a8903987880660800fd114f6b4802a0800dff1860b88076080933b00123c80120801cf300985883cc088b627000030805076b3b0003008003cb007210802a0810d0f00181480480805f09000ddc800699a8e000400818be300012084d40808c810057a880084cf738002a080cb590028b4804e23a1d8001e0803a2700349c803c2734c4008406ad9c003c28fce4005e0817b87002928804e0801cc90037d4800c080041b17715c80180802a65000c3c803c080368b03117c801a08000137a508880460748bc003605a6000036,
  0x3685c003c080082702285c80400800eed1fe804802a18000070800095cde48100144ed5f8005808313ed00004880740502c00082080003d276c54801a176f4800c408000a308001330d020100441b1388002808000e30100c8802a2fb23c01ce1e09a802d20805a1f00a55c806c775a84002e080296901caa0809208126890003748234d0e4ac0208080142f002bbc80420801da5021cc080380809ded000af0801c085428f0000a880420800c610129fc80120800017080011942dc51000c3e371800060800fd3004ca4800c0801d9f0284648044080e1cb0003d4803c03cba4002a82fba0000c030608000a081d8eb00186c806208013d9000f70804c0819f7b000558805a0800a9702b6d4800e08022bd00c86881500a9a48007e08009c700280c83940fac440080080074f0094948016080096b0092b880081000047264b3880240ced40000601b01c004008388ed0000fc80d8664eb400200296d40286,
  0x1850e801b20bfb67100000482b813a21c000408007f700de9c80420b74c8000608001fd08003f5008185006c25b0b4003208001370102d080580801ead00b7c080960ac224003008001d30235448108080033700d644804408005ad003944802a081d873000098801250f014005437b94404002d41f40056166370006a080004708002770428c50002184df800280800c3100c6d8801a08aa12f0000bc806617c1b800040ecb20008c4f8da800400807277007578803c05c010002c08019b50043e8802e080138100aecc808408032630510cc8020320264002408000954e00ec801808018ad22ba248070080074f00d4ac838403e4840090080483d000714809208096d1000670801808492d300004080400811b3100054080500d9820001008027e3001b00803c0809fc700eaa880360800ce500c09c801a0802a73003938801008014e708e48880300820c950001088026677b04004e024380005a,
  0x69008000c498b600148080089f00bd3080266b9af4001808937210000ec800420e32c00742e3d240114af3444007006be8c000c024bac00920801ca3009560812a08982c01e20804ad50048f88120080041900ed888048085b3f90000c88012da092c00160819a6f000e88803c02b110001e87df5c009608000c5093eb8800e048964003a063ca80276080008303cb9480260800ad905e6008094082255300013880180843c5d0000a882ea21c7fc00be0800e21161c88801a0358e4001c08039a705be6c80660c3120003808000f108001010145f1003c08082fd0016a880400254e801dc08008e900cd00803008028df00256080340805d17012a988026577ef4001608046330012c0802a088360900006c80020800dcd00f838806a032c1c003e0802f4d0013588030081a9930020a880461950b4003208001a507712881bc05987000dc048d980180,
  0x800f3101670480360800329b198a0805002b6c0000a5dbd3c005c08001af00a474805e08080ad004248817005f33800a808000c10729e881841bd980001a03f65c004caa580c00260800745049d78807008000ad02d528805008095570003e8801c0abd5001b862d140002402949801900803a270005b88006bff2d4003e0a0e87d00001081908a52b0029411e668000672ad64003e02e1800054081e34f0003c8801008002b3026868802a0806863000d44805c08005d500380c802408000e3080025f016cc500120846693000040807c0802881000cd88044283ac0001c0800cb50250988068088ab63000058814212c8dc009e5a1f4800b21157c4019e125238000e0800a7b008be480480817ce700049c81ec0800c25024bfc8238080017507344c81c40ccd9c0010080cd9700069c801434ca5c00040800241080064900c14500480212ac0042080118d0028c88020,
  0x80474d0051a48076080035f0054c08096080187f00849c80323b671000840b97f800a00804c210082c880480800529386cb88030085352d000078806808062fb000248802e42ccb4000808fa9af00003480540b311c003a08004e12a44a0804a01dd7c0004417f54002a080015d0278d080209b10b0002a08003fd016edc80540306940042023510043208d940f00003480a2080509300be28803a0fc12c003c080074b1044b4801a0804159003ad8813603180c0272080043f008f98801e0e81d4000c165dc400b4080b3110004048046081890d001ad080a81a0040003c08133330009d880021a825c0016303a3800624da2e4004609bcc4300001880020827b4003a365730003008000250800035da74b1003e08183bb00038c802808033eb009e9481d4028884027008015b5196e8480260801aab000fd080280800313004f80809213c69c0042080044f00bb288046,
  0xcd50c000808d6573000064803c03c94c00700801b3100093c80560800c250502708006453e3c0024080050b05747c8036080189d002410801c19f2d800480802a8b03b5c88086321cbc002a161188004041dfa8010a0800425d992ac80d008061090004d4802a080012504db20801e4ff95c00363fc0d8018082cf980068080019102b71881e622b484050e0821dbb0000c0801208000df3659348080080125f001774800a08001af08001f70b9d79000e080085f006d7c8010081cf1500192c802007d884000a2305c8000201ddec00843f7bc4004c0ff1a400363c3168007e080031d03b5ec80140800c9d0042048070081248b002064800c08002f5007ac48036080148d2de46080201d70e0002a05f96c000c0801afb012014803608001f3080021d00d73900160801efd0327e4802c080a69100688c81261e77c8040065ee780080ac3d48030a08c603b00006c805c,
  0xaf56c002405ff64000ed3bd88001801ac08009608070870072a4806608423ad00005080580801bd9001380801a06b6a4001c0dfc5c002a2f67c000ce01976c000a080013700e79080f2027ea400340800b5d008b5c800e03179800240806a3d0009e080ea5152c40048080c893000d34803a0800955035f28807208014e303459c802050e83401e4022f8c01be0a022001663c7914003208520e70002f080f6042a940004432b040134095b683000014818a0809d9700018080cc0e7528001e0801369001404804206127800800800a7598ef488012080445100b02c800a0800c1100d6b0806608008330020dc801a59cff00054080011911475880460805491000e1c80620a5a2800660e695c000a3ba79800980440180166080018d00c264835c0802fab00146c8024080011908001c9018a0503f406f5f4002a65efe0001e,
  0x8063770030c880060801297193714803608002e70b0f00807618dc5c00060ae648000c08000b301d1f0800c0805e390024a8809c080002510f3208036089bb3700002480b408002d725095c803c0841f8f000054817a0cf8a0009e0fa88c00a60803055001818800807466800120807f390003d4801c085bb4003803b774005e080035b006b4081500801ae30d356082cc1ff97800b4080003515f0e083060dfb14001808025f7003194800a0cf2d0001808020770a79a0802401ea68004a080050900a18c805a8e1cb000280800dd30042c08078080c9d90005d08074080446f01824880461259f400725fa4c801040802a25000710801c083029500016880300814ae9000228800c4068c00048556dd0003008049b5004650800e04c3e400900858dc0154080085300557481e61e76e0001408110150024388538080165500b568804a027d0c008a0800e35020c208052,
  0x8527990000308038086a579000140804659b44c00140263cc0028074ff4000c6482f4000208abe0001c08000c11f372880120800665004434806e0818d57001748801e0812f3500010480468233e000509ea980002a08004cd007b44800c0805d1900f91483dc0801ead045a2c800c080cf79000114801ac66b50002a080356f00065c801c057684015e1137f8043608223af0000cc80202f7c2c000c080275f00700c80160814e13000b88803009643e90000188008639e080070aec438001408000e9019420800a057cb4005010630c004c6d57ec00360806943001308800c0801bd104ebd0804413ce0800340422a0003608016f702e584807ecbeba800566cbe340012080033500d25880a2987d1c025808000e9072b8c805262c01000f8080008906de2080ac08074e70001f88098083718700005880b85b4478001e080ff4d000324801a,
  0x8006a150dcb4800c0801f9700b2ec808c0807f430127ac804e08c085300005080341d53980020caa7b8000a059a84003208fe90000408024cb03bd18801a1a76140072080788300247080485802a00034029358006615c2ac000801ef5c00ba02481800c40806b9300eb2080da386f540046080007f130620809e08005b37cfd6c81ec0808153001c3c80640a326d500000c82a00800043035f0482de0a5178007c75d1700014080cc1d003cf8801613779c002cd0377400060800ffb009fb8806a080115f0218f4801408053ab02acc480180309c4001e07d650002e08006df042b94804e081c03d000c78804808001cf3512b880080a45a800ac134700009e0cb6fc00220800cb5900a80805603193c000c0800a990051f4801e35908002b00800ad941886081dcb959480012935744003a08001a331eb10805cd480480034,
  0x270b28000e74969c0076080d5b900036080082726300022b827bc007808b1ee900006c8036080004f1f9ef080b61c7924008a1c40500144118fb800100825add000978802a7581cc005a260e80003c08010af0499f8815c719070027802c9200186084e30d0001f4835e0830d7f000978802a08003c70289148024080102108b8e4804a94dbb8000a080606500429c8068753704000cbb9874001608057890018c0802a0803b59004764801e022b3000560801849000f8c81bc08059b1001b7c8012087e137000068801008006474c6758805672d28c003002d8ec00160800dff0044108060be43d0001808000ad17d1e0806e08000c101c67c80a6080006108001eb06f2e900b60240d4006a0800c830016c880ae2805fc002a082641f0000d8868c080a5f70005508058572940001408047c300698880160fe1b4004807206c0012574ba8001e,
  0x8005fb13c8c4805872d91400cc080040f004b248038202b2c00461bd63800fc86259001081afc400162080394001a08009850e9f78803c3a3cd000100800053080036d0555f10032d483ac000c021efc002e1e3768001e080abf5003bac8002083a1990000c8806617ee140048335164004c0b56bc0032080014b025e40815cb8c4a801a80854a2d0001f8822208070ed0115ec80f00848515000114801a08018c104e0a0800441d01800a40812cbf002ed0805a082c3db00010c80dc331c14014a0b2d7002940528a800140a594000160807c8100045c8036080033730ca9880140211000070080010f0d6560802c08066f501bf2880540800a750095e0802a080004706d984804e08001990198d080cc024ef8000a093d21300002480440800db70175848012019b8802a0080061f016cd88018bc0588000408004817b4b6080aa080052700554c8052,
  0x1ad4b4004c0804f85001a1c804a0801da700b9f882820801021002a04825608be2070000a8803c0804f810006608008080079f51b5d08040095b7a9000030804e0800a6746c95c80382f82d40028768f6c000e01c6a8005a0800a610c55dc806c025904002808004c7080059900657d000808069a3001bc48066a2f620006408000895301d8804e08065e3004644807a0869577000028800a08000f1bb281c803008028810b61cc8002564910029208000e90800209082ced00060804d0500066080680512b000de080494024c0821d55000094800a080943f00f018803608006df015804806c080010f0ce07c805a7284900002020654004208049730008c8806608000bf08001330be12d022e8641c0008e027aec006e092fe450000288058082e5cd0004c8801a08061570116cc801008201400360a42f8000608000c108002570229d50018147744000e0800c95023f8080b408055630079d8813207b3ac04ba080d12d002640801a,
  0xb66730006c08123eb001f6880320712b40046064488002a0801e49005844827c6599ac0078080047f080092f003b6500a434e9ac004c0821e4d000234811c0801885091f1c80240800d2b10de3c8006081e7eb001700802408001bb031498800a08000ad015e6480d21a3100031402f588000c08106750001408022080024b05d9b48030080004f057a2c80320ae8a910000088030d43528003c080006506c020804832c4100096082f68300005c8156074f3801962be42c0048080006b080016f352b6d0326032030001008189dd00207080120399e4004e1fd01000205c423000280802b8d0afb00813208000970fb67c800608c9700038134660000c3b4aa801200800f5300f48881f2d3703c0028098f4df00000c8024080285105630480126481c80008080010d00fde8804e84042400060800167080042d0213d10040080538f009d508104080ffa70000f8818652a8340054,
  0x80204700e3b880480e75b800260cc2f9700000480480815fd70010f480ac0836dc70001448044084f703000244800a08008ad002148819a0344a401841149cc02dc0800617c0fd8c819e080007102b338801405873000be1184ac004a02186000100800bdd68c88080082c215000100864d27000030821c0800125080098500da59001a27ec84001018270c000874f744009c1826ec0018508b640054b7872c0030080c7390019648022080067f008d00802c09a598005208ac05b00003c80200808491004424803009358ef00001480ee080332b00445881b2391b7c04e45bd8d4000ec863c000c4080052900736880121c347c0062cf2150000407d35800180800943003df880025ccf7400960cdf7800ac08018b30290d0801a08003b900f0ec817e5cd5a0004a080023b04b3a4801e0800e3b44a7308006080067f59a77c806408298f3000dd48066,
  0x91cdf1000038800a0b31fc0008128a7c00220804369016320804a0f50fc0028080121f00663c800201d0d8004808019c70014188082081a02f000114815630e3b8002c0843cb70000e08018045a9000060800107205ce480040800dfd2684f4803e0bcce0003c0fb278001e084f5590000f4800604222000220800d6906be5c808a080002f665e08802601fd7402520d6828014403a9f0007c08000ad080025f058a59002608001af18bb0480f48bf80c007281b7c00018024b70023c08002ab0096b8822e577f840010083e0ff0002f4800e080305500ea8080de07f1a400060800a57126da880280800d3f262758801e0802ce900738c801808000c70450cc8044080035506073c8046019d88005a2681c4006e080364d03e2e880528d17ac0042080227f0d22d080620c8d03f0000048018080023300b9ec801c1a250c000c121fd4000608011e71b6d20803c,
  0x209a440096080052f01431880d8031b08014a1c381c005408036e900047c802202eb48062c0808a770001a080a2c3659c001c0375fc003c080307d01d28c80120800f0d0340f88030d77078000c0801c4b024bd08008081d243000d4080484cfbd0007808000a70800305027ec100223aa3940008116e640118080094306b1cc8038033e0c000a0825877000378803211fcb40016080055d00430880620823bf100010c8004071f94003c01de74000c080019107d784801a0801d9f018d588028080363701a748801e0800185080020909b0dd003c081500d001734803c57fd8c0032080c2d5002788801c0804717004e0080020802263005e24800ac6af98002a08016a914cbbc802a16c5c000860805747001274800a08000490e47208096080098926d4bc801809e29ab00000c80120dfb60006c9c2e680084080008303d2c08294080064762464884ec114cc0002a0802947001d648032,
  0x8073c1002b5c8228b9d05400c06c876c001408001a5166bbc809c910e74002a080033da9cf88809c080a3fd000160802a036e5c00164b49e000320809815000fd48006080134f07997080100806fd7016a1080060199740014108664003c08000b3080050b022485002a080220902801080760c7bb4004a084dccf0002b0804208017ff017714800c118e1400520809fdf000630807401eb6800400815e3b00256880500f9cf8013608a6e4058a08003c7005b8881de080c937000a8c801e8d4230004a18594400580a9f2c002a080a6f1002178808a08432bb00008480600800a7f3eaffc80180b844c003e04e7a800300825121000098800c080997d0002c0801803afd0006408157c7002d488006032d9c003608002410140d0808c1d2ac8001e07e6ec000444018400200800c9d01873c800604f2b8005a080bc330001f4801c08105d90001bc8014,
  0x8004190a6b908054358de8004e0992dc001808003f167605c803c0804633026514805a02efb0003c080b6b3000198801808026cb0253688006051cb40014898de4002e080094f04bac88030080aa350004f8802a01a0f400180244bc00260625a8003a7f5c24002a1e3540001a2c357c00160526200012083daad00048c801806117c00060803dc900d6808020098bc0001608006f7002dcc8096080fe2f000cd8805a081e9730000e4807e08024d7002988801e7eb6c400f2108da8001e080061f00f9c48012bea7e800048206500048276ae0008c9eb2f8009a086cf9b00006c800c04b92400023d32f8001e03f09400461ca2b0009c071bf8000e23550402620805ea500d3f8825804e8e800602a23b8016205868c001404b7f4001c0838345000294800e0800de7196fe880a6,
  0x8001af015078836207bb14000c40cd7400340800b935a4af48002cea8f0001c0a9188002a02ab9400241f5e640078d0afac0018145614000804613c007006eb1400e608045ad0003e0849c169638000605f9c40014188954004608a59df00007880ccd587f00008080001f08000a30ac0c1001e080c4b7000dcc801c08001f310566c800e5b2d70000451aff8003c080064900b85080860800ab5012b84802808005e703fd8c80028677300036029b24030608003471bdd18804c1b87c000563846c400280815bff000bdc802c5953cc0036080074f052000816e4acc2c02340805ffb001d54810208053b90002f880722c6f5c0064080240b0047dc8018d6b42c00ba08010a301477880c60806ca900a8cc800c0800283c61d4c805a080396b001a10803c080690d005cb8800ece4e5c00820800c6d0c9438806804c178004c,
  0x2fe64800ae091aacd00004480ae0802acd024740801e0800f3111ffcc8046080e3ff0009a88012a4f844001e0800e5d50c14885f40365d003308d6d50000c0656b8001219eaec00080cefbc008408005db00bbe4803a081aa4d0001988042cbb29c002658dc68002eca99bc0068043324000c0e79a40024082afa900067c80b808004cf1cde5c801a5b1968000c1a7190003c0800649003988803c08008691eac008052654bac01bc060984001e06bbf8002c0810c330051508024088c0450000b88090080009d199528800a0a44fb700000c80660806b1100bef88026089974001e05d28000b4094d78008829599801049a700001b0084d9150000a080129bea6c000c08043f100759480180801915002aec808208001012f7b1080a805dae000ce1e3614019e0eb888002a080021d7defe480e205ac30000c,
  0x5514c8004e082c72b0002fc8394080952700321c80d874c7b400269f6fe80004baa2000014080098f21da4880760800ae5001824808615c620009a7d6f34008c0bfc8c002e0800cfb00e7a8806e01b52400820237d8006e0801b6b000b4481c008000f108002dd04107d00e61e06b0000623584c008202a960000c08004d500a75880023fa1a4002a08124b1003e50801c0800dc710a898800c08006c5016ce0801a08002594c6724803c0fe6b400dc08ef5a900003c80c2080e66300014882101cf1a8016601b2c400480800ec300159c801e55644000420800c0b2f44ec81620981a6f00001882be4051bc001a080002b108cb88030081ca0b0005f8802a15773c0018080f8ff000c048078080637d0028948054280774000c054cf400160819d8002680668c0064085c12300003c80a20805aef0007b0800811b2a0001c0800edb0187088038,
  0x800fd3008d0c80620806371002a20806008132ad0032e0807e0ed58400f01131c4000a08027ef01479080b0080035503fbb0804608004fd0437c48086711ed8001002bea80008080f521000ab880280824305000a98803e34734401b008010f100435482b004239c032c080686b008c5c800a1ccc5000965a447c00060a5cd8006e08019c70070c4802208003a9a68f1880740800233316f70803c080676f00375880280800a8b1d6478802413f8c0002608897c00100800959002f7c80141052540142044598011c048fb000ba081133900017c823e1359000008208f9000167c6e84001a080467f00055080641859e8002690cb54001e0807d3f0004c0802408023c90006e8801cba3cc0007802c670001208310a30000b4802a05a918003c72c060010208001c901d66481f42a803c0058700f74000608005cf007f688038,
  0xc3276c0026390e6800049ced90000627d314000c08052bb001164801a04452800066b23c400d22d7e5800460817d190001bc804405bc540078046da4017408029c3005084812c0808c3901132c801008252cb000dd480a2bffca000260308cc00640288fc015c0812491000114831a4447a0011a0809a7f000bb481b60805219005d80800a080480701f3148030080263f0005dc805017834c00040800c73042a448030047214005a0d30b000a808000710582008002037184006c08150b50009c48066080465d000478800a08097490055bc8056089a63d0000988160080013919e678807808023dd0065b880020805a9d0002cc80a2080a24d000a6081961ce95400300800061487f8c813808002cf3edd5c81ce78c6180096083bf0f0000e48020080091d137e2480420573c8001808089270097488064080335b01eae080ce02830c003c87aec400f4,
  0x1755f00012639e94002003322c001208024b510d8a880b208080db00689480a40801efd0022fc8052278dd8002c08069df00344080522ccb4400181c9e0c001a080022d080061100eb79001204fb2c0042080a6b5009130802e08000a712a2b4801208041bd004530803808004c1837760802452fbe8000c080a0fd0046c0804c080061f021c48806e08006fd0ab04c8130280000395f23c83021cc658008a080044902eacc800a08000ad01b6c083d4321b08005e021f6c002c05351c001e08000efc1bff8801808a650d000098801c08003df00e2e08048080055d008eb0809c01d41800200808dcb0003988084086fb63000110802a0347140040080351d00087c80483100ec0012460308002c5c39f0006c0197f8003c08023bf05456080ea080016f08001f300ef6d0004080358d027cb481bc08013871b4434811601cca00136080007f080008b2740d503f20800419080041b0063b10012d9f2340004,
  0x1d2c1400600b7a5c0066022710003214df6401d4080025f1a6f4483ba07fa9001021ec95c0052088ae800a8286d58002a08002a5289c8c80560496d8006410f1d0001e08019330aae74800208006a30170b0809608076330032a4800684590800b408117710006d0800a08008f98bf104803618dd100032080b413002b6481327acb180054082f975000080803466d2d800120820d47000234802a0800043080006508bda100966c4b9c001211a09000080800167022240802828f7d0005a1ccf14008a08019a900367880180805a3b0003a880060800a972078f4801817cea4002a080162506cca88072243d1400380803d190005248004180d740024025d94007e3d6968002cdbbd5003d208008dd76a10480660800dd3102e0083b2857334009008001af26b314807401c73c003416baa400021c8368001c,
  0x80078b0445a480125689800032080041b08007eb005da5002e08000b5022440803c080096b29e09880a40801645179e00806008001250119c0802208ab48d000024801a086c1a5000178802a4c066c004008000c59df554801a02a940001e080a9bb00489480786c5d0400660a4e18500000880942e40a002de080071f3a8c048010080e6bd00012c805c0809f9100069480b4d18b44002a1abed0016808009ad0e818082b80800c3100cad080580804465001ce0802a0800a7b0b708480202b3fe400b2080059500ade880120800cbb48bc34800c08000d32262e4801e08007b50af410806c080224b0fbe088072027b4c0038080086914ed0c80e20ebb00002c080615b00c68880ca08006c5071cdc80080631fc0096266488005e0a87dc100000c801e08001610292e080f808000a70aded0803a5dc6fc0006029f7000083c0520010c08307810009d8806e080094d03ae9481620567c80028080908b008fb8801e,
  0x801d7d19d5cc822208003d1004f3081380d1ce00028725970002a0e1f0c007808026cb093bdc80061a0ac0003608001a56137f4805a080118d01dbe080380871c590000d0801608005b30064148002cb5b8000160d93ec0018080f5d1004284814a080001708001a3160d110110080017500e47080580800cfb005f408014080009d023518811408001d3080023b029411005808032170168c080f208057c50004848310080473900090c8042080006d04c668803208487ed00005c802e080249b0a51688084080138b1f017080083570a000ea0800a13d059d4816208ed3f700003880040809247007a4080080801da70013108046128784000c412dc400620800e3519f4d8802206bf7c00180800c3100494480240497c4000806121c009c0802ea3034f3c806a080114705b050804e69eafc008c080175d00246480248ff1440036080024b0c1bc8805a0805bd500034c80fa1b97e005881dbcb002460804e0501101c8090,
  0x8001df01760080100605a0004a0838bab0002fc80420800acf02e9a8803a08113ef0030e4800c2836a4009c0801003002c4c800c4ea89c00c60801ff31195e0803c0805d65000438808424636001880e1bb0002408008cb057a5880761a310c003e08007eb0172a0806c0800a671952688028cd13e8000206ee4c0004237f84007808000610a632c80e6080658d000ad0849c08000d30da628805a06d0d4001a080229f0264d080181fe9a0005e080ca370018fc80200800dd31a8484804608001cd00e358800e7850d4002208003d79a9308801e073a4c005a0d98d8007e03a52400262926c0002e10000130800089d79e150018d812840026096ae49000028809a080049d5f886c804e080016702aca880f852a288019224affc000608109b70007b8802a08018b306214c807608f56a1000048801e413c1c00660800709028d7080180805d05011e80801e0800ec311403c82d8,
  0x8005a72470d48014080ff9d0003348054080082100ab4c809a080048b0b1e88802c18686000301b8f000004019f380054080038b01be10807e08037450004a4801ec16f08001426bd90000a020c04000e0e4440003c08011450011788046196a340042080011b4f10b8809e049ea400a08fd7440062080096b148b88809408669610000308056080445900a4cc804c080059303492c809e0302900048bebf40004808a2b230000b081e661f69c031c01ec84003877afc4001c0800773006f3c801a117df000466ced9c00060804e79004c6880d40800cb5349df080120804025013c5480fc0eb594001c080d27900119481f4080d2fd0001f4805208010f101d6108006027fcc0006081518d000828801804c81800d4080189d082b4080d2080217301cad4801c08053f30138b4806808007c30030ec81f208097d9000f50808a0802287000a1c81fe07d06002d0,
  0x808fd50005b0801c051d38008c080011b080019901d42100280c6cf0004e0800841010b848006080092304a148801a085cfa50001cc80040802b6900708c803c08002d71505c48056255d2801060f2e74008c082da250003f4802404f8f400349fb15400e0397b5c01d208001f3196ef084d0080380b000470803a080077907fc7480720802fdd00217880aa08007f7004aa4801805692400100800f4d0034d4800e08100010002d880ac0800047190c8080aa094618900001480220800c6d0e0b08801408c947b000040804088f140001e01b8ac00b608008f900264880b21955040032485110000a080120d000ccc80601f96bc001a080bdd1007e68801808052bb00da78815c08122470001a080060867cbd00010c80ac08003c7013ca4802a1d1d08003c08005270a437080381060c000341ae0c800fccbeb60003c081acfb000108868c0a45d0001008002f9080059f00ec71001e0ad664009c,
  0x8483b5000368838808023ef00e2f8803e08025730887fc80be8d7b600122080187f018d6c80400800ae545b904809e86b3a000be060abc001e08008ad0f6ca880aa6620fc0052023850003c0800d2b197958804282314c0014af337c004e0fc2300022081381f000f54803e0800cfb0407f0806a080005907f5e4803e080059f0dd420804e091424001807f92400c607f748038a7a7c64007c05aef400320802c81001cb880d20687ac000616fe38001008014b10046388014078c2000be082fb0f0006e4803c01af1c006cbe173c004491c9040058080135d017a2480e00da92c02860800f95010f508002529b9400223c2bf8002c080033500cd30802a08008290033f480ca08a36cf0000188024082e5fb00054080c008000df569dc0802a15a6d4027808028df047e7c800608010c91d4070803001f030001089b9500080,
  0xb3c128002a080061f3fd93c805401aa1400401b954c000208000bf080078d0167390016879e9400b6080074f3b9960803a0817c75001fec802a0a8e28000e0804f4008eb3e3e000308a3b40000e0800d2b05f98c804201b52000060816b490005548078080103f0053ec8054080277700089c80780801b250e197c801e0e01d0016e2700a4046608003f50090d880142fbc000034080026b0062b880021d785c0054080028d07f39480101d29440024087a89700003c8062d388c0006428216800201c6a3800c65a158c0052080127d080ef881881de078001005b93800020566e4000a1eb040001804ca1000360fbf6400141cbb840054080065b04d5ac80a20802dc50202d0801ca577e800240800c9545e6d080680805435007640801608001196e66f4803601ff98010e05bd1c012e082b7f90002308144,
  0xc915001b6100007f1122b4845203eba000042549b800080802803000cf8804e040a2c0018081b77b000c048042080e84f001258802a019d5c0094184644000e080044901372080167458e4008a080269b01cce0803c080375d039d688056834ae400b8447414008c0801849108a7c80160801ca5010b18809204c2ac000a08024c501e870807a259294003a08003df003e5880bc0f0c7000600800ffd00b170806a080021d07c3bc80020dbfe8001cabb3a0000c081a07d00046880320800fa30eab44801208009eb14d7008012080023b0f24948028080fe9500132c803808001f3029c74804e0800611d8b78080760806ff5010dc4851e122b1800d602388c001208001a3d2202880060539f400a40225f4017e0815f2b00040881a4bb09b0004408145f9002348800c088ccd10000b080180800dc90011608016080091d03b31c800c080429700a0a480440800bf5041104804e,
  0x1df25c000893957400060801e9501d7d08024080071f13cbb88022023e440002052c6000160805e8b00090c808a0801b25034da08018080013d2ff3d0801e0802335001a1c808004db64031827925c01720804d4100036080082712500016080141b01ee3480740e94bc000408001f76a9d1c8006079ab80014080040700eec0808287713400c8bd734c00ca08010fd001b1883cc17d300001a14aadc000402ab4c004473e5cc002808032cb00089480740e85d40370082ad670000848086939cb8002e2d225c002a423678000c08059450018f0808c0631b800280821607000138800208003f1b3e864807e0800a1f00287880041000047684420802c81b4f800e8525378003c08006c50030c08026080c5090035ec800a08022a3007f20803802b37000221088ac016a17a818006c08003ad00cc8080900801615255ca081d8,
  0x81c99c001401b2a40028080bd5900204c806e06ed3800940806fe9002bb08084080065b0686e880180801e49003dc880742402b0002472c0b80016161dfc00080801565001054808208089090007f8801e0800551009dbc80540804219000534801e04ebe8002408006230747c0811c08000e90c1b9881e608003591757b480540800407011a4c835806104400120d0bc000787d93100002080004f080015b0cd385001202c52800428a21bc001008029ed061f448008080035f035fb48022042b7000260800dc71f69cc802206bfa000064d9e8c002a6f3e40001208002871c46ac80a208000a708001150a2ee900660801b7f0705cc80122781d8012e595fac00280800a9702c6c4824e08002ef0536e08024080063d0040d881a248dfa400980801777000adc82c408010c900a6c481a80280d4000ca183a4001a08006ad37e74080660800c310017148028080146b1bb3dc800c,
  0x70f7b0002a063304004808022a3001e4c8004080285d007764800e08077ad000e1880160808e9100018c8008174eec000639bb000010080358d00a020804a406e64005216df2800201926f8000c133cd0008a033ab4002e080260b03cae080ae082997b000c0c80320904a0010e34cec4002e044c880114087d10d000180809c13468802f608e2b5500001c8310080a11100059480d80a2437100000c802002ea5400341c06a4005a78387000b6044204002408002410800853007f95004e082330b0000e0802a080090500cbfc801c0800757077b44800c07a9f4006e080033708007ed004ba10004bca0d8003008011ab0127688026080049d004b8c80120f6668007e080028708004a900955500be4fc7d0001e4ff47c01520571900078087960100004082d60217c4019e483a58000a08016bd000ccc80980812db700386c8028024e1c003c,
  0x29d6c0032080006d48e0008016befb0c000e3cc868000608008e12ef1848018081564f000764802408024430008a48004080013314280c8024026d3c005468ec5c000205f1680058140a48006036fe58006008001b756bc388144080085900c48080180800a9700369080c208013f90077bc840842cc1c0396080546b009df0802e0acefc009201f6f000180800b3f0a4b6080400800565081c60803008019a91f86008084930978001e080251300b184803008000f1358a0480323da7e8001e08064a3025e04803a365208001e1f83b4002a0307c8000e2aae44000a023a1800ce2c66540012080f2f9000338801808005290cea3880100806cb300f8b8802a0805f330004ec804808039af03c51c801e4fc1b800c0bc3688001803a7880096b2d9ac043205dee80182080329900ca4c8388084f87700009c80c008002e3295ee4801a,
  0x8016451ed1f4800c080040f0156e48054080130d006b4c809608003df0067e0809e082a6830001dc815602a0e8001c0801319006a8080300aabe000a8c95cd00006080425b00339c800608000e9adec38803cc6354000bc0800335093ed8804208007db12461c8046050b0800f80838d2f00024882c81773d802061fe8a4004655c1a0009ca083a8001a0856d8500007c801004f8e400020ff4f0001c0316c800363b3e5c004a08068bd000e188010a607880024071d900014080acf1002d2880941cd3a0005c080020b0185d880900827c0d000448801e0982b4001e48cdf00022080094fa2fbdc80fc080199311f5bc82f00801e4f0051d482262adba8004e330edc0012080483100e5f880ce0e3464005808001cd023d5480ec0a3ec40234b3438c000a08001df08004a3024dc9002a080611b00051c8044083064d0000c48046791be0001e,
  0x80005309c2088066080d40f005474800c083b88b00032c804605f1d80066069fe400b416190404a0080833500304c80be0803805004068820008017e11aad88801209c34400167c6c0800a44f59e00040080035b019c20801a08007e12229a4803c08005db007eac801208054910029b0804c0804555004428805c0800b03004c40800a08026ad02c6dc8036055a4000260800d0f6fc13c80960816bfb001b9880ee0801ef70044ac80fc87ad7c00f6080028d15bb0880600800fd901bf1880320894aad00002c806a080045506207080b608019a9031ec480b208005950099c081e203071c006008004c101a924808422e23c0016105b88000c069d500032a9add4002e56739000a4053168005a14fd4c009c08001d307bb2484780806929020a548080082ee6700025c80121c284800120291dc00460805aa3000f488024080d2e9000150804a08185d100043480164e5bb00012,
  0x80e7f100068c80886ba51c003e08111d3000d7880101f89d8005a0802753008e7480b00802e93001ebc804230a52000220299ac00560800d3d002170809a04e2f40026080064d00f8f0805a087f9a50000ec80d008100fd001284804e080047f94b540803868bb1000240800ceb008318803c08005cb1dabf080040802f6f04d8f8801208223f9000864806e580718008e0f19d4004208007d3017fe8809e0825bcb000094804c0db7d40050080064701e1fc80ae155308006a07b6cc01681351ec062008002ab1a86ac807e0800a7b00eb58800c0806dc3003020801e07a3b400400811ddd0009b4801208240f7000fc0801ab7dbc40036080029300b060801c08010a50390a8802a080298f0010ec80080800167049fac803a019b3000c20b9ce17000004808802ceec00fc3000005a5e394802c03797c0018021e3c00220800515010d28803e080125f042c6480400820cb70009fc8032,
  0x808d9b000a50801e0b403c00440782fc00105c1b94005a0804681000558800e0951c40072175108001c256d400020cf8180003032c8a000184245b00028080743f004320806e08d7cc0018bd640c006a08004d5c37a408114080064d33d7b88012080385f0082d480b60800eb7001bf8805e0804e91013ee4811c2bbe3c00ea0802f05002240810c1072c8015804b03801da0800c8901f5ac805e0800b290137e8803c2cf130000608004fd08005f30081fd000c0811b670025bc804a0506c802b808075b90005788048082b67b000158804e0800095028fdc80160800709d89b10801408001c104826880244cd2600028081c70b0015f0801e0803e23001b54801e0430980024080de7d000e7080f07d5dd0001808003a963f780804a03fc44001c08bac3d00003c80a406d7b400280810c3300077480f608004c701581085c059f5300046654a5c0020,
  0x802cb300054c805001e04401aa05ef1800240801bef005320801c080007f0800185211f690020044e580018080050b0099588010080003508002571ba2d90018081d02f000b588006079734001408105230001cc805808001dfcfabcc8072084a1bb0001208038080468d0065b0838a080085d08dd5482a603c4d000060800eef2d4f0c8016080025900aed8803004bc48002008058df0012988022a0fbfc0006030b8800780806bef001518803205233c0034080708700ed0c80060801727014e20809658d67c001e0850fe90001f8805408106d9000e70802608041110432c480a0040efc0018039aa400060800acf008a488018026d78006c34128000202e26400022080565d01c9ec8024080074b17ac24801a080c635002a808004080078d001f388060080050339d1b880260633dc0006417f200024080007103cf28801c0825063000060849e0805d310003848462081f769000ae08026080004f223ef48082,
  0x48b74004e080b449001198807e0801ad500142c814a030848001e08002b3027bbc814e03681001bec8e354001808a2d4001c02a3b4009808036ad002bcc8256080dde9000ff0811c084101d0002188234041530003c0717f8000a0800ce500efdc800c080011b085aac803604e4e0003802e450000406e0b800800bd928001013213800380800c317f3e5882ca0745b40010979344008a082409d0000908006080ea7100066c805008052c7001c4c80220529200008080812f002350800a74bc74006e083e7e9000460801c08017e90590b88060097e243000018804e08000d308001b1022be500b6181de0013c080018d08002390423d902060800727003af4811e0a6ce0003608030710015b48032382a5000fa08162ef000414800e08005adae3680802e1d214c002008025e1000ab4801e0abd8800220802f450181d48104080e5a30058dc81c60800269007d10805a,
  0x80d09f0001b0803c16e648006208007cf00b84c8072034e700054b228c80028080fc290001f8802c08085fd001240801c09fb28000c38b2f000bc01cd6800120864bf700004480b83f2e140078080238300c03c80060bb18800240886b250000608014080229f00227880060807edf006d24804608003130a9560806cc8650806781e7de8006e080486b00056c80400fd5b40222100025105ab5880300800185017a18801e0803c6500528c802608018fd000af08052080274d0019d480080899cc00ae080ca37008300802401fb080046025e54004e080d6af003330802008008e195e930800c252248000c08033a1004de08088140eb0000e0b4dc400060803457001b08804e0334f4000608011c5031dc0801808004cd0b9c90803c0801327018fc8804207eca4002e0243d8001e05be3c003e0800139080051501690100ba5cf46400420858c2b0001a8805a,
  0x8800e70000648016303a5000260800f4713d594808eced73800780800a6f03c678806209c501f000014809a08000d308002590f732100323c27d400f68ecb5004a8034380006608006cdcfd7dc807808013d901230c806e0ea8d801e00f2d98013e65cfcc0060080043f08a35c80460585600024080028303ead8803008021950020e880486f9e28002c75f830004c2464980012081c17b00081c8012081b6a900069080aa4752ac000c60a28c00c4080004742caec8066080076100753080de08000d324a404808c0ed5cc002e94ad0000a4044348000c2ffc2000880806251000a50803e3d2074002e77aac804a008e4ad3000038810e080280d01af3c80f6083a1ff000170802e080202d0093b480420800223018c908002080074f30f1ac806c080004f03131c80160800af10436f8806214021c000a080004709aa10803008005ad00291080780330600018,
  0x80ace1003a9080c4c55458009c08037610004b0808608069e3005edc8022082d0790008408014080b9ad007ad880960800425004814807c0801b3700177c82e407d6fc01c208018c10433d881b4080139d319bc0800221ca3c009a097e48000e08028ed000764804079f0440056080360500c4c08156080018508006a10091b5000a5aa500005008008a5014aa0801209023cd00001c80ac0801ab10010a480260804165000d5880821a93dc00420812bad00015080147655d80018543188001608054370014dc80a8b3efbc0006080b1790063908026080425504483c802e08007790a7088821c080078b002f708002080076d0a7314875c080011901847c807c080236b0011c48002266d58001608939eb000054801e0823bf7000270806268900c00040c7cd40026065ff80028080195105b968803e1d6e64003602ca20000c08022db0c168880361e2804001808004cf00b0fc80341c6d940014,
  0x801d0908d74480800bf134001e0800b3f002a70803c0b1118000c0802b69044e608060080539f0208a0808a080a4cb003d64824408019ab0072cc83f618b748017a08008e111ac9c8002080027708002f900c02100d80803a6d0010d080164fb21c005c0812e2300031c804e0810999000230801208130c100041c800cd17f040004080089b0724748044086a3bb0000bc808883e314001e0800e1d02d858803671eb6c007a0800773014b8880040800d8b35853080b40423a80108096ccab00001880da0804285000f148030336734002a0800359039170845608000c7033d9c8058037df40308082ca3700041c800a08c430000e083270500065c802804a7b4001419e3a4000608017e9000d10800442df08000c08073570002d08008083512b00040080100800727004c20800e29cd5c008e080335b009948808608009490040cc80880b967c00144cb92c001208003e51e9d4080529c291c0026,
  0x26f92400cc6abfc4002808002c508002e30089ad0032934fa8004e0800bb70401b480a00292d4000208003fb018398805202e59c024c3349a400920821c0b0000e8851009d071f00000880ea08ed14500004c802a026b60001c0808c170017b8803208027950148e4801815a26400a20452500024051748002a041f5400646fd14c00120808717011f58806e1260ec0028080081522ff74800c0e495400c608161030024188018068f280006080040f10ebf4805408059d1004e3c801a0801dc505a820824408024df0045d88014336fd00160080018d042b10806608003f5248994843e43fd28005a080015d080077901101d00f04b326400120800bb75aec7080140cecd8002e080fbc5000144800e0802c39003050802e02d8640056080dae9002738803c080013d085f708004019d88002601f634000c02aa9c00180801e0707de848066080229102dde8805e,
  0x6e44801400400a8012c1b4070001c080010d08005770155b9006e080266500373c801e02ada0001608056b101e4bc801208006f7117510803e080875b000274806a080766f00054080de08024190a053c80320ab4a0000c69ee8800060804ccd000644803c0487b401067f4ec80318bbf218000210bd940006bdd6e80022211f2c00320802275011f9080e2080187d103efc80269cc400034cb278c8003c2c8fb0004208001190bcd0c803e03d27000840804a5d000418800c080b30005e080156b0117cc803e71801800d004c398001e080010700f9cc801a0336e8004e0808ebd00577c805208005cf00c6a8802c658c30000c0807415002fa8800c082a3bb0001c0800c0c4e98003c082b4b90004f0803c08187ab000ad8805a0b2424000648a6e8007808033eb004b2880520afb2400021936a0001e08001c9076f048018,
  0x800fad0198e080c0830aa0009008a6ff1000040804c9a1718002c0801bd900c7d0800c7fbfe8001208035d507bfbc800c1ce97c007608015d700d77080b608085ff00079480640210fc00b60801609001690817408010a50181a880c40800427048300821008228550004208078080025f638a9080420800dc735b6bc800e08006a3011950800408341210000d88056026644002a08019db1c9d78800c08003f5069590806008010f101a830836001fa50007008006830032d0800608d559500003c800808000b508002cf03e45d004c080586f000d2c800608010af0028508072082b7510001d4801234ae380038ba135801a4080328d00ab70801006f93000260301ac001e0800443018f0881200800dfd00507883a6080768500edcc80420800a1f0fddb8800c0803b7b04e18080020670dc002e0800af13eb0208030080016702d0c0800c4b769800260801edd00728c8022080653f002088804e061cec0110cd4f0c01ea,
  0x54aec00020ae8500058080004308e620804803303000c89a00c00064c2cb38007e0da76c008408023510568748014cde7540070412a04014a2a2c280096bc4f3c028808002a506bb5c85beac7a60002a1b3edc0048088c441000024802401bd140008080009d026f5480180802cff05980480060801c33002618806643952c003608383000300800ac1004f9080480806011000b8080220800125135ad4806e7f3760000a2d24fc00542780f4000811af44003c0806faf00556480307eac5400640808ab50004d480b410794c004208002ef00f678815808001f30800223048ef900a001cde800323a639c00040801c2d005f4c80960802fc3056280824608014cb00285c80ea0801fbb06282080380809f370073908078080028700854080400375c002e81814d00014032498000a41c4fc000c02109c009e,
  0x62110000ccaebd8001eac816c001e0800047041680801e08006a10191b480100876415000114807808003ad6757ec800e91a30800060801ba702624c8036080ac37000220800a2f6ab400ec08069650167fc802a355de0003c07a4b800044d7960002c08506330002488046080002b1117d480180804f250057848032080146f229568806c39571000a20800397074b24800c10ee2c001c080bcf30018b4800c0802209000f0c801808027af0046d4803802428c00b40a6a1400241686f400160810f510006a8809e07f60c0034080092b01d64c807a028030006046a410007208108df000704831c45e3040194022a0c00041427340506083f00d000038805e5f44a400320802c59002ed8800a080dbcb0015fc8014080689f0002ec80040800fef01ab5c803e4c30b800600daae8001e08075770108ec801c36c354002c08012410010ac801c,
  0x3c5910000c08098f500670880480801e6d004548800e084b8d1000434800a080008b08001df05a8b9005c080095901fae0803408014d506c9d88050657508001209ecb7d0000148016081ce65000138806202eaa4002247ba40003857afd000821a17740050080036dd478e48048082050f000fec815a080642b00352882f40800067323400821208005db00333480ee080024105ca0081d6028c9c00ee26e5a800440800cb5001f708042080387d000914805817a234001e0805f27022980801208006ad01e03c802a08ac48001e08018d90b271c800808302b3000884803c023dd4003408006fd00ee44804418112c004e0322880028087c2a7000048804a080051704ed34805a080a6030002608042081b0e5000ac4802e08001c1009540801208205af00117c801208010f1001068800e08000e3020f1484ba28b438045c01b5d0000e01b7840024080085f0064b4801208054610258e880064c23440006,
  0x80000d19a9108026080c2e30067c4800410ba5c006e07af6001020800a490b7b9c8076039e1000020800a850015f4805a0801e490011a880180801b470053c8802208006df00b73c80923ef2a00036080541903646480220800239017f10810410a7c8004e4451ec00365f2fa000181527b00118042300048c0800b15010b188014082c4d10005c0801c080179f072588804e0ca64400e04a9c44005208000a701c848801e0801d4100e364801a08039bf002d2880f0065608001214494400180800053030cd4807e08000ad10d608804c076ad00068080052904d980803c3f444800cc0819f3f00089080ca080609d00884480e4050e1400200803a1300167c802ed086a8005a0624e40086080008b037238809608000bf02226486909854ec001c2099c40002097eefd00001080400807b5f0006f0804201a1840042080025708004b1007f09000e044c44002e,
  0x806bbd00c21880280800c613c32b88042081417d00023480120800359005d30800c22285801d012722800060374fc002e4f0fb0002c08285d30000f8807c08007730068a0803808f18ef00001080760802d6500fedc806208002570107c08028081e611000690811a080206901c734833e080283105eac080760800e7d23ee0c80444c510c00cc0800bf5003dc480420800bcb0130f0800a0800581009264800e0800fd100388080cad35ef4004a857ae8000a08051b9004914808c08006ad14e2448024507eb400780803199001c648024228d6400404e506400142420bc0022080cee3002c40802a0aa8d4001801b6b4006c2ecf8c002608001fd058b3880e808028c104e4c8800208000fb01ad2c802808015b502c274802c60cecc00ac0dee0403f60c7008025e080bb2d00030c8036645990001e08025e100384c804403fefc003c080307d006b24801e0f4dd80094,
  0x7a4e4002008001070164bc816834b6340186080201101aa28800a3d66bc00d81bebbc003c0bf61c0048080986b0009b4800608001676c44d0800609b4840018d6116c00a2080162500519080123086f4000209a3a8001c08000df038cd0802a080266f03834c810208002e30363488072080014b07c10480b0080015b2c386c804c0811eed0001bc8006080044908025080cc3a015800c20505cc005408049630004048048082a95f00005c80a6080c5950002d0801801faa0009e5a5b3c001625d778000608ec7c700003c80e60811ccb00032081de08003cb49272c8002082dd15000460803c086a325000028802a0831bc10009ac801c2f63f4002c79f0fc001c0e47ec009601ae20004e083407f0007bc815e08037d5070828840808005f3457dc8817808195ef000a38808c08001b703b6908022157e0c001e080022d0839708012064104002608015c119d3c0803c,
  0x801faf00f8288014081ce470005c085b00837aad000060805c080017f0547b8801e03684400300802275000824806675a6c0001c0f5bf8002a02baac001e0800c8313a80880662c2a1c006e08000e305653080420800bc300745c8040490554002a08a108002c7a42e0017e080974300c4a4802a0803b4500057080260805107006f2c8012096ef4d000020802218a464005616d450022202576c00f4631e6c01dcb8ede400120e03480006088a1df00004c803408008db00210c805408189cb000a74802608032d1049280803008ba5830000a080160800a1f006d14804e0800d690012488018080055d002b6880740265c0001c08002dd3093d88174080033d93cf6081340806871001df8825214237c002e08029a1040a588042147f840186080187f002688802494ff2000d4080a7ed00026880300dbcb80036080df7300244c800604c720005e086b8cf0001448030,
  0x1056040024047a5c001c080d217003b64824208000e566364082a6891934002a057260002206e82c006025e50400d4080f40300020c803a08001f3b6fd008018080013901a2b08060083ba490000f08054403c9800300840927000048809204ec5c0010080065b00504c801e0836161000498800e09b5fbf00001c800a086af9900004880020800a7501084c800c95bf4c005808001af0800293009f250054080283f008634801e2e525800181a96e8002c0800a13003fe080100825e9b000300800c4282680018080328d000f48802408006fd06225081a608655250000a4806c08079af00454c8016065ca0000613d004001e0424f800140801979004930802a0ec28400180800d0f004bbc80420f2648004e04b694001640542000c20cb7ec500000481360242100006080017501b51c802a0800827008af08006080127103c9cc8096080052f03a93880c20815d7300010c8136,
  0x8011050015d880500de4d80094080004908002572f409100728b6a94003c16bdd400080ba2e4017e087cfbd0000a8800e080004f080037114ecdd002208002e3092b98801a08566690001e4800a08003e5439560800c08014331520e88032080035906dd4480181eee54001008006499dd3348002030170003c0396c8000acd410c00121eae60005a082ed9f0005dc8018080097771790c803608007611b7e90807278269401fe082893f0003308150080177702c73084705626900018061c00002e0800e210027e48014c9f86c004608012d128545080360542dc002c08027af001124801208259df0000c8804e0805cbd0096348004085798900024c8026041fc800040801c81005fd08026117ee4001e441338003a6c35f4002a080003d3db540802623c3b40054033e2c00060801f8500884080820802f570005dc803e5852c000940a3bd800501439f8035a,
  0x8d5880006080413b00054c8024080232f001284806e080085d010a18800a0800059050334811642daf8011acb24ec0342080011b7cd060827408122270011e8802a0807e67001c7480540800cf14f4fc480200800347161b4c80044064f40024080032b019bcc80300bf5d401640826e4f00058480100800e59003cb480c008150e9000e6480020951c190000208028080024b1d8b3080545164080018025de8003e080254b00383c80060800f7f00113080283a9da000503b6f0000a8080b2fd002b308064080035508003b90050b9000c0806c0500c990805c01be48002a05663c004c082ede9000744801e06b0d00084080269f0032b8803208020400b281bfa0001e0a5b04003e083a1cf0001e8825809c81804f8080b4b5000188800a0804d0f010854803008155d5001ee4803c080013700f2f4802ac8e368001401c2e0000408025ab0009a8801a08014e30014e4804c08002690065f4802a,
  0x801ca30042488018aac77800060801b7f1e077480367a6010001403ce4800424362a4001e0800cbb001c288018080047f00d2388076080f5950024cc809608000fb33b94080c80800f6722213080ca0c8364004e3b7180000c05f62800480802da90865c8802605cccc001008597403e00800e0908346483dc636b6400180800259150cb48006088cb3f0000d8801a08008a502a89c801208001eb00f5e080580800eed02ba7080140801a23085d188012080019100b26480180807d1d005b3c8024080e2bb0023bc80224a5728005608129d9001774805a47307800e2039a140014a42e5c00300411340028154254003267bc580048415d1800e208001f300a5b4802a0b106000b60800b1529404480540800aed03da3c801e02441001421bba0c000c08021a1004494805008002b3008a64812c028f3400f6242e90002208009430065948042,
  0x800d8503a040801c02a618004801a358002618580c004e08020ed04fe7080360829e61000184803a02a630002a08009eb0167dc800e022640001e06316c0022039b40009e080285d0c466c8040097423f00000c80540802a6b000684800e01b5c00106080017500cb94808609d7c8016e08003f12824e482100804c990338e481424c55580236114b6c00220869bff000048801218561c0050355c34000a080258d00522080500f0d00002e857f1c00660804be30034f8803c442320000e1ad974004225c240001e085dd67000064801605f44800600815c8f0003788078080a829006dc880cc081e33b0009f081d604a8f40378bfcb9c000408003a1c49d04804e0a8f9000022ef3640252080022300ca788054043e80000614429c00104bf7140008c86efc00dc0800ab5048d748012154a2800a8,
  0x814dcd00056080720802c810049b480341fa3c40014204f04000c23f26400a608006df03fd98800c19eab000140800f17007aa880180800fd10163d8805e08023f3021dec80060804e670344708014080ca4b0003288004080a85f00afe0805a0801609003cfc803e124df0003608395a50000d4801825021c000c08065fb0005b4800a080052f7d6b08802abf43240038c6895c002a0800259050410800409eb7eb000018806e08003cb02336c807c080028700bf4c803e08072d700020880661af4a400120801777002878800a020904002c08001e700824c803610d0f000720805b19006f94804e04c090000c0811ddd0042c8822e080b7470008d4867c080087100486c802608003739c987880400f3eb800060529740024080166914e02c804a0801d7101c9f08028080014b096900801e226d64000c084493300003c80540823a7100105c803208018eb16f360800a3dd34c00680800599007394807e,
  0x80a40f00d6f8801a1dccb401361a4df800420803b7b00d8cc806c080c5a1000abc806808074ab00025c8160080033d049ecc8006080025f128a90800c3be57800080800de53ea8c88018080998500018880b202e0440020083ca40018797d4c0046aec828001414ce30021c3f2eb801a808754fd0000a88006028b0c00207148b4009a0801f8508ad98809c08b2900194193978011408013f304cae0812a9ae6fc009631ce6001f401f198000c08000d3209fe0800a08033cb00d1c48018081da17000504803006d794004408d0b8f0000148018080199709089c800a0c7b90007e08011050131dc800e35e3b801000800d2110d35880120800665008b148014101d74001e0c79d00010080e70d000f9080d8080730d001e00828a0b638c052c0833ba500008480780803ec901e624803208002e7006ac0804c0322f8009608038e1023eec800e,
  0xcb6a1c01b602cf98014a08210a10000d4808e06cac800300800b23053448800807c3a8000a080c9b50061bc813808032150562bc800c080e76b0019748036213b4000240800d8d62a648801202bddc00060824cc100013880320800ed10037048042080425b001120803c08056e7001a088004080ce65000ba080360804fa500e6f4802402046c01140800ffd000e04808a0800fbb1180b0813413a998025c036bd000081d66c0002e4a2d04002a08006230101d0806e1cc3fc00040df26c007e0800c31002850803664bcb40024080024108002dd00792d03e6729e5000103d79100050080650b000310800401ae38000208116f30013c4801208055850082c0804608006c5006594810a06ec20006c08014e300d0a88076043a1c000c0800611cd284c8006080048109d4588054081b7cd000210819a0c002d900000482c8047d54001402ef9400180805b3d0002ec8046,
  0x8001b753e08080901d1060000e0817bd90000ec801808d19c005208023b10025b0802c5cacf8004c08002a5014b80806008003f165ff4080de0800a810236c48050c6a3b4001eb9475800520806085000264818ccbbbb4004a08116db0013588004081f49f0012f08020080169f08b5108382080152b00500483e4ac76f401d40801c81013944800208d322b00006880720b90740022080445100dcb08008080006112e26080181b5e700030081ff6f0001f08024080bee5003038801808007450589d880060284d40060082aedd00023c8006080121d001400807808002411407d0803a8d69e4003e08435cd0000a0800a08001fd1562c480443de28400780813b2b00228480700801b3b18d38c8026d1d838002a08069d3001cac8016099b580014080d957003040801c4e63a8000208079730019948006052618000a47f04c010808000a768feec81b802157403cc0805c0f00257c803c,
  0xb8c6380060080013702848880540892f2900003080180802bcd000ba0803808017cb19a710818c02e978024c24c580002a245734001608004439318008056085a90500002c807008000ef019e24803e0801aab0046b8802e0801615004284804808006fb02efa4807208004e1008268804e49dd8400e608092f30031c0800a0ca7dc0312b8e2e800a208006a306c714800e080545f00a738801c0800d03004f5080020801db3031b44803c0e18440088080143b007134807a08011d70674b080820f6a5c005a2edef8001401abf0007602621400b408000e50a512c801817ab1c004a086eae300008880160802e19016f4480bc0800e6b00102480ba0801b05000860821008002690cfd4081f20802cef00c83c805808006a19f96848014080023308004c7007f3d0004036954001e080042792dfc08038080296f096dd0840208048a1011ad4800410e5f400783d2c6c0014480254000a01f488000c,
  0x8077f300084c804a23d328000c09e000001008000b52af120801208e1dc006608001c108004c101b7b1000c442bd800a2080890900138c80600bd7a400020800e7d02e690801601e2ac003608191dd0025c8803808073ab00eb588060b7d47800160805a130008f4814a09da28010a0420ec017208035c3000f3080f0082b89d000210835408008db00f70880cc080019946431080720722ac0042080a321001098800ec0d97c003408179fb00191480a802607c018c0800481045d8c8024023a3c007a08001757b6ee0805882f5f0000e6b0164001e363c68005a10000a3132c7c803c0801bd7104bb480240800065080012514030d003051611c003438f34c00329e90f8005a2fca4c00120818ca10005608010080008b09db0080b0084458d000320800c08ae68001e08002330085948016be5de0006e0800ed507b134808a0816897000250835a08f15010000148022,
  0x8001fd01f67483ea6afe7801bc08013d9000ba0802c01f618005a206cec000401b02400440983ea5000014802a1bc0d0000c0800287008ee8802438cb10001808004270e54e080c608015b5001804802e8d7788003808008830d0768807605070c0084080f865001bcc81aa0800683357780808608068c500122c801808317c0046145368001806c258003c029c1002726425b40018081315d003efc80120fefd8005808006110033d8806004a568002c02fe1000480803775006680800c08002ab0542d8845608006a102d14c802a0198c8002290339c0024080019137f28480320a523af00000880040800be107e1b080c0080215f001b3080120800eb700131480ea08006173f7908803c0803af3012d808020082da03000340804008001d300a2c081a60804f75004d4481260e3ba80012080c99d00019480c0083383f00007480f00814f39002614805e0801e25025728801e,
  0x8017f5003fe48060081f11100060c80384e69d400040804aef00039c800608001d3012ed0800808015cd025840800454e2f80030080017501fe78806808027e300074880361176ec0042089768009c0809bcf0003208090071740020e080d96d0016bc81740800bb97c50b48534082626300006c805a069660000e29a37c003608031c7001678801eadb6fc00a62d2bb0001e080170900476480027ded30008208003b9005154800e023b30001040551000200802353002830804e0202c400400800265048f9c802c08060df007054802a080062300a2f880640800239020940802c0817239002618817221bdfc00240800d8153eb0c80500802b5507277c801e08002931027a0804608007cf00792c803c080014b08002cf01fcd500144f612c00c678191800546eeb8000d00805ddd0010e0802c0aff18002898fd1800321e86a400420800b3f2444b0803402ca18007e,
  0x1d69400929b4fb0001608002510f8634802a0800bdd087d50804e5a3c24001e0894583000018802448b730000c0833f290004388020032678001c08000e9012c0080720800a810045cc801e0800595db01e0800808015970121308028108a80030808000971a2e508016108024000219f4c0003c08dad29000058802a02869c006a4e5520029408000ad08005e70351d9033c062d00006601e21c00660800053070a888096080035b03fabc802a063c48004e8e761c00060912c000200801855001900804801f1b00030735730005a08011590015a48018080891100e44c806c11296400940801d89029d9c80c608e02000fe390ba4000608091f300234880600890e410000688064080010f06c8d0817a02e17c021808016e100b5648226080026b049560802a080001f08000bf0fcc254002d21118008a0800f43001cfc8054034c7c0054080422f00970c8028,
  0x825fc90001d88078082a2a5000088801e028484001e0805c0b0003108048080010f0da4408094080dded0004088002ad23c400d00817e8b0005048032245750001c21b718002c086f0000180802b3301721080720802a010675f4801c08029ab0005dc800c0802b69022914801a120e68004208002bd00a9fc800a080229f0012f080ba0825939000384809e080071f00e2a081ce08d134d00008c803409b584900000c806205520801541a53b002960800853003334807802512c002e020ce8003601c71c0020081af5f0009a4801083c37c00200848f6500003480060801609007fa080640800d5527cb288230067a180156080014b0544ac801208308ab0001888046080b40b00ae3c800608d8c7100003080b401b25800089992a80016a935b4000615d5600066080283100933c8060080002b3a217480aa0800e5715aa008294080629f001af8827c08ffca1000020803c47a908000a,
  0x801d63003bc4806e08003b3056b3084ba12465c018814ec9c00120800ce53dcc28800c08039a1012010802a374f14000a832e48001e0804ffd02741480240525e400120e310000141cbc08007c14f5e0000c080095900b5f880f00801aad0418f88068019ce80016080264b00f74480b4a619f4015e080283d0068d8802808250db0009d880300891a0900010880320801a7b029a34801e08001c10538e8806472a41003265be7dc002e057738000c080260b000930806212a5ac013e0806c83011ef0809a1423440014082535700007c80587047fc0062bf486000ba0801c3d002b1c81fc08003970054fc8152084e59b00005080040899b6b0000188060082ae5d00007880367dbfec00240e84f4001208002a15886f08014080187f00698880a29feffc000c08003710b5b64802e24477001ec0800dfd03c258839c1d79c00014080b8070019a88030,
  0x8022f7008d7c81561b7e400028080c0f10001b0802008131290000d0804c080d523000438801408000bf05bc708022873edc00120843b0b0001f8800608008210057848038082c5090000bc80420800a63005ed88070475f38000c16bf9000060802f830005dc806e040da8003a080020b0800283011ed50084,
]

theorem S0 : RSFrame.seg 52065250000000 52065250998074 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400405455114514555504454414554505555555554551555455555555554555551555551551551555555555555555455515515555555515555555555555455555555555555555555555555555555555555555555555555555555515515555555455555555555555555555455555551555555555555555555555555555555555555555555551555555555555551555555555155555555555555555551555555555555551555555555555555555555555555555555555455555554555555455555555555555555555455555555555555551555555555555551555555555555455555555555555555555555555555555555555554555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065249991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52065250000000 52065251000000 52065250998074 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400405455114514555504454414554505555555554551555455555555554555551555551551551555555555555555455515515555555515555555555555455555555555555555555555555555555555555555555555555555555515515555555455555555555555555555455555551555555555555555555555555555555555555555555551555555555555551555555555155555555555555555551555555555555551555555555555555555555555555555555555455555554555555455555555555555555555455555555555555551555555555555551555555555555455555555555555555555555555555555555555554555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065250 * 1000000 ≤ n → n < 52065251 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065250000000 52065249991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065250 <= b) (hhi : b < 52065251) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065250 52065251 RSData.cov b hb hlo hhi
