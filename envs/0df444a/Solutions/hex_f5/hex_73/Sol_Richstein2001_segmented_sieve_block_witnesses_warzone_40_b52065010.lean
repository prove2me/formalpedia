-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065010
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:18.655451+00:00
-- url     : https://prove2.me/submissions/ac53940e-1f17-4246-95bc-903abcbfd0e1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065010. Every even n in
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
  0x190f3c001c081cfe50003b48014085a57100020c8016031bf0003c0800293553ae8802c080071f0c16a08010080003b08000b503cb41003e0ad8dc001c08ee95100003c800808000e508001190152bd000608002cf008a10800a080aceb00045c8060786324001408039af0007e4808409ee7c0006080091d006260800a080215f06780c802a0808495011d78801808027c1002d1880da077824017a08e120011a0807e55003d648670080c763003174806e08000ef08002d701e7d1001201cf7c000a08059e900184880425a12240038071e6c00462caa38008630dd0c001008001510bb0bc800e0800095023390800409eb98002aac821c00141134ec006c092abb300002c806a085f9110001808012063f6c00120800985a10658803c080086903354080141c7848001208014cb015524804608003c7006858803eacdbf400220804255001788801e080035fc9b94c802c03bd0400e8022fec15e6,
  0x80c04700014080180815529000a10803c0801ead003f08806472d0500036080e2870022bc80fc67311c014a08007132f8668804853bb1800381cf6180028080079d48f708802027170800360cabf400468aab30001e080094d007e24802c0800b29010a84807c080464300503480c63042d8014a25ecfc0110147a6400e81d72f403f00800a8b040c1480c8036034004e4a1848001c02991000020b0e64001e08ac50000c080c829000c88800607049c008808012d102e53c8038080277f01dc5480043a3d64006c0800515080055d003abd002a08002dd006708810a08bad1b00008c80c6081c14500012880c40800841003f30801a08002f5080033500652d0012089148100006880465d7f440002080008321d83880ae01bebc001008004fd04d01c801e0800b8d386fd0802608033fd001c948022be2000070808043a502865080240856f8000e0800b51182bc480a8,
  0x8010870073508030029d3000600800115065010802c0800f4300cc68804011ad9800bc08000c7041b4080de0800ce5002a0480640a8e06700000c80560809c5f00c11080b4164f7801da23ae2c030c085709d00031481c0542694002c080448f0094dc805e12763800026f1ef40028080833500650480120801ec515be508048080008902bd40800808faa6500001081ae029b8c0060027a2c003008008530085bc8020964cb40046080095f00757880120805449003dd4805c53383400120ba758002e18344401f40219a400461f65480054080733d018d50809809ba40003a02d444005c08f006500004c800a020e800006080253d00f744809018813c00c80ff25c05f408013ff291df480220803347001098800808097b1001d38800ac7e4bc0080080ac7f0005e4800c01c55c00180ec114004c0812a73002364801e0800685182a18808c,
  0x80253100605c805e0800b4706421880620803991011c9c80c65917d800280932580020080009d08000b307c359003001c32802700801c550c00c8834e08000e33a57fc82207632e4004247017800140800c4158d8308028080336b000ba0802a08014e7167754807a059518003408000f12a5f1080080804c9300232080844ecb38004671289c001e1766d000c8020180001c081ac470001088020081a737000338803608003fd004624801008001bb0201b48024080002f0bb56c80141b0a940016081659500222080020544dc00102b410c0018080b7d3009fcc80600d60ec0090041d6c008a9afae8039094fa28019a080010101f85c82a4080018d98673c8096080019907f710800c08053fb00298880d4d5bcb0003c0e64580012045cd4005a02ec40003c06f458007e75de040004085a7bb000054800208183b900164080462eb39c0042,
  0x800a99026da88066080266f03915c82c4082561300009c808c080185508da0c814a08004e1080058f006b19033a20387400140330140004080002b0fd164800608000fb080051700f4f900740802ddf00127080727633f400220374e80132080035908ea6480869aa9d8005e51a47c002403e5d40014080103f4c9b5c800415e5a40032242da000244f0fb800241467d00040060b70000c080060d0383888098a291b8002e0801aad00aaf480060800313004da08042298ca4008604769001a4070078001e24ebb4014e11e65004e208049370437a4804808043eb001e64808208007b50021488032080c7570010f480c6392db80018082ea2d00029880161b3b4c000e08024cb0ab2f080220928bc000c080020b28e48c80aa080017f026c808028080035f03b6d0801e082453900009c80060b137800e60801115001e8c800408ab1c00729989d0006e,
  0x81b18100014880420c0b740036078e9800660800cb503e4f4801e083f9c700050080400800061080023b051481001807cf50004204ce9c00785d0e7c001808009d9532e6c8096a2f180001e0800265080083f008ba5001e08000ef0112988110096c12f000028803c0807271001e508040080263500b610805008002d70224508058078de00038080036d0445d08084082f40d000898803c08007e11f9cd082580dc000002808066310004b0800e084d80d0001fc80967bfe6800c6119da4027c14019400040987b4005a08000e9055338808c0800059080015d075131000c087a947000038801014a168002a0800313015b04806c080010108004e1010f2d001298dbe8006608027730085d4805006953c00ac0800ad94a9184807808007cd04bbc4801e080afbb00442880601614480018363f78000208003a10071e4803c08008f5007edc800a068ce800aa02ba24005a1b60b000b408627bb0001a88040,
  0x267f240044034bc4001e08003b90213d0802808178c90011408042099d440014080811d000b8c805a081a4c70002208016080134f002724804e08071f5002d48801e2246ac001a0bb2080010793218003c145230001205f91c001e0415b00002080022d08002870637f5001c72f684005408010af028df480500595ac0034084f42100020480060406c8007208001373d34f480ce0d874805520801ae301c94c802a08f9c000880800a1f007170805a0800191080026b0300fd005c88277c003a08f070005408092830013c88078bfc7480074080388f02aad08022080118101e324806e0800125035d70c07208004ff1dbfcc802e66da7000da54ac0c000608004fd014fb0800a0943f1500000c800c08005c939329480fe0800eb9006ae8800405520000540800fa3002208806c08002570d9f8083ae02181c02f008004d502149c809a0851637000030801a225bd40072,
  0x80597b000ad0800c0966cb7000028800a08001370afc44801408024c5011e54800c4330cc00120810e2b000140800a080580f015edc80861e292000100800eef5a69008008066d90000a080420500071480421e0b58001408ff50009a03a89c023c0803941002594858637e5b800f00800d3d09c3488050044cf80058080075701e048805666ef3c0016080009d0647d0800c080563901d898801e0802b7b009c84803c08005cf00c894805614f0f8000408bffff0000308030080dc270002d0802ad0d6dc0020124b04003c08003d705c0ec80780346c400300243640012023230000a080ab0100be14802a0800c950038288042080125f06a0d4800c0802da10099fc8018081855300135c80560801c81001450801c0800593038e98806008109db0021788050080d4f50007e88144080421f00169082a00806c8f006ef085945abd68002808002b308004c1005599000e17ea8400161ef930001e,
  0x801e0100199c804c080161b000edc80240ed534001878306c002a0bd510006c5b537800140802719002f508022404a9c0134029af4002243a0a00062080022d020944800c080616f00388c80d608a8a21000048845008086750004f8835008000c702e1088058d2c2e8002008000d3041438801e080e8370002448046080159100c120802006fee000ac080010108001cd054c79002608086a7006344803005873c0018ace8fc0046095d60002ca0c2f8003c088be290001108016080c325003d2c8036082d0ef0000d880720803ffd005b74800c08000a78e9dc480e411d14402ca13ad600030080295d0102c08086bdb5040036020458001e083f03b0002148018020824008408002ab1828fc8004035d9c002408034ff07df048116084454b00036880e81a9598020c166db000b41268680142080576d000b04804e2abc88007e082f9ed0003e4800e,
  0x800cb3592338805c08007c901d80080ac08009492d6b88802c1804f0000608002332cd8ec804c0f684c00780899a8700003c801808004d5003eac8014475ce4000a0800419008fd0801e08e926300006c80422159d0001208000c5012c0c81289841c4006a080041b040998800e0805e8500ea64802834a82c00380802c0f002954810c0807225001a9480b60801e0b002878817e03b64c01a04e062c00e20801fe71603f880120812b2300018c802a06f15000121d13cc009e0800c89002530800a1396ec00260800d1f0025108042d023640012080d12d0008d880427811240042340000001e0806d3900040c802208568000920800a5707797480cc0369c4019c088990b00003c84d608000e3011ae0800cb25ae80036080321d01532c80060433f0003408113bd0002e88066100015101f08c80120800377080042700dd5900200801d7d027a28800a0801edd006894804e08073e700193880aa,
  0x8020e700abb481320800c2f07474880c8100001db70db880480802d1f0038c8803a08097eb0017ac801e098d78000e0815c19000e0c802e080108541e7408008080650b008170800a01bb4c000c080cbb9001fa4802c08006851448cc80060824fbb000fa0805a019c6c000420210402c4080006b0800125164c05002608000970257b080041972680008084987f00030880160802c9f00a8b4802c0804bdd001634824a08000495e78e080129a2ffc015ec2c600015408025f70150d8806e080698901c094804208007f733660881300335e800060807d8f00b82c80361a42a0005a0234fc00080801d090054c48030080024b2556c4803c0c88a29000004800699c788001c080028d39354080d40a4ac3d00000883160801183003bac8024080382101b0e48048086b903000204800c0804c61000f84803233003800b408005f3157ab0803a0a827c00080823d770008d4805e01ed50011c080404300063880de4bd37c0262,
  0x800e9b10e1f482d008035e700ca948022105cf000140800745001eb88022112af40032a039c00034080118d19da488030c2068800540801349018930801202b8cc00120803b53006078802a08004cd061b84800c9eb9740038080374f0022f4802203d308008c08000a704e410804c227ef801a00804b59000aa8803608218ed0002a480060c38000114080e8e50011f881a2081ef25000144802401c614013a0a26723000008843c0fff60012c0b84b8001a0ba14c00340805c6f0006cc802c0800edb00859c8010975dec001e0801e01003048805c05990000060f4dcc0028083981500039c800610a958001a080041b06dcf4809608006a10021e8803602747c007e088887f00005080460800b6509cb948078080f925000654808a0816403002dc08290075460003c08a45df0000b8811e0800cfb00b7fc8152023ab80004080004f06b6408062060f040388,
  0x80135d11d61880180967980032080125f00c1b480122aae1000b408011a5006f08801e9fee7c0094029cac00321a4140008401dcd803ca08027a701c38c8026080085902a7d8800c080453103fec0808207cd4c001a26d8a800280426180020083dc55000118806c0847c450001608078168a70000603a7a4000408000f1054ec4801a080034701db188004081f9fd0004e0802a08005cb099f848072080f91d0003a88024080050300b9a0811008001bb0a3240808a0745cc01ba09b8359000018825a08001d3d2d0c4805e13660800de6643ec000e08772b70000d0807e14a1f400760803b0301c158800e09ddec0046672c60002003fee0009a2b245c00c0081da6d000744820c04c94c01443d3f0c00400b244c007e0800ae5004d1080142191d80010186648000e080199300558480787bd984039a08007730435a880aa,
  0x117fcc001a048d28000495ddb000300804ac5012090813e069d5c0428083f82900041c808a08003fd08fe90801c1b6a98002a01a4fc00c00800679002ed480900831b2b0006e480365bf18800440808d9b003c508030083f22f00029080540800cb3013fb8802a31a66c00240802dc5001d74803a0ad268001408001d3022130802a03221c00400806dc300032480541804a4004808122750001a481e82e50d4000608025cf0007288022080363500195c803e34afa8054408016a901bd80810e0803491005d3c8092096940001e0806d7b0013fc80241f5004001c080046909c2f480e60800815088dc88010088f8c10000d880420802a73032604800204f91000100cf15000360800515003d8c800c08013bb003324806ebe01b0001c0800c9100af388030144b28000e084480d00005c80120800805128858803a02628c0044a39cb403100801bef05547c817a,
  0x9ddab500001880c60802f4101124480208b5d9c01f80248440334080065300a0bc82be1b2cb8004a0b85553000004804e081c5ad0005a8801008c20ff000018802a071034002a08003d100e19080980816b7d000e208088517110001406a658001608011154244648006556890001808006b9004c80810a019a24003608098bf010300803c0800595005af88060080004f070ca880f60818c9b00230c802e0800529024180803608372250003e4800623a25800620800d3d001f4c802a94d770002a08399dd00023c850a14196800340809e6f00042080aabf6f74005a0e23b800461ad8c40012080008906b2c88006207ad400cc03764400ce176f18000608680c0004bfe32c007e0841ef70002e88054789390001865d840008a0806283002904801e080cc610002d080500801517196a90805a080397d039d6481ce081397b00010081b00821727001160800a,
  0x800b234997908016856344053a08002bdbe0a7083680804fff00050080840802195000f68803c258080000a5a16a400240953f4001e0802a010054788018080082701564880423dec24002a080002508002cf0691e1000204b56c001e025a60000c0b084800220424ec00060804ee90256f8803808003fd009218802a08000c1080037703c645001e080403f025e98806c0800a31009ce0804e08004091b08a48072113860001c08001390800277024799000c04bbd0001a99f044000c1357f4000c218c1400520808cad011a18803808002872f4fb883caaff01402d80806109004dfc80042a6e640002080058f3bc70880221073ac000e01d288006403e82000384864f0001004a250003c041a480026080a0f300952c804601cbc00008080a72300019080c00db070007e0800ae75e4cfc80180800851264b44803a0801345000e108048080010726d000800c,
  0x816bcd001a888288142d58004802db58001813d478000c0f7440000e079b74008808001c11e53ac803005a7ec002008015b5000adc801e0b31c8001c08008e102a60080140812211000218801608043a5007cec80020800be1056eb88076080061100684c8014080009706ea64800a08001eb009d80800e196ad4006c0bbf64004220d688004c046ad0004a1000373010bac8042cf317800302c79e8007e080259701244c87a20b6e9800060803ca7000bac805604180000060fe704001208015052599d0802a0803b2103983c8012080078b006c88802e080ec4d00033c80120813427003528800c0800b034a454080060801a03001464807a08003a100e8c08006020d7c006020e124001008001a3089cc48030082121100018c8032019db0008408002ab04df088036080188510762c8082080061f1548d8803622019400b4a97ebc002a0800853006bd08080,
  0x65138800347267800062080e3c90004dc80ca0800f7f00151880307f8fd800720363cc006c08003550c09cc804401d4040042100002b1453008010080022d024720802a0bf67c00200cd1bc001e09775bd000010802208073e500d3ec802a03739801220800241080024b01f93d009a04b60004c20515dc0006037cb0006808006410651208156094284700002c801208303bf0005b0803012f25000660800665005fe4804c080265300147c800206317800b408244d30000a080361875d4008808013af00648c801208002c51a9400807a0808785011c24801808b69d700004480301bcae40070080244100b54480060801655000a50800805c380006a1e711c001408002cf1ec9bc801c079254000835afac001c0800133090aa4802408004eb00f9b4802c1466a400e854441c002c0812c470002a480c6080014b08001fd1010f1008208022f7018924857e08002e30462b080c4,
  0xae3b4003892a8ec003a91017000b602164c00460802d65002aa8801208001d30685bc80180800cb30016a4800c02f754004e08027e3007b3080240801fa506d248807e0804c8d003234801e0994500018080214f027a80800c08024b5001ba880200841adf00003880520801acf00435c806008000a302bd7c802604da8801e01efa88021609418db00002c801602c1600018b2251000565422dc0030a6bd0c004622a4d8000608303a300077480181b8b4400060419d0005408079ab0009a8806c08004ff007cb082120803cdd0015f482ce08049550059d0806012597000e6077414002897b75c0008080048b2d554c80280801a2108b4dc80200803d910006ac8018097e5c002408001af01c87480fa019c6800080808c0b004b588136080018503c66c80e6089ebe500002081c203a774001607af700006c49e240032082c8730008c0806c,
  0x8016af0041b88020080063d00306880540369d0000408000ef0800115091129001408005db0044e080a008012b5275ca080a807887000c65e2b0400ae08001c10800551011629000808007090818a8801811a2a80094081267f000900801e06d1ac000808004bd105d9c801e01c688000c080160f0023e0800ccd2a280010080958005003f1d8001605f97c0102080157f0017e8822808457870001c8851e0b3e6400120803be1000e388012080b48b000254800c794f14000408048cd00672c801208000653c98408006080078b0145ec804a08068390059e0803040b8c0015c535648002a621ca4001c08001af0487a480325e16a8001e08042e300041c802e0d95000072080187f0750fc800608bba3b000030804e080087100f6e4808a080018501da60813e0812e9f0001d480b608003b90e9f98802a080015168de9c830c2d843402dcc045c4001c04ee64000808010f100422c807c,
  0x8010210049448050048eec006419e4ec0056b560d00304089a6ed000018800c08015c50058b0800808019150056c0804c044538010a0800eef2a7dfc842a080291100384080263af3dc0018080ae4900019c80060805fa10057e88052425a5400440805b250004b480040807c690024848006080022302824880489ac9c8002a080089f00261c800208007e10021b080180800409245e60802a74d31c00700800233224e2c804e0800065080008b0d0e3100e6080010d071174809a60cc9000304aead0001a080c181000214801e22a14000181a999001180740a0005c15d6e801800b9248004608002870800737005ebd0060025f1400060e8cb0002608005fb5c0fec801608019330467588018080045500a008806275332c001c06b7240392506188026808008ef0028c8810e041b2c00300800bb902721c8036ae32d000380801d9f003aa080c0100007122baa08034,
  0x802ba3005758806408002511898408068081a97b0000b0805437ce38006a22e5f40150080352d02fd3c807209e91000260811c170010e480580556a400e60803e09017908802a5d32b4008808002f974427c80ce037568007e02a904001e0806c550050f080360800b1b0047b4801e0ab6e8012608000b50eb6fc800408132eb00390c800c0800f53062a24801a08002a513aee88018080055100a558803cc1e500009c0fae38001e08138430001f48040aeb4b400740810645000794801c4b852c00381fff84002808036d1001944828408062d500a3f4807c08039b300d02c805a080658f00748881ac0803b5300122080d6083596f000264804408292b5000d04801e080110b08429080780807bfd010b4080121dd2ec001c0800a85001ddc80480800b2900576c800c0e32a4009ecb9a80009408017f500a6f8803208002ef010f4c80be0c4d58004a080401b00103c804c080443b02ce748024,
  0x4763f4004208001751e1a4080900806403016b60813208003cb04e714800e0815335001420801e0802f41050e348012088bd4d000040800602d9ac006a08676000541b1d58000605f2140068080119b12259c807c08843830000e4805c07d0e40018a96b4400040800065080035503a6bd002a0814cd1000420810a35a41c0064080007f865d1c800c36e9c4000208003fba8c548804e080109d001cdc802a0bbf88037608014e317cc1c80aa0800cf10d1038801e080e0d70048bc82ac46b724012c0c2de590000048006080004f04d08080400800ce50a71008056080040702416c805444d8d4002408351430002bc80761e5d78000c0fb22000360801ecb009a148132447870000c08012470022688012080010d2235e480d4081cf850000bc80a00802987000774815e08008412a457080700802f090225308294080047f005ce8816206aa34002a0812e77000c30806e01ae64001e0805f7b00efd88078,
  0x82051f000278804e090c841000014805808160550000e480060638a0009006048000920800b650fa634803c0805e4500811c809608117130001a88072103d3c0022080092300b9d080120804847003174802a7386480012080008b042234801201f9b000b02377f001321237ac01600800ab507c92c82f604d6200294082118001816fb88001c0800b3f019b30801e7c01c40030080d141004074809e080179b001fa8804c080148d039ae0801e067284000e080536301f268800a08005291b4cbc80060816a95000fd880780c6cd800363bd6e4008608005cb60fc80804c080033b008f28805413284000480801b650886b08012086216d0001ec80241ae38c007404a7c4001e35eba000100809f7d004b00806c03cc1801760802113153b0c856ad6226800e22d17c40006080038b080044f006e29002a03b0340030134ebc003e0804e8500d8988052,
  0x806c3101dbe880106a01e800682a01d8010e080229100db5c816e081d9330000b080600800e95002410801e0800d8b00fd3c804cc7ebc4020608002bd0ac250805e490c2c00666c3c1800fe06ad8c038804d16c000c06594c001e08013450026b880504c887800220822aed000174801e01bd08002c01b6100058b117a0000e080183b009e3c8022080210d0c4c8080560c3d24003a0801271002a6081b008000470378008114b2f818000e0252ac005a080416500044880d20fa9f4005412c73400dc0801855000b1c800208000e90ccb0080ae2ec3ac000a08010030046b080ae080010d080014b035c7d001a080136701c6008040080008b05a4808032025f04002a03e788003c08025b10065908012080c4330001fc802a455c1800360800ed503c01c805a01d8d8003c0223c0001e04ca3c00584664c400a8081411f000a8c8386,
  0x8053b90009b0814a0806b1100b05482c4080e6bd00118c8492080254f00245080040810123000d68801a0941d190000348052080071f0f40b0802003d6f000100801e01005f10802a0806df7000294803e070f000058087806b0000f0803608005810c7f8c80680805fb3003cac8018082ef79000644803c0800ec300ae44802808004430101ac809c080042d00624c800c0d6704000c02f55c000c080005902cf94803c1cbb340054086f5d500002480aa72f98800340800709119040805408211f70000d88072042294001481efbc002aaac00800820800115080017f028e9d008a1fa160001a4e9fdc003a04c638005c08000d31510c080d008005d52be7e0833612a88402420802a97001e70806a0801ea110ed748002080003d0ddd38803a03c714009c6266f4001a08001190c0148800a0807fcf001644802cae4b3400580815443000fe48014080121f2c59648010a2f29400025e7270000c,
  0x84c03300031482860237c000c87e9e30000a08005d50064a4801a0255f8002a0f665c00a62fc4d80032050eb400d60802351000dc88006d15dc4000c08020c5000a8c801e081819d0026e88032080098512686c800c08004bd1057dc801e081d8f90000e0802808010af171750807e11b74c00481e2094006e0800a5763ed688076109d1c002481114c000e2c04b800486e4d580288288998025208001cf6155cc82a4080122300303c800c3afee400f00800067097a7c80200c01e630000048028080121d01db2c80480800373b7c8c480140559fc0022109d5800aa826e4c00ae044488001e3cadb40016080009d063870801203174c0024b73abc0018063a5c0014080030112d4fc805a08040b1005698802807baf8002a080406700801c80303750fc003808004eb00b1ac80340447b4008408024f5003f6c8062,
  0x663bc00e27e3ca800a4110ba000c0080003b080033705df2100300809f770005c080346706380378080032b01e8b880140803059024ec0800408214ff0000a8803808000a71f1f1880420806703001dbc807e08016f9002ff880160806b3900267c800801cdcc00164936e0000808001370115d08244080f653002328806c08007eb929970805c0a5de8037c8e3ec000320801639038134800a0800ce31f9e1880061e222c003c08054eb0013a4806801fa5c000608007ed351a188018080017503e85880100800da3078138802c0806e290002c0804c080296f009a98802c62bc1000120805387028744828c1e090c0002598e1000361fce8c000a08023b10076b0803c2ce7e8009c08003d73730e08072023754002c1c5bb4004831dbdc00060268b8005e1fdd9c002612e200003416720800305d0498008a0a2d8c00a208c83c300006084ca,
  0x80be2700019880cc08002779af7a0801a056864003606fbc000160437c4003202c8300016094a7c00080800e6b1b128c802a31a02000480800cf10b8bb080cc080ab05000fb8809c103b400060080315d002f80801c080118d09ad88800e531134003c03de2c001c08030370487ec80620804dc9001d1880422733a4004208010790034d080360803745017e34807e08058c1000d488160080028d009e5883b6051bec0166173a90001e0b322c00020a0ed00060080d655000a10800602db2400820221400006080c34f00047480ea080048100ada0802c080089b003d788004080421f002700808c08039ef00e22880060801a7d00554c803c2bb67c00180806727000454801e870aa8003a080017502d384803608006fd9d8048804e611a5401e0a4b56c0066080246b0035d0813a0800eef007f0c813c08056390027b48006080063d0025f880144c53100012,
  0x8001cf28d31080740c3c38001608003d7025d64809608003a9015db08002194314002450dd24003607b488001c2355000048080150534e87080420879597000084801a05b8f800ee08002bd4e67bc80f204f208015c0801cb5007b40813208007cf46063c83e4afd3d4013e0804d8d00a9e880060801517000e2c80b8080eb810002dc8030c9ef6400089e58ec002201cb18000c0803c9700141080320839a4008804329c0044081d25d00007c802e08056d500406880789be2a8004a6166fc00ba080016f087d0080b208021950088d48026041d7000220804ffd0193bc80ba80eff8005c08001bb0702a0800a080905300c7448074080a0b500a42c80340804e850013ec8234457bfc004a080c8000be08010fd0057fc83f6a378c8024c08030cb000780800c080188f006a98807a398ccc001209c06fd00001080240a6948005e08004c708006df002ff5002a,
  0x81001b0010e0805001bd0000040bd6d80024080018d0582f0805a08039950016bc805c087667b0000c4802a080074b2b16b0807c054918003808000e532bdf880b808030e5000f18806808013c30068488034310e60002c066fb800064847ec00240810e170038cc801c0800dc7006d2c805a082b193000d08805a0803dcf00464482e41f03dc05b608023ef03f6608008182570003c08075f50056488046080031d0800515012c2500189a4cac0002827ba8000a080144d000c54801a08001250d47b0805e16dc64000808030c7015efc8006084b0d100014880606d0eb8001e1a34640114089d843000064802a08000f1080023303478100101000035a865a0800c0801ba70017e8801e0813faf0005dc804e0a1c10002a080045d0205bc800ecf560000283c26d0007408423801bc081302b00013082fe080001f6c8f04803e1092280094053bb0002a10c9ec002a5bdfe8006c,
  0x800c5b00b0b8801203090c004208009e30189f080800805a670003108070697230007e15732c003c372e7c0036042c30009e05784400760800ae793c0d880e40800017080006132c4010032b663bc038430916c011aa6c66003fc0800277041b18801e081d093000dfc80480806869001e5c800a1b5c28006642684c00725b261800660807af90023dc800218a7480046074a840006080b173007d10800602409c0078080098903c1d4800820672c003004d224004e095ae800040800aed2e39e0808a0800df30afdac801e08000c7080014b012ed100180254a00032080033b063b44801c080169301f86c800c08001250d0cbc801a0808180028080083f3d0c9880200805da9000958806a08005516f942c803c0802ccb00c8948048827a6c00840805d5b001e5480620800101afe4c0808208040b101ea8c830e0803bc3023c20828c08001198ae628820c080392500337080e8,
  0x81192f0001e0804eb1c74401085cf844022e037ed8005c080008908001cf098ea10010086a9cf0000c0803e0a1a9ab000014801608039af00fb28805a08097f70004a480020802027005860804268313400900f942400e23a1808008c08008e90028a080340800d3d0db9a8808a080277f0380f48032023500000a080139d09531c80a81ef68400e60800f4d0236f0804c08003f1008dd880a8798f1800a810e9d8002a08024d701938c800232944000ae0303ec00cc082554d00016c808a03c1180022070ca40060256764002c0801f7b0069d480360804e7900065083fc0800e170155788108381ef8007608013bb00a794808c0802fd1005f14802208068bd0210608032081012700352480641dcdcc00420806cf5000c30802a0861db70000cc800c080160f05cebc801a2a5f300064229ea8001808005db2244d88018048ca8012e55f154002a0800115181dc880d0,
  0x1422cc042e94ed30005808000a70221a080180800107275bb0801a082085d00008c801c0800fbb0f75848056080f48b00012880540800c5b0030108018062f0000580802c410165308096080972500acbc8062081d7730004a0804008094a5001020809202170c00e2080002f05194880a81505e800ba080177b0022d481101be0a4002a310340000a08018f50031d481ca182608008abb75b4049807499c002e080102b01bcd880363930fc000e21cd10001e081228d00043c8024608e9c009c02d49c00220800065080006b715b910038238e80000a080160714c4cc801e036510002a029304006c0801999013ca480663a8dc8006c08035e701ffe0813a082b3cd0000ec801c6197dc0084080109d0c8d9c80441d9ddc01fe0865bcf00005881cc080035b00a95080020803023003db4805e0832fed0005d080b0081089d000a3081fcb54c88005608038530076948016,
  0xca59c012889e7d401de080c1e70064f8800c08151cd0000f08062080c491001bd480100801cb7076fec8078080b03f0001bc808c0802be7031b9480223ef5200002080004908000c571c925007c27f47402f611e418000c0972a0003a15117c00300800a4902376c8020081f111000cc4803c080022d8662ac80340800241006bdc80ba08087f700ecb8800e04139c0022117048003208055a9001ae4828202b930016808013f91572a080e4080dc7b000d1880a008000e508001070145f90054080352d00e550803008009250384f0801e08093c7000384800c080049d06153c808a11c088000e0800dc911b7e4801e08002ef080060d007191001018beb0004e042e4c00020800cb90d10b08028080069d05dfc0802a0802c8100e7b480329e3188002a083fdbb00014c80b20800061053a90806c0800067324588807203df4400900802f2701272c803208027b305cb1080fa039f0c0024025efc00aa214180012a,
  0x8000df037f50817605137c023408003b99c8914822c06351c025208795170000c080181f4fd000440800239008ae8805808002ab068fb88006080595d00a98c80060800f5907c740800e13e3940028080021d013bfc80b40800c8318fa148006086df390001e0802c59f2a80022019cd40032115ba0005a08014e314a6d4813808017f302e9b4807c0800ceb010e0c815e080010f0d5b48835809760800080401f800040802fc304e6c0803808001f30246508018080006708000ad102221002a04998400f0082b1110000bc80c40800e1d2f5fbc800808721610000ac802a08008a521598081020f5ca40226212e5000181875000008080025f05203080042bae3800540823b3f0000c0800e08002510149a4811e0395e800020804c67000b2c809a08001850d8f308006080193101b684802608b02bd0000588070027ee8006e080260f015824820808023c9018c54807a070d180016238ca4003c,
  0x31c04003a0550f8004808000e50ecdd88018021d980032239fe400549549640018080010702179c80a6050bb0000e01ae7c003a0811ecd000d20801848915000148678480028080027779fe4880560802e5700107c80b408011812b72e4803c082e61f0003ac80be081bdc100159080443ca5e8056a08988db00004481e403867c0038080009d26c7ac8010035c6400b6080332f02f230803405af48000e8a7a6c001887b534001e5183e0001016bcc00020080038f0a78008034080b0b1002a48809e0804c01013a9c804e080b467009140802e0800a670053dc803008000df401de4802454a35c01080800c730581dc804e08003b3008f70802c0801727298e588010080bf8d005208801ea986fc00260d4230007208000ad080063d014ded011a20a7a800240801ddb091ff0803402abb8003c082cb6f00081080080801391090c40801e5379ec00fa,
  0x1cdc000d20802db503110c800a0800125025098801408000ad0223608022190ca4003208022b7002578800a08046c7000a74800c080002508001b7d3467d00120804c99005d1880780ad23800b00806bbf000da8809a019f440020097415b000014808408001a318fea481b61d0dd001c6080467f01e6848012b5f980001204a5ec001208013931c20a880140802b6f008410805e08001af0800239050cc501c8034dc400960802cef008448821c0816735000420803ea17ebc006604293800f602305400a60803f0b003f60808004c660001c6dce78002adbce7c002a3c0c000014122308005a2e078c0006080a223009998805e02562c003821b98400120800607018c5880966a5a64002208000b516ba38871c080bc8f0003e08076080141b003da4802c4f817c005e19ff2001680805f7b000c908066080089bce99c4805a0808c39000870800e151bdc0024,
  0x3361c00309fe7440040080037100ba848044080300d00bbe4800ace209800122deebc0048082bf2100012c80a20818143000cc080140ea38800300800cbb00525880580805957002bf880c808003a1010c7880fc0801433005000801e086c1ff000064800a08007570960f0801e206a840008080294700070c80b4a248d400fc090320100001480582609c4016a084e4c9000280801c265338000c08000c702de10801408074b700548881080e76c80226080451103498c82580800e5d201c6c8050080667d00394c804c510234000e08002f50a1ac8801c055ef0003262f4dc00120803c43000cf8801608022310127ec809e08017a507dc80801209024400285f2284001e409dd00002080016706b864801c08ce00300006c800cd7dda400140800029080007109c78500dc0803040104080790700060482d402f7fc0062080065b3d64a8800608002f90056fc8064182e74010a,
  0x80edf50062c4802008000ef02ec64806a080545f007f08801e0800e17020ea4801ea7f1c000480f5bb000489cd260001a08009490021d4803a42fa9800240800821687e10803008002230193508006023a6c000cd2d32c0050082388b000104800a0800101080020902d169002a0800cbb0177fc80b40800517007fa480481d1b34024c0852051000264843a027ca000d0021a800030080007109c360801e119d24005a08002570073508008080092b003620800c08004a3007328803002f40800d20b0c6c002e080033700a5188038081ae99001a688034080010f065eb0804408121f70021e880fa0a0d3400b6083b0930001788084032c20004e0800107061a2c80760801349032028802603b854000c814e940064080f859002f94800c080064903444c8002080030500f3b080b208001a531e51c815603060001b60366cc018c0801ec501400481eeb42a2001aa08017b3001f6c800c,
  0x33ccb400300800641c7b9fc804a451318006401f2000044080025f34e7e8808e080260500125480260800b0303b150842602a1c402085e6c14000caf328400061b1e30003208031a901061c8004080630d00318c8006331b48003008019a90c7458803c08345250000c0801e0800ed50081e4800208100b7003200802a08495d30002a48016405a80001806d53000180816f610026a08012080016703f1ec80ccbe0ddc006e0801763005648800408008f998ef8080982025b000160806607002934801408140dd00081480060c42d005101ec3b00028080019104b480802c932e18003408ebc0003c080006515e2088080080b053000298808804e2b80024080959b0040b0813a09101d100002c81442068b400ea080585b002ae080608efba000ba872c14001208003ad004258801c087371b0000f08054080821f0023888014462dc0001c08038d5002b08801e,
  0x5cfda80030080bf7b0026e8800e08018fd00384480e20c93d8016a08064f700650c801202486000520801a2f00312c800c36e16c004e08001d302a018808c0783d0006c08030c70006b8816c080257303828083300803c65002ee0817a0a614a900000c80ae39cd5000441a06080054080041b0454a0804c081890d0017e8804e066654000208007371c6b28800c080bbcf00a0908048080831b0056c0805403f5f8000c080036d2e9f0080580800ac10016b0808ca16128001e0801505000ff4802a080ba7d0056188030456e78000c0803b2300433080ac080003b099708807408002831d9a10813c1fbb5800ae459d140068b632c4000a080fe570003a881740803517000930819a0800de502710c83fa06fd98003011fe680032080014b5601bc8046083dd8001408009430135b0801807d4800012b7178c001c8d8de400300800c610b79cc803e080295d0c42988046,
  0x800cb314a45c8012334260000c058c6800300850c8006e06c74c00100989805000024800e01a990003006a63000b20b6a24038014ffbc0078a9e70c03a8035714001e08006f1009290803ad11bac008c03eb9c003c0873140060ced094001e080052903a1908112080011b01968c80607b3c9c000607c92000180800d210eb830802c03f7180004080035508007eb006211002a0800bb748450c801a0802a01069a288028080071f004128803203f91c0016080ed370047e8807ecf8e14011008021fb003f5c804008001a51e699c805a080a11b000858855e0803b8901614c81740f3ffc00e4080c7730044c480500802b970a59a48040b8eb9400480800a57006abc800e08074ab003c20803609c339d00001c800601a2b800660800e2f0885f480a8080042d00def48042080a9df000418801808078fb005428800c0814b790008c0802a4898e4000a,
  0x135538000c421870000c4f1638009c1739000012b65894002808005813296c4806007446c00740fdbc4004e0e8d9800040800469014040801408113ad000628808845fd68007207db8c001a080019100da908010080e69500063080f8409fa00010180000b5406c0805614336c008807a1fc000c080015d080034700e425000c0c690c00120800653594690808c1c814800c00800dbd0163a88022cecde400b6080004f08002e70ad099011a0804357001b2c83000802da1014a6480340bbd9400b008e17d300002c8036085fcc500010084980803145002b30800c25eec800280a1ce800185567b8004201ba44001408004190047cc8004037f44004e0800b570b29988042080296501f8cc800e024c080016080049d03e67c8006080089f009e70808a061af400c0080009d59c43c818608004070249f0802c06c838000615881c0004,
  0xa56f4000408003df01a8448006080037302c970808c365fd8001808341c90000688004061b600014029c68002e0848007000084801e0566a000440802923063a288124080438d02e83080a40800c31251a88832208015371cfc8c82f00864487000194809c0800607b5a52480de04867000ac028f98003808004c101779880100802ed3012af88042080e72f00012c808461a3ac001e8262000008033d10001201f72c001e08095b1000790802a0803cc701426c80180806085004e8c808207db980038b9b928001c458ca000240802e1900853880f00805623020118809c080002b06180080845e58b800141d66f00034081b9c50011e8825876669800141cea70004e90febc005a08000b30800161026ec1001608001e7080048102499d00620800dc92e363080b20800d01014c94853c08017090065a4801e1ece68001e0802f4509617c80be08037f700348080728a03b4001a,
  0x80136d01f4ac853c08002810c111481d2080229d00205880440803db5003f80800a0e24c400020806217004da8800a7727ac005c01a7c401cc0804ec1000c5480386d9b14000a033a8000027dea7400340802aeb00c6cc81522f1f70000408003d117a8e8801e0ebe3c00360795c0001e0801c4f00168c80140804bb500400c80d80800125018a0480a60e9ca0011c080010f05837882761ab46c006a2ffc88004808067bd001ae8807a080ba290094b481f0080003504da6c81c437827400280a3049b00000c80927c0438002a09296a30000148048238a7400a051a9a40026080009508d92880580803497009c78801e082b0db000084803c2236bc00a21648b0015e0800b2d04eafc81d8080009d080013901f0750080080676f00125c8072080371b000560813c3fc708015c0836b47000450803808004c701a800800a08042dd0061ec801a080b82d00039880360706f40024,
  0x80010111292080360e562c00800800061080006d07067d006a0f7fe0006e080e29d0021448096080042d04dea88462d588240126073cb8004608015c51633ec80121a81b800440800329007d50800a0800c07032f6480ae0801cc905d72080ec08002a5009088802208031ff03923481622b2600002a0800c5b003624802c08010210014cc80d00ef6340020080a41d005f7480280807a5f00033c807e54157800080800b511c1ff880ac080253d0675c0803e08004090058c4802a01c8d000580802d1f00a5c0806c372be8004e5432dc003608254f3000360801208915430000b48002088a08003a086582b00003c80b60c7a48006c073280000a0801b3700ee5c801e11d0f000300619500060080fe410005d0800e080c77f00023c8016080080500ddb8808004799800060800ddb00467c8006080137b04ec50808208037a901494c8078086efb300003c802a08a06af00001880660905ee3000054803c,
  0x80006d055bc080501103e000820800cfb001f448122051f5801000804c550135d8808c080144d189d4081cc2cf358000c080d7cb005c1081fa02497c00ae08006df05584080ca0806b59019044805a0800617083e98807e0800dff029d24800e0800e1d19fd6080220747e4000e080021d08005030102810016087efbb000084818016a40c00d408016a90c259c801ccd64f4000208014b1054a10810c08601a500004880fe22230401f6082cd2300063081221a5aec00f0080096b04f1cc801c4772ac000c71376c005a290538001836bf8800aeb609ac00300800d2d0017ac809ec048a0000a6953f4002a01e528000e080524b00c1e4802406f7340028080051b00a80c801808f54400542f352c029409c22e700000c805c080329900ef748012a0dd3800060800443256c24804c131c94001e1a2f98002c08dfb23000010804e08ce94003a,
  0x7eb60800540b002000540800fad41e9a8801e080115903961c801c08019b10deabc800808012b302abe480360806779003f58800626ee44002a080fb0f00372880d0080031d1d1d0880fe0619ac001e0800b471ab3d0800a080103902a63c80300809c2b0003fc805a080041b11c358802c0813e650005b0804c080233304ee58800e08a2fc01d20800c6d002e6880725705c400ba0800dc90023a0801808200e70001b0800650fab400480801cb700b214800808089c30010f4803c809a94055012f62400540ab59400326e6060002e949b0c00440809635003404801e0801237031f40805e02a1a4001a5601500028080037300e58080848f6268000c08000bf81e82080200803c71010520810c06a758000c0801b59001bf0802c03be2800b408004071b70308040080e6ef0005708014080230900131880060801d4b00109c802e08001b1a0e4e0808a0b66640056081f9010006208010,
  0x214c84002e08003056f0180802008099d70103408028027450003e08002690e94d4818c08000b50296448264459d1c00c009cf8c02ec64601400320234e800062365c400241f3a8400227662c0005a080e4c7001a1c807a02feb80064a7c5b000120810097000b648042082deef000138803c08040310396908008080148d00292080340f1458000e0818ca10026e4805a0245c800100803aa500376880060800cf7002d3c80181969ec00140b9d1c007809395c008808011e70e883c82ca080b7290009f0807207707c00422b1988000e0802231002eb480540800c5f00f4ac800c0801d5d10720c80241cc85c000409870370000248014080021d01b60480ee06e77800c0084bb8053a081f0c003208052450009a080420800e17003ba48042084cffd00005880121cfea4000a063a2000ba08008ad22926c80500802c23001c6c8042,
  0x8016e110f6f48012cd0298007e08059b10005bc80520cf468004e7e0d140038080059500c05c803c080050b0085c4801c01c3d400b6021b00003a4d847c001a0b2ec800725341b4007ece6a3800103a2378006e03bf44004608622db0001b080a80803b5f008760801a0804ea10138ec82f80552cc021e080067916cc40804802e150001c0800a97005a788012080c3cb00162c803225c99000ae01e6c402d0080486b00956c8076093828000c0802273114690801201f89c00200800f430015ec804e0803ca702891081360b35ec000e0800ec3006688805ed602240002080080f062d688016a853dc000c055914009e082f04b00050880766c62040012a468c800a2211524000e025e3800a034ae0800180800a134970b8803608120d70005c4800c08012fd00fe3480aa0cfa7000c4080298f0034088086,
  0x8070c70006ec8102086432b000028800a280000565775c800cb36bd4006604a40000441b9e3800de080189b045b44802208003fb01ad7880320a5c340016081719d000f78806c0ca770000c0237a800720db624017c1438c40568080277f020dcc8042080434f00bbc8801a29935c000a080013308001b104c681004a02a11c005e02c430001401ad58001e084ee8700016c8018019f9c000a0805e39006f48804204272c00860802197004bf8813808008ef142f18804c76737000207a49d000100ab750003e8c3354009a0a5060006e021e54001082e7a400080d12640060080bd590053ec802e08086e900ade8808408045f7011730817a024fcc02fa08008ad35296882f40805d790015608056080b07b00016c80186fbd34000a086806b0000308036275004008008044f901b88c8022080ac37003540803806c4300072,
  0x8022730054948022bbd9b8002c08004cf076d20802e155eec001a0c8ad0004208040b7053cb4801c1714a402161a0808030e0801f4b03626c82f40f9e5c001e0801d630011a880820803f0b000a8c80aa08005030bd1f0802a11488400286d1c7c0038083a73f00005c800c0205e400360803f80046080431f03d104801e080e323000150805408007ed019b7880020800dd3108cf4802808000977d006480b6236a88003a0802e5b000c6c800c0844221000054812c0800a39002cdc801208005931e03c0819a95aa9c003612e320068e094e0c00623947c00018451130004c2000003080002b6b1c79000c0804f070007208038080c46f002b90800a3d431c000628e750003c08002cf116fb8809c0835cfb0001e0800898723000241497880088080753d000528806208586c1000044806608216490002a8801608084250014ac801a080b91b00a9488052052a9400d4,
  0x80079f015d98800e1c9c7c000a08011e700757880300e0e980036024fe4001e02d2100006080018521da04802c08019cf000e8c800a4a6dd800120343bc002608c9995000028803a0800c9d8c26bc8054c2a2ac00060801bbf0053a0807215aecc007e0801511013140803e08003a10ac86480e4080048100920c8004081570300033c800c482f94000608357890002d080269afbc40028031b6c00840800305080064d00a35d001e08000c508000c7013a1100de080015d0222848030080517102054480f801cce402f820cd3c001a01da400028080174105589080d20a6404001404dcd4001c39771c034808705290001d4815c294c6c002a08005d5002e50806e04c5d4002a1260e000040812479000138800245437c012c05c65c005a200dc8006405d0c000260804c1b0045f4802a0804c7f00bae0800c080036d006e088052032c7c0014,
  0x8013432496688028cfdde8001e08d10ed00003c801208004c700505880240800e9b00903080508a3010015a080038f0397ec803608003292082908014080199302ff7880284281a80062242a14001c081586900111c81040948f400040c20ac0432065328002c0820f69000a108210080082300aa50809004199001f83ce26000040801e49006a0880381a585800780801b2307053880040806a7b0037b0806c18b3e8001e08237c50001a48018080cf3b0075b4806c0a5594001437bca401024a9bd800340801bd9004440809c080008908000f12e51390036080300d0008dc80480803103044ea4804a0ac256500000880fc022d8000ae3f1dec00cc0804e190004f482ee084d4d900007083248f556802821aa53c00403982d4001e0a07e80006080c461000174804eb55f00005047c9e0004208408d300004c80060809c350001d0806a0800751a61bd4808a,
  0x806d270005f880120805fc003a080077900e640800208e095f000014801606771000483bbe000018082e873000090801408005fb2ca2a8814e1eabfc022e0802a5f01df10806808066290005e081bc0809851004b3883b20801c550101f4801210bea00006059e74000c0800aab03b40c80140800151163f3c80660809733008068802e0800097019644801a08103450000f880100800971003d68801ec1a304011c8fa704003a18a6b00014081f109000098801008044bd026b9880a45cd2200012080024101750c8096026c5001b601a7ec000a6febb0075804d06000220819fc900009c8002062f1800220812ec50004bc80780b838c00060296880006080060dd4f1fc803008001b108cff4801810c6d4000201f70800820ac554004e4a31d8001a0809f53002d74802876c74c0020085ff8f00008c80ca0579000044034be80078,
  0x2f55e8020a4c29bc001c0800265080026b0580a5007a080023900c6e880644624e0013408303df0001a880ba2fb1cc01620800745409900804c0311b80164080010d02102080a8038ad000460a5ef1700000c800c0820fef00012c8036034d400072c090b400780afbe40084d25ab4002c0801dc50c8944807c24fe1c000c0800095080016f01c32d00625cc888005eb92c5c00241e9c84008617fdf8028210e39402a60800a390e3668810c042cc00026d6019c001e0802afb00cbf880042402d0000c6e2bd8002c090e395000040800a08000fb0466bc80b09db2fc03c608002c50067c08016080263b000864804e93136800360800241008514805a08010a5002e0880188dd758003e11a31400360801efd051d4080406d6ec00078080079d04563080180806b950007e0803c08004a906403880ec5321b000ac99e6e80110,
  0x2a399c006e2ca4e8000404806000600367e001d008000e30cba80808208064f7002b2c83800800577040a9c804803fe5c004e5ce450000a08149b7003264806601f6b00012050f64002a084a5af000138801a08207e9000784802a15d010003c081f37b00084881127e80f4008cd03c6402560800119080011b05dd51000603462c00380323ec00640994b6100002480360a5ba0000c100248000c7cc83000124b3ffc000849201c000a08018ad001db8803202c69c00a60803d8500efb8800e3bf374058609c870000c47d528003c08000b5080013705b3810092080018d01677480180569ec0010080013d02f8148008087298300004c800c06f284002250bb60002c08052ab00251880640801d630055808090be7d60002a09a9bc300000c804e080183b0010b080aaa34b24006a9ca968002a08002bd080033701da250026,
  0xbd193400521a947800180806bbd0094f8800204444400180802e57000cf4803c0d02a4001c0805a2f0021e4802a2ba8b00044088983f00003880520800035156ffc804ea1887800123324e4000e099c88002e067df4001208003fd01a328800e0800d3d26ee34801008facc00840248c4003e1676f800c0087118f00003880b821661800c008014bd0046c88152080d19500197c8064a7652c001a180f5800a00801541000ee8813208044290281f4803208001a308ca5083cc08093110008c8800a03f1a400600800dc901dba480ba0243f0001a03d5a4000c01c0cc00e40d997c01980800649003064807e080011b010eb081980800089022840801c081f657000078800c082ee85000330800608125150001bc80660804cf102fc8880360800d2101431c80e008004bd00929c818ab27388000c080040004a95e9240028080218500708c800c,
  0x1229bc003a02cf880002040594006008002a50062ec80182b92640042086996b00004080063b6d8c00240805bb1000e24801608015370c7a408014080517100f518801c080024119bea080302a1080002001d2400034b914f801220948c4001612bd4801d60801b91001864800608021f1004b5080760761dc01ce1e7a5801100801fe108a32880c40801ec701f08080a20801843029c34800e02d5e00064080052f00ab48804a09f2e400244e160c0072390e98008e08453370003fc80cc080033ba8c8f4805a0a9770002c080340f00baf8805a17c0a402aa0800125021ed0800e5d74d4002448394c00180834cc30005fc800608003ad15af90800a59211c005c0a3dfc003008010f103a534803607394800646189900072080094d80da14802074692c003a08008ad0058c88308080476f0009e881500802c810009388246,
  0x801e8f033530804c08002c54d78e88006632f7c0002164548000a08043e102ee84801e0801b83001398802008007610244e8803c026320001878565000180800a570ebc00801e035c7400300f37b40004080d1810005c4806c08214a900018c805c0587a400d20802cb70008f88004081f7ff000120806810000b30c9d70809467d65800ae771b1c0080080f6cb003b6c810e0800cf701097081ae09b45401400800ec30065b4835ea365a8002c080184d1fdbc080e8080021d042db0800e211ab4005809588f100000c8006068b08003ea37104000a0800251080072700bbf900081daab8000c05d160005a08000d30208dc80229c07380074524180002a08014bd08201c80580800b4748597c81200801c8b059514811408013bb28d664876202bb900026080a4d100539c803a6c2910000208007e11533148006080016100f08080341daee800500804a030019788066,
  0x83ea8300004880240823a43000090807a0800061a94b4c800a08002e7008958806ccb1f90000608028ed0013bc8012061e60005664497400a6080118d21cfd881405549a800541b0400033008085a90003a0819e080060d0065ec806a0800dc900123080ae1847c4002a08006550c4fe080120802987015d5c805c08016e1006b44800a080013d1a17b080c00800a49012330804e08016d300a9748068080052f6d1e6c8046091548000e0b7a399000004809a08084af000d3880260941ec00280802e7905f2bc80143a429c006408026dd010a7c801810164c001a1d03f8003a080161b009a8c801a0801c8100a03080b8053d60000c081b3830008e880207c439800280803be305ac4880260802b6d0030d4807002052c01927b328803f67ad7ec000c0800a8516d514802c0807ea700428c802e080028d08d270806608001c9009c9c83080814e1b0004e48190051da4001a080042700c7c08018,
  0xda6d3001e0080d6c7002fd08018047be00026147e74003c08219790007cc803c11cbc40082080013d02e6e080020811ec90000ec80240800e59029f2c816208044d704a59080721285b4002a08008c3006ec8803a080004705b4ac80180800f951797cc803c08008150437ac81aa16aad8002c01ceb000120800935081efc808a080103f016538802246e51c0044025bd4004808000131537c4813c13d3c4004a0802113001790803408008dd58f1e8801a083d5d3000514805208145ed00021080087ca9200028176010004808002ab00fa8080ce08068d700c4c481260808461008b58805a080018d0ab97c844a04abf0005248f69c003808031430007848192080161500c7d8801608001cf034c44801e0800ed10027f0802406a1e800022cf02400043eb1dc0024080057700288c8026031d3800345d3360006e0801d4b001acc8030080103d050e1c80160d4aa800c0,
  0x6e101001b401fae8005c0442f001c0bb42b00020023b90001cc7b7980066085d1cd00003c817008c5ea30000348066080009739cc40801c08015f7005dd8803c080040f111990806807894000ac466bd8006208006bb01089480060a85f80004080033d00831080ba0801bd7065a84801a30c26800580213a800440800f6b12ed508156080024b00617c80fa0800449402a50811a082349d00096c800803939400ca115ea800e6027c4c00040801ee30ae6cc8038a4d34c028e0802861008d2882820fe09c00301fe3bc005ea09a58008a0802291000ce48020080083f097d8c803a080026508002f5016351007a08004930104e480164c791000e4742c3800323ad714002809df2c0060127c8c00c228df50021a08013d906b45480c006699c0066080013728ee10803208624a1000034801e31229000b80aa7000138,
  0x80017b01881c805008002f901304c81bc080c905000ac480184e2f4400280cd82400560822acf00010080580805aef0025b0804e3d3f74000ecdb30800a6086ec3300003c803e24df9000348578f800a808000e3080028d0477d9005603cc14004217756800240816a330006e0804604ed2c0030080336b001d1c80d402fbfc02081d202c00202a1c24062e0413a00050080cf9d0003408072120f94000a4a1a38000e0802d1f002194802e08003f1006930801408077d500927880720821c5300040480240c61b4005a02a1a8006408003df2605808002042f7c000c04dfa4006016738400100803a5b0045e4803c790b9c0024713acc0072080621d0061208044203db8000c82da40001e8c71f4004e56d5180030080024b070148803a479c0400180936e4100000c81700800655012b24802a02aa1000f0,
  0x8024c50349a48386080013900f10081eaa52cdc0060026acc00b0080059901b9ac80060497000028080004f3e69d0806e3e1c6400120370d00018080c3cb004280802808003b984e190804e0803481011724806e0801475007fa881a26e92bc000c08000a308000e977dfe5001408099290011bc80360806737007228808a16a27c0042a4c39000de08004d506877c8016199578012001afb804ce021ad400260810cff0002608018080027700e110801e0c5d44000608011d7079a7880460800b89001d7c8072080011901efd8801e11481c0026c82c100106080202902147480140b79a9b00000481f0080a9070001d480560801feb00bc30804eb68acc005aaa5520000c87c848002408001610233c0803c08043f901ce08803c0905733000050800c0805e490005d8803a080011b0c2de4809e0801f97012c3880040dfc80002a080157d002ba4803608007eb0075c08296097da5b0000148028,
  0x842a55000234837808027c103c6cc80326c5728000c080157d0db5e0801c082ac6b00043880500a2ff80030080215f0051e880484e563800460801a2f0120fc803208000e3014708800c081177d00049080100802e0d016b90801e0800c41095bd4801a08020b108c54080060801a930276dc8022074f1000080801e95007be080240da1b8005a01a8cc0024025124008a11d688000c0833fad0001f080785fc50000400804a8f011e8080863ccc5c000c4e589402b00291b405ba2a0d180004141a80005c02fd6800280c2e3800060717b40096080082719f140804a080193301825c80101061ac002a0801a890a0ae8801208098f900335480120800257581df0804808010bb0097e08002080184d0bd49c8016030990001a08007130c96948030080733d001034800c08008a5b6bd54801e08163f9000488809408004c72c2260809602e44c005c090c040118,
  0x8001c1080031304e491002808042f1001380804e080013708001670730ed0032844d80000c084723100005880120c06d2300000480120806f8f01b260802810000d302ed1080da50fc9c009c080061107c3ac824c43fdd40010080292301f1ac803608018fd00ccc080120899fa10000b48014775a240018046ed4006a08004551918b0801e08006410f2f9480361aec98000e080062f002744800609923bf000020805e18de6c0042080138b017fa080b0080006b08000c107f30103700800151198a2083020b8484003608060ad006df0801c0835c8d0003a8801ebc8ee4000231a2a8001203cb9c00701476b4002408000c1015aa4805a0815a0f0015188126080b2690018cc813e1711b000080b1760004808020110053f0801e0802b55008b1c802408a2bef0000bc802a08001cd96b2e8801608040a90119c4803813cc4c004c13b4a4000e96b878007c09e55002e2080123700d5fc800e02b85001a2,
  0x80280d007644802c0818b5900039480064a1170000402ab28003e0807e73010004803451bc7c000c080f9710006e48056080146b00794080a2080c509002aec8012082a479000118802270ade4008a0800059080006b056881001e080b0bf000a44802672d4180096080c07f00814c801608000a7121da080c8026ef0002e037c2c0066026958006c080019149035080c0083b9290000f0809e0801c3d002a8c816018306c012e3adcf8003401eb70051c09cef7900001880444cd1500040b3a810001a084651700044c80120800d550352888016048b34000e058e50003c0802f83001328805a08005a700603480044f5fcc001a47cc680036104f24003430591c00a20805dc10003f080480800107017d60801e0800d8d16de448032080004f0be1c081360830ce500005482662d6d280006081bacd0001e4800a034218000e08b4b8300001c80420aaff8003c,
  0x1dbfc80026cdc6e4002e095610001e080084100903c80b40804c330015fc80142d151c0012080011b024da080060802f8100e6a480de081468700192880540801f7b0248f08018080043f01d680801e08000ef05daf4805208002b35e3620804e182d0c006e0806317001238802e0805453007194829a1bd398001856356805be08138a7000f24816406c41c000c080040fc9ab4c802a1d1c980046080107b32d12c803c084207300042c80362455f8000e01979c000c2a6b840004080af130009e4803801b2d4003ad48e7800061000017aba9bc801e0811ea30002a080600800d2d4a9220802c082a47f000818800c080080f00bb30801e08006a3007d3c80360b77e801207ae0880024080f5cf000380801e080f8a100014c807e080316d07b83880280801c8d039df8806208003cb04807c80120806c91011ad080460800e7500254480300b733c075808a06370000c4800605dfc8000a,
  0x8003f11588bc808a98685000f60f72cc0308080085107e07c804e08001af02fd88836c24fb20006c135068002e08043f902a54c8126034f20000c0810409000858802c080074f2f0d108018080009508000c11ae9c10030a2e0e0002a080999b000e5c800a0800a21022278802a08001cd08001f700fb3500a808017e115d62c801a669560001002d900001208262930001d48012080083f01bdc8806c080503f0022e080780800e09016110801804cec000c808008e10051d0800a08089c300027c80126e101800300803c65002d1880c2080259303c374822871f86403b40742e4001c01ece4000e6761380022080184d04f11c801e0801fe700bc5880360a046400b4081183d00036c800608077b90093d8800c0809881000690808c080016703fa48811a080cea700675481980802b3f0006a48072080264b002330804608004fd00b13c806c08032cb00eb5c801e02fe500006053cc4005a0578d0000c,
  0xf29ec002208025b10047d080480800fb5001800803c8af9d8000693ecac04e6080187f001a7082a6280c1400120803f910003c08008080214f001030800608000e302690c805e08000970c0e88805c0a3250004808004eb07f2a080100800167051600800604c2cc00bc9252f400660b3c5001360800f0b0011ac810813a7b4000e5e51a8000c080006708002572545010036054af400244febd40012093668002e4f4cc4003e02d190000c0ae1d07000008803a080dda1000e4c817005737c00d2086140045c8341a800940800043781aa0800608019a9005094805a081efc1000c60801a02dd4c001c01ce3c00801574e401c0143844006804ba4c0034080021d013b5480aa86f63800040808b93003ae0800c28048800440e6180004608001d3019b6c800c44073c000ed3a240001c2a15a80012,
  0x89e1a30000a0804008632990000608074bf37b8003643636400583fd7f400302a99b4009008004490093548140080c8530001fc803a08018b301dd18805a089f7c002608005c90034a88046080036d07c43481260800da30025508186085156900005480382f416c000a08001af0f4b00803c084a4eb000348800e0801565006094803004c8f400780802615000c5c80420844e8d0004b880c40800251080034700a831000808086e9003d00804e08061c90148fc80300ec29c00ca8782500104cdb9c803480809df10004d8801c080175d001b60802c08000a70e43c8801c080f667006450802a080493d014694804402caec005208002a5080070900aef1004408f9f800762bc59c01a008040b100a9ac804e142640003a0800d031fc3a4801e17a930004a080015b1d429c8006027fb002ce03e52c000c143a0c002c0806817001b74807201ca0000720c54d4001608002cf00a710800e,
  0x80159b25e234805a081e36d0002d0801206eff4008685daa0025e01dd3402500802cdb0031ec80b409de54004408027170033bc805a1818e0005e1d457c000845f31c0004080335b008a248060088a6e50000b4811c038dd400cc549cac00b8ca0d9400f206acd8001209c4ac007e07fe9801000689b80024243600006e080026b6e3584800403d35c002402c664000c609cfc009c043494005a100350012203ac7c000a09be64700001880480801e6d0072d8809e08008f5059fd4802a605a68001608006f707f7ac80b608018d1002fc080d624855c03f20806857019310801863c70000120803ba7005bf480163c93f0001208011fb3ab204801e0800c952b467080682004800030043660003c533be800b2080048b2e0c5c8206172bc8016c031c200002b349ec007e,
  0xc25440036073ec0000e0805a2900955c8028127a940122081c2250000b0813662fa3c059408063050239c480020854f4d0000388006c9431c00280800cc733a8cc800c01f9140002521e00004c081b60b0000d88050442e58000a03789c002c08026d5005fe480062b7270000a0801e170210cc8006086d90000e0888fb700002c8028081048d00566480020800e1d008d4081360800017080006525029d013a12ffe000ee081a579000114803e080065b0affb88004b28480000e0800337bd67fc806008007ed009a1c800c01e6a40078080015d080055d022a75017e08016e10019e081140800305045ac880e00800cb30078e8800a05c99400240226a4002c07d6e4003a0800bf525e9f08018080281b0035a08050080afab0007c0815c5dbe780114080008b08006ad02bea1009a080005908002a11571dd00260804643022420802a080183710dd2c8066080017b1f03c0803a32979c000c08189290000fc80d8,
  0x81061f0007e08044820748000c9070c000241eb248005a0800ef9074b6c801803a3e40006031c18001c84921000026747c4002acaf778004655e9e4000c5bd7e4004408c681b00004c80422527d800280805f0901360880ce7d35c4002e0802069098d008002052f34001208148a90000c8801c080020b0800277040e6100560806d3f001b7c800408003010f480c805c46684c0004b9d09c024891749400061514b000961b2cfc008a069dd001f2ac9ff401740800d0f004354818c12ac9400ba1363b80040080013d0f4698801a08616450000bc8010080017f261984800c080092b00264c805c223d24000a1ca940000e0eef7c000405db7c002406eed40048080240b0092f4800208002a1080052f0083c100c40b5908002a0800d010c9f54801805bd0400420817161000a50833214c8940010,
  0x8006cd04bc2880d208000a308001f304d27d003c080177709913c800a043ea8001e5475fc0030081d3dd000d5c805a08006555ad9f88122080247d004eac82460fb548003a08000e90a053c8080080091d01a20480960908d8005e01c4c4003208092cb0001e880dc31a4f000622f669c0052080010701c60880d83e524800780808ddf006d6880680afce33000008800a0dd574008a0800119bf26b080020813f2b001b04800c0800713015cf4805a087518700002080a608b434003c0802581000744803c048954013411c80c00cc4722ec00a808051e300715c802a188b40000a0800b1b0a02fc801208002b3047ec88018080014bbe072880600800529002b98800e480e24002e8b7220011c07364801e4071b2001ce37e72c00141a2cb400160800b9b2aa6b0801208345b90000b4800c0804945003dd4806e080008b027478808e9dafdc040e0e59e000c0,
  0x4efc2c006608000ad54d5808070039960000c267cd8005608005650080848004080068507239c80bc6a892c0222024fc802e81b3da8018c08020470d94b080661d626c0168080103d0b039c8004080399b0006248006080002f0859808078a996b0004e08002d7007efc802a080061f943860802648d16c0004587ebc007e08001d308002b3009ed1005a201b7c003c08000e908002810401050038a6a0e4000a0801c450043e0800608000b301a7fc80d2080009d08000e508a751002c0801a6b01e17881800811eff004108807e205984029a0783e8003a080025f050e5c801a08085cd0001c080100221a000540803eb9000768804e2357ac017001999c03280800ae5a99ac4801e8c3130000e01ad7c00760800b1100b388801808264e50000a880683876280090025f180030066b9801060d106400d8095cb1700000c800208e497f000028802a01ac44010e,
  0x80328d00dbd8806e080e1bf00017c8030a3679c002208008f9dab188804808006cd828b5881861a286c003c30dbcc059048ec240042024be000884e32700002100004f369914800608002d70070c0804067d6400056020464002e08016f90d9bd880bc08001bb028ac0806c0808e8d012d1880160801727000aa4801210ff6800a42cbc10003646489c005a08017d50157308040020b500024056c5800d42a01c000a80b08f000060e95c4002201d460002408041f30007c8804e080189d045b4c80140817929001e748094080181312a494803e0819edf000710808808c4fc9000060831a07ff0c049008238e5000744804e080014b045b10802a080008302ad8c800808027af00d42c804607b18000240801ebb000b288026080e3fb000124801608082070042c080324a7f8c00120802849001d9880be0801223009774800808002d706d2f4801809ca30500001c8018,
  0x8060bf0028fc80460800ad9032c4080080815dff000a708066075fa4001008011690a4d6c803e080002b1840b880fc0806caf001f30801008004a300c3f08354080019904f84881e2a9688c013e085798900029880a808194e30004888112223bb4003024a71c001e08003cb1637b8c09c080006708000ad0b0d010050080619d00ef2080280802ba90061b080e060713000165cef1400bc0b7ae400120800a490098088018062a8800060802eeb000d34809a09db669000018806c0800503059f4080c60804b650032dc805012b36c010cb6b914040a0803d430020c881b605f30c007c02dbc4007e082a1190002588012080016f04e57c8036080cb71001308801a067d0c00b40811b630003dc800601d7d0004208000ef802a8c8028080768b0029f4804a127b58003c0802363005e3080060825dc001e0801741000fc880526c789c004e080085916e018808608003372d54d480b808025ab02e5e4802a,
  0x3873f401da08000e908008530153c903160812eef000b4c8032082a6770000f8801c0ac1400006080079f74649c8036081c4a50005e880140802149001760802e11a0240024040b54002c021cc400a201dce000b2080010104ba5c81380ea4d4004a029ed800420802441022484801e0801ee31462e8801c0800dbd02ce80803c080268f006918803208005291ae234808401dd440052080d4150003d88008094f1a70000288004080048b01cc20804a0313b4006025e08c002208009eb059ec8801e0802c770033e4801a0270b8001c08049030003608074080035f0b7538805e02d27c0122d95da800ca493fec045e080064709c818811808000b3080025102f2c9012e083adb700010c80e2477e58000c080016f0102008032080136d000f4c80060826ec70004f0804c081d1cb0003a8803c0805e49000a8080380800c0701991080a814f7400028b9d69000240888e3d0000d8800e080061701334c8060,
  0x80021d016194815005214c018608001a5204828810e080025109c33c80d80806ee30003e4808608001f34b7de0804647718c00500801c8100151c80661cc988004013bdf800f60801837009aec801408007d34a64c4805a02dbe000480802f090667f0803c8ea978003c080c641003fe080580825b9b000e10805c0805bb1000328800c0800833142e20801e08666a300004c804e080024100ad38800c63be90024c08062e900ec4881ae0800751003c0c80266e43d0019808b5b1d000040800445880800420802cff0034a4809808000971ac8f4813e0807d59000448804c0cced0005a080099b66c6cc800e0c35e0001049b180000e80842400cc08000adaffbac8186080059500764080700800fd900ace0807208003b300d98c80540806415013374800605008800660800a81008dcc8014cad92400040801d21003f248024080026b0149c48108039894013a01e98000340803209005898806e,
  0xd50c54014a3685e000061ef8c4003c080391d0064bc80060800d550037b08032551ee40118080025902a2f4813e0800fd100144080380da690008e482a9c022e9abee800d208016330228b480147b0d64001e0800cb95663b08034080004f033e2881ce0b60c400920a7463900000880240800d13017e60802835d87000320b1c8c006045be4c0036783b80001244a7c400a208c5b09000038802811170800449fd2400016d714a40026a7f0780268080004309e5c8806e08007e1c7c904801e080357100f7a0804c6531a800360801e2f00516c800c08010210ef22c8002080433701204083660c27dc010e08020c30662a8803a08185e1000f3c82fa0800dd5047cd08008080026b0096a080360898a9b000074801c080898100170480080801a5101282c80362797c00010080042d0178e080263078ec00180206440046080052726a918805a,
  0x8485b1000060807213794c01dc09621cf00002c82921d3a6001520bf19400ca031f08003e02d2b4004ebf5a500016080a9390014ac80561515f8001c3e0100006e0810ff700147480dc08018c10a749c8032ccbd58001008013bb208f988042080013d067ee48002668c60001e081179100286c805808aec7100003c802a08a0600020080092500292080283641d00120bb56300134089b0ef0000288082037f8c000e718828024008117370016a882462ee614023a0800607095ff88024082d11f000400806408004072d8e688002080008302ce0c80340808f2d0028d480129be5d8002a02205c0030d1595c000c78dfbc00960802501005d30809208046df01e9bc812603c040003c2cd2a800240e31800022beab44001e080001108003771a4c010006080058114604c800e190568001008000fb06130880f60800089464a0c806c,
  0xceaba003180800a9311e590803e01b7f4000a30d3e0009e0800095043d1480220989a0006e080044f004504804c9c6fe40008b55314000a2b7f88001e08071db003dec8014378374001608015251d26f8816a084eeab0000348034d5414c00d81db2e40002c30a58000c08001c105d770800411029800020824be10001cc80361716080036097b69900001c8006080580f0020c080220804c0100054c80840806c6500e9ac8050080067f01a6bc853207c4700002028d2c0088080cd970008c4805c1fb404002833b184002c96b0d40028096504000811fa34004e08031db004100808a09280e100002c8282080775f0057588004080022d01f6e080180343b0002c0800dc70f9c38801011a588005c11b48000280800bb90397b080300802921000570805008000831512d0800a082f0a5000174802c080041905de8c803a080a4690020d08018,
  0x800e2f06280081ec0802a97001ca8803a0809043003c9c8042153cf0000c080002f0b191880120839db500024c8020080468d00062c8030080421f0199ac801608059e9001248800c4ba8f000423e151c007808006470171fc8050021c74001865bb7c00160800655013c20806e08020290f5ac480d8081e64d000b2c8004080dac9006024801808001a300c69c80fc0931e6300003c835c1008ec035e3301b0009208000c50845cc80640353c4003202d520001008002cf588300802608005cb007d0c805815c534005a08009eb5aeb508018080c691000120801a08013f334ebbc800a08001eb008868800e0808f1500677c806a08010510043f8803601c5540026080bfe10037d080100802e8508d2d080426f42fc0024080139f001a7c806207078000520803373020f94806e02bc00002a0801ab10a6d1480760963c0006c08035410010f8807408002a101bb0080cc6750680216080320900a1ec820e,
  0x1c0c98006e11187400b40fdd6c005a080551b013de0802a04151c00401673c4020c08005ab03533c81540801a7d01ec0c814a080011508002e70451f900503f0ab80028102df8000208001fd3dc2ec802208000b504d7c080f2080538f036074800a080586f0052f8805a0800013080004f54beed0036080025f009a68803808021e90c1778803c080010d1ecbc0802a9aad5c00ca0803cb502ef3882d80808af10117b88102a8ea9400a0089414b00003c81227e8ce000ea08b71a90000ac812c0804223036afc80360806f4d0002d880b8833508001a080351d021ca4813208085d300710080040856080060040068001a55607c0054070f5400b84008cc001808106c70032f480120800d21153d0880840803b45003030805a0c6a74009c0801ac90138b480a4083604300010c804ccf7824019a082b5170007f0838a02354c000a0805c0b0022f88012080183b004a94807e01a5c800a4,
  0x800bb70f2548801c8578200014613e880040080a699000b588062080754d005cb4804e0804b85000c0880580801145001bd880780a1da800540e4990021ca142880030080033b063948800e080095f002cd4801e08020510009a0802827cd50006e9212bc00b80800ad9afac0480c8082cab90004cc80540802dc702418481320804b430010d8804c06ea30001a08008051b23bc80b80800dff03156c800e099b50001680ceec00a40276a400c4080789700029480800808885005fd4807008004cf024f54808a20976000ba08773cf0000fc809e080151f004c1083e80844ff90000608012080074f0056f4800e082373d0000e0800a0962c40018080305500fd44804208045ad004278806c08000a75706008014080085f004598802a080069d05671480b208000c101c0e080660a0ee401d6080011b08007cf00f329001c080188f0138908008053de0009008018b9000a4080180800151011f90805407e4a80028,
  0x8000611886c4814a08006552492b8803042db78002a08670030000cc800c080316d01bb64801e0800ef91aeef08006080013701be7c804e6285d8000c08012370602708050080042d6b3f508030022af000880805f9500b4c080120dc41c003e1165a0004c085d8ab000078800c065b5000025b05340054080061f0051dc800a08006cd074bb0800e8c890c00600c2bf4001608002a500b928806c08021c10bd7b0802a08001990163148018065ea4000826d85400ca2bca580060080062b02b728803001cfc8000ecc8254001694ca400006086ded300003c8078080302901890c80bc1492fc037e091a900034080017f1f97e880120803581001e84802a0800805021630800608168110024cc8078080a6cf00747c81f408002cf68c9b4808e01ed50006010dfd0034808001cd0f042080201451e0000c08011c503eb5880300809e3b002698801e1d14c4002a,
  0x836023000144802a0868d97000078800c08001d33966c0805a01fca4006c05f24400129466b0004a612af40010080205f034d4c809091f314001e08001bb010f80800c08104bd000d0880540800cf70018c0801e1482e4002408001c1007f5c803c080009d073ac4826c1aaf44014ac137f80004025ef0002a0806a8d000ce48050032d34001e67be200004080017b0c50e880241a04f000480804d41007140801a08123d3000d04811a0803f3b0222688096246ae4001e5061d00076080441701ff1480180802bcd0005f48048080875901035c806c080096b0034d4800c080c385000cfc802c520a140034080170f021da4802070e9f4003c0afd14003a081929d00016880d2080c10300012c808608fa0b700003880c6080016702634483d246ceb800460803d6f03edb4805a080f8a1000528801808060df00157880744727f00082654e4c00260800137107ea0809a,
  0x8876f4002a18579000e008005030350b080100800047c6cc30802c128e48000a4cb984002c08083dd00cd84804c0800191025aac8006080a3a9000ca8805ab773d40008080077301577c8004080877f008664806616ae50035a080d5490005348210080236b003534805c0800d3d00541c800608008f923d2f8805a08037070011b480101d9424015022c11c01d40239dc007a01cc2800b204c67400141d8b4c0006410e30003c080df1f00416880065f378c001606af80007e080380b00ff9c803e118ca8005a743164008a0280c001680f38b0001808051a100a6c0803408002f51ca4d880ba080002f0800511125125000808060530052f4804807225400a2080064d00358080c005330000f0a83320003062e0c0006a08020b9001f5c8032080076d002ab880520819cff000dd480903a7a0c00bc080038f00ad1483cc080157f0036348004,
  0x80e3570003448034080153d005004807404f13c001c0800ce377d69c809c08073e70008c480cc07d0f4003624f780005008032e9018fe0834e0801c55000f1c81720800b5149f26080b409e14800144a4c7000182e9060004e04b8d4007608b0bff00001881080800f25017898801e62c01c000819297c000c07ccac001c0802485054bdc803e080161b00c4f0802436acd800705a4218004e08203630001ec808402655c00620800593004ee0805423f5180028080023302db8880606e6fe8023c08e2d75000050811a5edfb4001c080549d011bd485300805527009d3c800c0809c350001cc801608000bf22b420802a08091f100036c803008037010059dc80c8080e7d7000134801e08004e10122e08012060cac0012878ff8001608030a30007bc80961554000054179e08005a01d46c00060800985026fe8804a10cb9400c4097e3c006c,
  0x801f670016108070081a1070002d0814a08001df08002cf030da501ca24b728002e080058f003c24801202074800480800c73036a98801a080161312e314803a0800d1f02f910800207315400540801d1b01a95c806003703c01ce0800d8b001828804e176bb400b4080037120119c80f008d46f300001480ac084d1830002648048105b64007e080070903c1e080020802e0d001084801e08018b3020560804e0570940022080031301b480806e08aa04032a10b430005803df200048019fb0004208bc2c00189afaf4001e08b52a900006080a808001a548a95081aa08003fd0049ec8174019dac00f0080be6f0001a480122801d00038080001d080021d0f6e610046099717300000c80260c9908001e080cd1500022480a815b0e400a2080345701338880120a4eac002202949000262c08ac00120800329080059500686100300800883013b40806404de38008c080049d016960828e,
  0x3849180072033294006803c04400a8019c1c01eab3934000b6080a2a9003f94803c0800a3d0019948012531d580094080048b113610802a03609c0036080078d0039908008081dbfd0007c080c410ecd80014408d70004c024b88002c01cb2000160611ac01520800241015b90809c0800f670019a881180814a4700178880440800a31013720808e0804603000e948042084e4001e2080664d0002cc81740dc8c40004069b6400180801e07003a148042080031d00f138826c080006b3de100800c080511100a6b880b884544800560800b150080fc8004274cbc00420800fef004740802c0c1798004231739c00280888ac50000b482b40800871001f4c803a0800dc70148988066081c8350000848012080008908001a50551b9005008009051cfc2880460802ff50005dc80a2080f74f00010880ec1bd400000407cae8000c084f6bb00006080ae05fb1400aa,
  0x8002d705a820807c08009f703133880b408008e90d74c080300802fdd0013e0805c08005c9161488813c080002b080009505d7510054090288001808001910800259092b690018337a5800840801231000c6081d00800b29024200817217d5c40002080011b22689880521b744c002008002a1a09e1c80040800313004d7c804208053450004988074080050900c1c08028ae1b90034212b0dc001411f614001208049e501736080160809f73006d44801e08008a5003558806c0800527005ca080480800905005d3080380800be9006d6080a8080755f000770823a0803f7d0003bc80480800dd5008f84801e029270003a080028304dc348072080004908002b3110dd9000c0545a000240800bcb008fe881100cd08800940800de70040b081a601db340084082ab3b000124816c08003d10113c482640800ed108abc4800e0800779001dc080100f97e0000e0486f4007e08066c500cc388018083afff000278801c08028210089a080480800067047730803c,
  0x8328b5000094810608045bb00a6e0804e061c2c004a57a9f000480573e001680806a2b002a50806a197c4c000e0817cb7000220803c0800095037cb8802808b99b100001880b408015c1225450801e0801693004824804a08006fd8709e0816008001673d842080681f2ef00268080003d0a1400828804a670003e04f5ec00340800da3002f64808c125e0c00120802831003e3080700804b590018308038085780000a08098050041c4803c0801acf0035048018080824f00054c80020800b5722234080f602df6402e6082265b00013880380800dd32aef488046080b6ef000d44801a0a27a8004002d4f8003609479df00000c80f208017e1004688800408000bf0b7f0080743c4f28002e080364f0017348032081890100020880ae084491b00025481f811570c023a077428002a082b37b0003d4801cbfa834000c08016c319d304806e79c68800180392f8000a08262390001ec801a,
  0xa5cdc005208004e113ab2080420801fbb023604808012e69c0592080044f080060d00829900800d4d9800340800407048f90801a03af8400160800277015c308042080010d34728c81b80b88ac0154080020900a92c806808007130030148028082330b0012b4802613373800782913c800400841f8009208003fd099d048016080124101ab68803871e07800220801b4700332480320800e7d4f9c90801e08a2c6d00001c80120bc2f00054139b980006082c1530000dc80720803eef00f0e8806a080259f00981c80ae0808911006a98801a080014b0800161128d4d00b809578404ca080092f0075d082aa02247c0134083507100085c808a023b60000a3b14a4002a08001371ac2c88012080306700525c8066cc2a18002a074db400420811641000bd0801a24dbd4001e080026b379540802e080aba70074f48030080003d080005305046d000e0ae9280034080002508000efb90b8100080800773002ed08042,
  0x8010af085c988060080a1fb0016f880a40804b3b00473080880800035089760803c08003b300e35884e008ed20f00001882460800df307be1c81a408003d102547c800802d934000419bd8c00600815f3500129c801a08001c92fa7788064080004308000710daa0100264e82b4000608000ef02496880a21f6bd400542d650c00401a91e4000e0278e000060800185080021d04525d005a84b62000100803373024fc080c808003fd56d670800603d57c000a0809ff50002d0802001a7d00046165e4c0066080123700157881940809d15003b3082460800e6b00e59c825c081741d0021cc801211092800260703640004080346d01d10c80440801f85001d0c806008515e700021480d812ecbc007e0800c3100e1a0800a01f20c000c080006b080035902316d003808001b708cbb480b808f61c0008085313b000334800a080d463005af08008080398300dd6080349c8cb8005a080042d099da4800e080e3390035c88012,
  0x3c7d40032080010d20e0008016080166f002ea4809006ca74004a029de00016080059908fa84803c0800e870023648048080098f002f04800c0808e15000b6480080803275047764800c08025bd0008cc802e08054df000690801e080220301e654806e035cc8005a03396402881668dc00d8083d553000164801c332acc007ecff27000548aeb0800f208960530000ec800a147ed000f6080bee700012c805a04263000120800269080033702e0ed00540800a990da1e481500de9fc030681f01800421c26fc000c1664940002080dff10058d8805a22e9dc002a02c0500010080312d020670801e080060d4e05ac80021f2d70015c8dd67801980886027000148802408067790002e0801e8452dc00424e6e2000045d9c480026080392f0195bc802e085f50001e11a30c000c8fb3bc002a61e828003803cef80010,
  0x80024b00aa4c8062460460011a02c7bc0012082383f00101882b65a848400c81db43c00be08037a302b9b0812006b91001b8080877100d5e080940577380014216a1000587130a0008c8c65e8001608003fd38b83c80620a25b2100000880f41bfff000a208005a7073f4480083c908c004e41b040001608005d108007270042850104032ddc00120801edd000758803409ed00001a01f124004c201b1c001808087bb00101484460800409008558801e0a0e3400300d2b54000492d8f4005627f03800280800b2302032880720802e19000774804e080bc803720f0ad40102080050b06cff080129692f4004a080caed0016d880b20b7f3c00200c97699000004800a080017f038d00800e08468d300007c8024080011b136c4c8060080380b00e4ac80724988f804aa20531c003608058a90027e8806608026290008548004,
  0x124f7c00a66ab378003c0caad0008606ea5c009a41ba1000382d826000d801ef5002c80806e0300126083900800b650af98080360800dd32f3484802c67825400241a34dc000a0802135025b6080140841be10004b8802e08008832baea48012080003b21a1e8808a0809cd7004614807a08005f301bb30808e08004ff002c64806c080bb61006264801208000c123df488050030368001c080017513d340802c05acb80006080033d0db3f480c020a65c001e0851ee70000a0800c081aa670000b88024080279d00cac08046082cce7000a4483da08096a700260082f808b9b0003c082d0bf00058880425bea14002614882800640800053080009d05ee01000e05fd6400a2080153d013820800616d564002a080098901b2c080485960900054080154302f1b8803406e46000180801e0b0041d08006914574005a08000bf08001cd029c71001406c2c8001e1802a40034,
  0x80091d004770801e08002a5080031301266d000e0411c8001c082a64f000b40801212060c000e0800593007880803a0817d110007bc80ae087e3c50000308080da2f7000460802f4d0989c480602dcc54001a08131ed000110801c080e629004e788008080e189001e28803c0861f5500023080225e8354009208009f52681088084080464500bb00808e080e39f00354c82b84509fc000c0800823823c74806e08959d700008080a60852b970001bc85f00cd52cb00000480280800c8339dd1c80020802ff9000a00802823541000aa0800517042bbc801c0818d5b001e6c800208003fd03142080043feda8005a08024df008f04804a62ba30002408008331129288018080895700ba0880040820e8500015080261e062c000a08000477b165080500800469003430801e08014a1001964809608045af005cf8802208024dd000d8c807e0fdf9800e628e1dc000c0800c2501e04c801c080334102c0c480a404210400540f93dc0024,
  0x82029f0000808024027ce801182c7d080108080032b004f0880b008001a30f18b8808201a454011c0800aab004334826201ef1800cc08000e92f2e00809ea75b5c002a0aa8f00012080032b01237c8034053c040002080756b0003a08012080044923dcf4802807c4c4005605abc001f6020ea4031e08000e561eeb8800608002b3006b64802659ec4000107e102000060800f1702220c8008080061100736c801008021b300149480b44c698c007809330c002c09aee5500001c80843cea2c00423d7f98003a0807fc007e109278006c08187ed001ce08116024874012003ece400e8080dd530004ec800208007d3005c60803a080004908000d30ccccd0050024acc005453dab40028984b34007808006ad0035f4804e0800161080034700f379001a08001a504918481fe4a4338046e0801247096f44811a2cda480004041c400078,
  0x9a9c60006002ab200066021724008462cd8c00360327e00010080033d507cc08014080f8270039c8804284a864000a080003508002d705a001000e0807415006b3c80d8090a4a1000014800a059e20006808018430026308060080002b0a22b08004172cc80024af3d40000c081297f000f4880140800101025400802a08032f9015d6c80060dc96000dc0802921070d28803e02b294001e37cb10001c08005d14967b880140cebd000d00802e7f05b350822a0800097080013707dfbd00ba049388009c080122b004a30812c593d5800c453c55000d458c658001c0824b690000f080360800449008094801e080041b005268807e080001f45cdec811c034994008a0801c8b07f880800a370eb400922f1cf800c424d5c000ce1dc20c001c080164f022cbc809c08000c7080010f04020d013408007f76388c481964d586000189e1a50001201af7c0026,
  0x8019fd08c460802a2be00c0084092e05700000c80140ec954009c0800a8b012034807618997800f6124df4028e08008bf0a8ff0802c08c3a800060eb36c002a083bfd70003988016023ae4001208006f70c39d88098080018d01239884a4080010f160a30808a08f75d300005c80ba23f5a80004a2dfe0000c0800623019fc8801e0804577013efc802612478000ca08000a708001c10286a5003c0807f3100065480323e12f0007c1705680042080283d04df1c802c0808ab500bb24801801dffc001e03dc3000a002bf50005a0801c8100bf34805a08118c9001cc88078080048b074fe880e01316f80016080017f028b8480440802221080a14801c080385303c5dc809808023630021948064080020900abe480de08091330014588060541de8000c08007611e7500805a069e9407800800ce3265e24800882de6c00220800dd31cbeb8802c0800425762fe0800626854c005a,
  0x1e38780024240a40001eaadd040028080023b8ea634803c36711c00020808e7f00900881de0809127002ae480028ae63800607f01680084080051b5bfa9080a008001392658908170080016108006ad01057100060806e2900301c8094080011908001af0bd475018e0802d490409c080ee08003df0bf73c82d0080263503444c803e0d6f880030091868000c0801b91008110803437f8a80030080a8d70006188026080fef500010c802405ce0c002e03dc9800540e94f0004e0810cc00260803199008228805e080201d00075c808c02300c0040080ceed00183c81be0c49b80046080176322788c801253023802ea08ef26f000034802e080273501ff38805008042550070788448080006108001910b29f9000207fe5c002401ec8c00040800ce51a67b480480800a1f0024248042d44540003c080496d0090d8801e08002f906b79c800e0805b190003508042080678100c454803c0800b4700d994800a,
  0x1a8afc01360b48b800bc08000c13c023081ce0800833ccc13c853a08016d30a834080040801543002a488062080028100db1c801e08007e1063f2880783cfe08002e64c074000c08008dd00747c809e080af5d0076788010080f280018080faed001578803c3b541000322e735c003c02749c00100801ff306c4a4800605b6f8001237a8a400328969c0008401cef800d60800aed673ac4804a0824abb0000f8806a5ec3bc002408351af00012c800817a5b4001608000df27d62080c60801da700f7a4800e02e37800be115ca40002080015100ecd8803a08e16eb000054800608007bb002b088042af44e4012839d85c01e40848eab0001d4812002a00c03ea081121300073880ea0801bef00087c80c801b3a40036027a7800120818bf30000dc80545f414c00463d602000182c8a1000320801ca3004b34803408101a5000a14800e,
  0x8ba205000018806008002d7080064100c9a9001a080136d000ea4801c080018d08001c902541d0032596a88007e08038570069d4808e08000972e88d08012080326f001d9480020eab78003602ca44001e1207c0001e1cceac000408005270c9c3c8006943d70001a080162501ce1c805a4fb668004e0800f2900fcc48066080067f07a9e0802853f9d0000208000c7768d84800678a6c0005a06ba140034076764002c1d93ec0060244d5c014a092da2f00002880a00800ed5001ba880fe082244b0007548256080032b169a7082ea0801f3901dda48088134ed400fe9b477000240ab4d8001201af14005a028db0002e08023330030b4800c080009d08001670472d500622390f8001808b5565000038803408000970800509021541006c0800b7b0020e8803808055ed000db880045dadd00042080014b08001bb0a829500740801f7b16ed948030080222b08ccec80160814021000138801e08013bb0ec2748044,
  0x1f7efc003c08030df000644800a0d5ff0000208004450048bc805a08059890006b881022389dc00400800af311078480ce88ce6800161c0b2400500802d65001f04802208000b3080046904b76900065d5304007a0800337534178804c0803e57002bb0857851b2a0015408000c70753a88020080098f013358801208023270032ec80066caee80006c3a33400582675f400240c38040014080fb0f00169c80880806751013344804a0800fad03e2e880a0055a880012080015b92cb5c801a08151b50009a08004068208005a080c1cd00822c806c25fddc00140a1075b000014801c092e21b00000c800e08225770008f0808eb6931c000e0858eef0002d880820800025080003d13dfad0024080aec5000b1c81aa09346800268cf4040060084c5970000d4801e97ca500046080069d00f3cc80380800a2103514c8030291e3c03c478e4e404b60245a0000e0720940046,
  0x800167017f48801e6c486400480807957017b04811e0811a4f00057081b80826f35000da081600801c8d073e60809e082724016808073e50005fc800409c062500000c8170080033d018c7c8186442960002a3731fc00060800115014cc080106bd3600024080008b11fb98802a0d407c002a030f9000120804681005b44803271384800240801c990008608028499c50007a0802c6902006c805208017a5000b588066080028108005cf00e70d007e080d37b002a30800e0801e491261c4805e06d51800ec08003b925f1008058080001f08000251cee7100c608007730281f4806e080050b1e804880de023e84001e08008a5004bb0800c229808005809a9f8009608017bf009bac818c0800581096f8484260530e8012c080003d08003550c60c10126047b14003c2461a400380800c11004f24803a0805c7d000d68801a66a8ec0040025d94000e08000e50800107022749007e0805293000c148006080834d0004408072,
  0x80157d027ee8809801d318002e08000c10330b4816e08000b50800115498781001e0816ab900188486a47c427c002e7319a000a809b490000e080020900a57c80060809c4900116880060c7124001208017e9001a48806408009230044108002080144d0b50fc8162080058f002d888010080e5a5000378800808064c7004f2880160269dc001403c59c002e08006110155b88030169ae80090d186680020b29a480010084f661000078805a0800de7015cfc8050087292300008c80f008002773144bc84600801237023f648026895c28000608083d501339c803008071210052fc801c08011a101e30c809008026f50288b4818e01b5c8007826619800280800241040b48802a86349c003616d8c80072080041b04890c8060080036d40c80c801e0827e23000cd8802c100003567ebf0802e226d4c002a08081b30005a0802c0806fd7003538812a08106610003cc80e608095e9003b088070083f580038,
  0x1837ec003e0802a6d00152882807d84e800de08005cb7216bc81320649380098082b04f00017880a80801a2d008cc8801e0800fa11688d4804e0800f430050b08024a6aee8006408022db00eb208074731a6800180616d8008a24e89402800891d77000024804e38722800360807f63001764801a08004e1110008801c08004c70231c0800e07820c00123bfb00008e2f004c03a20873b0b000060836c08049e100a068801a080015d080064100da8d000a081070b004980800e103c24003c0aa6140022080300d0049c880bc3ac87000540239c8002408000ef104b408004047688010a1b7844000a0806fa3002a30812e5dd204001c13d2ec000808021850026b4800c1d5a7400120847d05000070800c16f8c8001e100009d03dc348012023a08006008009f50e52f880240801387256390804047cc100006019e240008080fabb00025c8016,
  0x80cca7008c4c806e0800d21023b00802a08018fd0ab194801608040f7009a80822419d188040e0abe2401c23d206802520801cc9038c74801008000c108006cd02058d0074080d77b002da48010019d340096080109100276080480ea3f000205f82b0002808058a9000480801a047a0400040836e8d00075c80082b7584002e089770f000018807a08026b30993a4803408014d50c6aec804e0488a00036952494002408007d31113cc805c0802b69055bbc807608007ed20a0a88018080089b29b15880da080033b1efca480dc9d134c00080802abb027d9484ba0807e35005988842e0830cc0082d452d8002a7e828c00325c5af0003a642684004e080038b032c40802c08023ad008ee8800c08007510074f080220800be90262bc80180a761c00240801d7104ff14801a08003a90876208006078bcc003020b784011804233c00a208004eb074400802c082d1370000e880e2,
  0x22fb9000d808175db0025208018080062fb9a27081400cd8100046080021d06c45c85d855edcc001208004e1002db08138080378d0006a08054a19978000604c68400040824db7000e04803e304918002a080458f000374801e0db568003005f578000c11a1a00096081c489000364801e03d3280046080033dca956c8020021ecc000a082132b000a08801201b09c0012080aee30004b08002080d8670023cc8010080100f000e1c807208076330008b881167189dc002a033fe80052080e40b002244805408f0623000024803e260c0001023ecddc05b04c9d9401020808f6900136880120438b400200826aa300098c8034080008b02daa4806008016691626b4800257998800763fcb04002a0829731000b88800613557c002c0804fa90042dc8030072ed40004083c671000204802608765b300011080160801ca5000f0c80067b6678004e,
  0x8192af00109c810808003730180148432080007103d318804e4118ec000a054678001202be8400060800be900db488032081b2f30009f480461969680006080018500f30c808a08001cf02c0e88042080017f056cf4800601b0a80012637074002a080371b002b208026080e8750001fc803608015b5071b2882323e89bc004e080064d00bc5880e40410a000846f7f6800d40801a69000a708006340594001816d3cc00d2d6ec70010808bf6d10000408070d3de20028204038c02420eb168001c080ff650002a0801a1b7d5400122f1608005202b74c00560d7e8800700803db50045a8811a08000bf08000f1016ac5001e37ae0800081c5e48003a0247d4000202abe0002a082307b0002548030402484004e08003551c97b0807646a9f40002080322901d7e0803c08080a500354880480803ec300a5b8806a63ca5c005a,
  0x83d28300018080060800b2d00dc14804407ac0c00180b8f6c00760801c2b1907d08116bba174010e080082101f4a8800a0800cfb17ea7c803e23e948000421beb000905413b0002a080296f000b7c800c080751f0010ec80060823d830012a88014282b500016813c24001e0800287080040900e35900960802ba502dec48120080da2300531c8042080024b080042d024139001a081685300017c80f408535f30000cc80a4055d2400d2080041b019090819c1e2d78000c01f380003008000c508000e52e48210032080019106e4ec80b20843a8003608002c504a0048062080660100f7a8803408025cf0bd540803c0800cbb010668803e54cd040004080b08d001164803e01a888007008410330002288102080013308001b703a05d00320800dbd13a60083180800acf00643080de08062d500263c8028aedd0400080d481c004c084e8390000e4801e08089450028e0803609d53c001e0f6258008a080bdbb00012c802c,
  0x819e3100046080704810800044171bc800ae0808a41008a4c838e0800125080013d1a3281002425a058002001ceb8019893e8d801260be0940072139348007cd55d60000608b77a9000024802a1278c000780294f000b61434f400340800eb70b64b4801a08875d50000288030080b983002e48805e080085900564c803e080738100025081660448ec00120806e930003c08050251a20000c0824dcf000f68806411d24002040800bcb3c676880320819b910000bc805206c930000c08077050091688008221438000a93fe7c00620800cb3003a10801608ea1c003602b21800300576d8004e199524000808002a50716bc801608000b3021a2080c81fc0700076080031304e8c482d202314001b0080748d0024a0801e08072c700307c802ab966f0001004c77000ae080021d180f5480380802a97000dfc82be5651780034,
  0x40cfb400a6080319f001ae880ea08007c30f3c0c806c083645500012c808608012711892608030080442904fc008006476204002e2590f80008080020900c93880420818e7d0006c480be08000e3080035f031969027846769800c008026ad0019a880820800355cb10b4800c08010af218dfc8012080265300064880026a36240100202344015808001750dd7ec8006086de4f000028800402fa90001aa33f7c000c08423a90001c4806a01bff000fc08009590235c8812e08006472a6a3c80de0805d65003fa0806428c63800c60a40ac00b408007cfad6f0480480801efd110e5c80bc085fd91000094814808164e70000b480da056fa8005208007571dbe9c80189838740018080430700606c809c1f0c8c001a080146b002468803c08001070108b08070448d70007a0803e1d0012dc8004080010f4f1f7c802a08046c9008340800c0800101152658816e0802a9d015ad4806e0b3d10001e066ab4002a,
  0x8019ab0047a0811408000c107d9b880320800da30b2e2c837012f39c0212080300d0006b0828e14ad24006a080088334b8a080a22b6e84000c3ac2b4003c78bab40042080565f01426880384ef658001e0802e6f029fe4806c1a1c1400161b21d8000644eb84003c05391c002008015371dcd2c80b2080008b08001010613510048088e600026095e31d00001480220362d0002408000f10800599016f090036080151103b5a480540806a750008648038080024125b3bc80f608048b900480880ae38661402380a6751b00000c823c080170f003be4803a08193450013e080080800595008750803c039d28001608032630013a4806608004ff267660803c10d1480006053a0c0078080004f080009711574d0032cf27b800160806d0f0103a4807a0beaf800100246a8025a0669c401200800dd30028dc802a0a3780002ec4b80400660808e25000d98801408013bb0093d08066,
  0x807e29000eac81d6080079f2a5930826e405aec024808082bd003244801cccb844001490c224001c08003b3012d2c806c0813589000594807230d6b0001e082ec1300009c80780802ea3004464805c0bc8939000004804e02f1d0001c080356507fc3880660bfa0c0030080020b2a498c801808003e50073bc800e0802a650177408016080020900989480020821a910009d08012080026900885480a2080002f978728800a7042a400d208016330016b0802602739400660fafa8069a0b874c000c080003505c3f480560806d5d00cee08012084c50d00013c8004047c1c00aa0804ad5007ea0801208000df15df24805808c803f00006c802039ff1c00360764e0000402323801a02445e8003a08040250023c4804408cd340036080290300ffb080100810e890008708030080076d25f830801408018fd0b5df880100803f7900385880360815dfd00195c80560822fb10000d0804e57dbd4000a,
  0x80130700101482060801dd70138988012080064900a424805208000711834808032066ebc00120800067038f18802808011272df618804a04d97400883452c4000c0674f4002a081136500037880120808d5b004e6c808c92cc0c02c2288a3800380800fef007678800412786000066c371400120286b00008068ba001680800685006590811a0801d09005a4c802e080009718e1c0800c0800dfd19363880f00800e750206e8849a5c5d9c00e208da50006008045ad008610806c08000fbc574f880140806073000350802408a61e1000038800a04845c003c08002dd494c7c801802c97c005a0806745000a38806608004690042548012080015b1abdb8807a09326e30000148082080080f004fb0805a08820c00660800397009bd0803e44ceb40010080032b3418a481b201d110002208006df05f5d4804a08077f3002b28806408008e901da30803208038d70069ec801208002dd004e988076,
  0x7a1a4008208100b700129080504db3300036156dc4015c080a91b00035c80180831ab90001e4802e29b620000c0800af32b09c8804224c30c003c15ea9c004208004a34974a8800e75136400d60510c0008a08058d500792c8012080206901a958807a081aa9b0001cc80ac7cee640042039858003c080040f0a32c08074063698009405a27000840800e27002bc88026080078d31092480ba0801df90a88488172040374003e08030ef06a5b8807c1884f0000808000bf17e000844a0ce02c005270bbe80002042adc00120810a8f000c2080700573c00018216030001e5c4204002a0800907091500801808032c9020bb08018080ee0000608042970018cc8036bb9668000227fefc0004080063d020e14801408003ad00900480120803599075830810c080027704c8d880d408021e500487082ce0648fc00320800529050c30805e,
  0x80004778f3f88052080bd670001ec800805a50c0024080d3150005ec801608000c5044e8080620800a7f5d5044802808000df0f43ec80cc08823c7000024816a0800047b32a0080720239b4003474f61c003c13914c00fc08303400ce0800fb308ee8881b408074890054c0801822fb30004a234afc0028c51aec001e080415904adf08008082f6170000a0805a080025f080034702024d003a080008308001a30845e9000e095b22100002c806604c3d0002210a15400b4080b5d500044480060800eed00766880180630a8001e39ac14020008001f702c3e48058672444002c78eaf4006a080026511451080360dd9c4012208016d90701e081a208997c00304ec7a400c808008f9002c14802a0800409050758801c08001cd080033d016ce1002c1031d800660811dad000994801c0800c773ef934802a0800119080014b0396f1014a01e354017008d1c400e8080922f00020481b889ad040144,
  0x80184d005584803a08000a39f2400800c111a08008a0800d4f15d0ec81221b77900154080a715000708804808005932a42d880028c27b400540819ee500055c801008002ef016b24838c08d88b700001c811a0800595045d4081c80802eb107e6d080340800a817733e8800c08006b90478508018080002f080043f0a9501001a07b67c0054080033d23a70c801645ea480036bb712400600800f5300bb44804a57660800429185d4000a391b600014080794b017bd8808a392ffc003608016f703abf880460801d7d00d8e48002bd69b8004608000ad0cc80480780acb36d00000c8024183abc00da043930010808023590094a081b60835c1100008c814808150e90009cc80060844df50000488062360404001c0800047080021d1615d5001e9924600018080074b0e40f0807805ce800062028db400960800b93101470819808a83d30000a0829e5ede2c000c0806fbb00612c801e0800b990329d08014,
  0x556e80082b4c3fc002008019c70ad96c803656af080024080009d08000c103f201003632b4d400820f099000ae0802a8b026d6c801a41ab000018cc47b000060800d0f001214806a080035516d730806c080009d176418807472c0d0009a08029ed0a767c8068080af99008c2c80a00800d3f081dec800c08b97400300de9e400560804541003e1881cc0803ee102709081d00800d8b00b03080ee0800a7f007a948002098b0830000108006080035f211cb4807c0316ec0120423ccc00187de56c002c037eac009059431400160800d8514b098802c49e2c0017e0801c45001914821e08394b10000b88012a6b5e4003678698800181700f8000c08009a3312b3080d6570bc4003605eb480036080058f00f5948174080005308bc5c8218aaa7e401301fc914017621b52800b817e6c80008080969d00444880228f99340008,
  0x80332500047c80b408420c004608120170002e8800e0c635c00401a0afc000c47ce74004e0359e8002a1000061384f0c8056308158005a08060bf002224834201a8d00006080111500b02c817a0801ec1006f50806a26d09c00360945900006056b7400a8129ec40048082becd0007748060080189b11d0b480183a3134000e08050b70053c88082298aac00360806d0d0004f8800c080085f057b1080260c59d6700000480e23c59a0012e093eb53000014821008f7c401c809e954002408007bb0ee28c80ca09ea30f000018809692ce2c004e08012cd11f850801e04ad6c0044451d440046080c77f0002a0801e7f557c00ba08022f70086d0804e09c35400260276c8001c080d30002008002b3199330807008064a300093080200800527238bd080be08012710032c4820616b48801cc08007b500b0d0811a054bc401b2,
  0x804e0500ffa0801808003b910597080b408002a500a13881442cf98002dc08000b30389c8819201a7f4002a0801777097af0807c383988002a080060d01f7ac8018094f8c00a805bb2400f808f00c003624d388000a95394c00420801a11147d50800e0804b1302126c81e00800359004dfc801e080772d0018e8804637d7840008080564d01b30480100802363015b4c80021a5fb80054233bf00022d276ec00360800e3559df60801e082094700008480ec252fdc0010099f6c00420800c2f155568805008ccf8004e0800e4b0148b4802e6f38700006071994001e080138704b8e880c608003a10044dc802ab7a458017a2b49ac020a080008b01c7a081e002d1e0002c080089b46a248801c080007f080015d049fb1003809a8151000020801e02ae240028080019104029c802a08001eb00bf40802008008cb2bd000807808001cdbafb5080c6080009702cc2c82ac,
  0xbe6d803b20978e40062170630001e84683c003a08aa200018080d709001830806208001d306dfdc80340821c4f00048c80b42ba54400560809e51000eb080b408002ef38484880a2080022d08002a502720d002e0804a5d00be38805401a640001e0800f5b0030cc802403a86c00145948440022080094d032df080260f698c001c026b140020ab0e3c00be0801da7036ab0800206e9e40082080b885000378801e08001eb00857480a87eccb400a202fad8001406fa70008208000ef0800239084ad501e099e49c03de305730001208093b30008ac80a808001b110bb64800e08361db0000808052082499500006c80ec081b8bf0004c48028802adc0044589edc0010023de40014097a6c00060800679004c18802a6887b400460975a800c83095c8001c080096b2ca6f0802c437f6800303da288000a0807f8d0002ac8062,
  0x1f88400243081b400240801a2f0378fc801408064c101e7e480c0bfd824015008016f7000c7480ea05729801ba57f71400140804729032fe4802808000d3a4cf4c800611ae40006608047bf02ff64803c08af97b000054800c08104a100018c801a0801c4f1cf390802212fb1c00ba23cb98003608009ef03c86480262d0040012408e038017c0802e0701378081f00800db7015ae0819a19a7bc003c0800aa902964480181c4434004002c73c001eccf34800240800053162b4080e00800833013400800a080351d017e2c803206efd8003408002ab43d460802c02909800dc0806a4b000390819e080422302a7d480c2069e900010815fd000327d43c400100814aa9002c0480083caf1c002408063eb00061c802808015cd09d4948086681478002e083aebf0000548014080bd6b0018f48034080038b476814802c086ebff00009482ac86bedc00d2,
  0x80f0a3003d0c804608003f1021888800c115800000e080309500919c80362dcef80034024630004abc702c001e0c0ac0000408064f7003d988024883a70001e31c4f40042752790002c0800b0319fe98801c08010bb07d2e08012088097500003c800c08208a30004148096026e38000208002571ae42c801e03b2a8007e034fe400040806ceb016764808c08008db07c57c820408001df01f07c846e080b08d000248801c080075705acc0801e04abbc006e220228002a03cecc00460914b80008080042500e4b8801601ad0c004e0802e03000e70800628742400600803979028c1480cc09b79c018208006bb63f14880060816fd900058c802208017950020e88096b5bf24000e08000bf01f5d0802a7b686c003008013c33534ac8024080024101bf04801c2b06d400ba0bee180290080011b08002b3023af903dc08061570005d08002080296f0044ec8004,
  0x762b4000e15b0b00036080023305a3a480060274880046081d2c003616ff200084b5de98000e302e64002206ec28003c0800493040e00802008014210053c0816c1449a80012081ca03000984813e0800fef4cff688180086e3800261b0f040006080403103e47080280810073000a20803608179450002f4803e05de7804cc0fd1a0011a080a28b00048c801408002d708003fd0108dd000408004e101992c800201d4e8000c08003f1015b60809c0805dd3000308800c9726b000640800301049cc880cc080159b293bb0801201d43c005608005c90610608010081cbe3000300806e16613c0040080637d00273c804a0685f000602ca41000400802fb30277b0803004eb1000662945c4021227f680042c0825ebf0002a88084041f20007e09e4f4022c0801ae30016748114080259702bd7c8036080004f080019907d779002608001f703658c8024,
  0x82b0bd0000c0801ed2312c00240800f29002c0480240807cdb001a94801a1041400058023a30001808041e7004620801408043c7000ae8801c0800347b2b600802a080a65d0007a480082b6a74003a08005fb0800745003679000c08112e50002d0801e080001d32678480140800a3950f6a4803415b40c00246f12e4003c087903f0000fc8006080013d15bd488054086a2850001b0806e08183430027ac80340810dd1000ec48044152be40028064a4c002a08057d30058208012080010d05ddd480e6081a26f000170803c0800c070084688034080032b023eb080200801b7f0039b0804e08029f3002fbc80940845d1f000084802004903400284252d4003080088c00c0080375d000a8c81161733f004089d10200034080059f86cd788014d47fd0003c08007b502c048801c08232000781b23d000e008045f50099108078082b0e500020080280800f43100cb0806008001911fc2f0803e08926810000f48184,
  0x83efc5000108807e6bf28c001e080005902a660800c080035503fa988008569e48003c08013df001ac080160314ac004a0803637008f80802808105a10001b0801408007ed0079a8807288ed64000a080a49300075080b4c2194800e6dbca6c00be08000e30b7ea08048b2e5d0001e26cfdc003208034630005f0809a09a1ac001e080003d08001394f2e41009c080004f08001f742880900860812e2f00019480e208000d301c2788048080274d004a2880a80800bdd04099880680f53d80120080a76b000ab883e4099b00008e0813729000d5c800c09ab5fb00000c806608067310039008012082f1f500009c80563c23b000160218f4008608070c700eff8810c08014a10016e0804408007c3309b98800c080060d01ccc08010081dd590017a0803c086f3410001c8804208003c70047dc801a08050d5003430806608087770012648024d26a9400466eb6b0021806f2e0000a080013302387485c6b32e8000a0,
  0x80024b0a2f88804c0806791002670802008000b35c0cf08084080040f03a37880360665a4004004db2c006c08001a50125ac80ae0802f09006cd8805408094690043e080360800c11002a3c802608002a100e6c8802a43f35400481b6c94003a080065b002430803008013d900fa50813a22c33400601aed5c00c00822921000074812a080a0b700589880c82db1f8053ea2e13c00b008026ef02617c800a04ebb8003c0802c770495908018080007f032940802a366cb400500800c2f0019548060080efe100060480280804205003354805a080232900697880183703c80012080927500168c801408006cd0938d4801e04b7700006146a74007808c55400700858c0d00003c81da08727730000c080740800a7b0648e8800c149a4001368d93b40006080c941007608800c080f6970002d0806e080032900a564801208006854c75d0828e0309ec014a081f1f900008082dc0230a80058,
  0x80015b00d8588004c17040002a0a977c000c0821c8300045c8038080299b002e6480040aab3bf00000c8066121950002ca563c800480800ed10d90a880120912c99000044808e4e90a8000e04f63400a604038000e00800c91001e4080cc0800869616628829ea1e074001e080f5630066f080020800f7f03c424800a080248501768880260805d4101f0b4804008029d504ba748152080011902b3b8800a08051d300030c80480800a7f2459f4802a1da39000366b721c0450082a99700042c807acd6990003617fddc00881cc0d4001a080043f00488080ae0803f3b001804800608003470f1fb88034069030004e0803f7900bcac800c4cf32c001e0811fc9000540803808334cf000070816c4c306800bc0804243007d00811208001510f6bac804a1134680006022fcc001209cc6800ee080082706af2c818008064090002dc8176095890000c08006470156588018,
  0x22538001e0810777000d34809408123e90014c4801a0802db3005c9080d0afb6f0002a01a484001a531628001247d85c000a0597f0006613275c01e80812c010002ec803c0aba1c0006086c4af0000b08010080064d0b9cd0803606f03c001a0800aab0041f080180801fe707ee20838e080105101a4cc801202dae002f60a0244016c08006cd00294c804e037d4000120c6ad400020801e250308a8805a11f2ac005a03a670001e09f334003008001396f6634807608005f30031c8801806dc9801ce83799c011408030e500099c80b608000c508001251f08b9001008ffc950000188054080317f000480805c080599f00afe8802208000b30cb90480a466a96400480829183000304801c92eb84006e0833e5d000188802a080061f006d0c8018081713100016480420803703047c90803679616c00840802bfd0011e483f0081068d002984800a0802f1100055880b0,
  0x2044800060802fe7004ca4876e080079f388d4081a6ae795400100800d011103dc800e01e72800060b66840004084e5410001748050096d64007c08023dd009ffc804208f6e80068595508001608005f323c10c802a08994570000a88044b4bf9000460804325000ce4804a01c990000a1fb6b4001a08005abbd7c488012085b48f0001dc80720719c0009cc37528016e08008270dd2f4854401e9540026081d7f10000c880580808675000a08804a10378c0052085248f000030810a080173319945c8048106a14004c0804fff00105c8020c8fe9c00ac01dc1c00020801d630009f8800408005570913b0806e03a954006a01986000ae092fa4500000c8048085766d00003c804e0d2c78007e08008dd00b034801e08004cd002fa080b067444000120ae2fc005209efe803fc15798000143813c8000408002ab3130b08074,
  0x80dea1000150806c111078003c0470a00050407800000a09450d300000c801408017f30075ac80060803229003cf8807c0831cb100024080604c9e00028e41e8b40486052878003c03eb20002002816000100c570000380801f0f053e10801201a4bc00060800fa1046ba080041b33d8006c0e4480000c08188ab0002b88008080078d00eb78801c08009490019208042080337f02e344804208de83b00007880625872cc00660809247000e38834c080187714547081760801e4d00b92c804840f5c4001e385b080198d5f4e80180080f595001738800c7e3cb0001c0672d8003c434940006205765c003a0802e3f01be88802a08016a900209480260803f0d00c1b8808e13e2dc003c02e194000e2ca74800547606900034080033709166880200822a5d001048807e2f5b7c006a0801cb7004848801e080006707e1a4805a,
  0x827fa9000cd08076040ecc005c0805323024e8c800a081809b001068801408005cb023ff080121cf3c400040808a410002f480aa044c30001008122890004508042140b8c003811920c003a080ff8b000918803605b86c002a0f81a8000e0d42ac008859b98c00268c0db0003c074ff800c6831a1c003a6b9778002a11f9f4015203842000ba080040f1a4c4c81fe080815f0019708240080067f0e8d50832405a47800060805a8500233c8004020604002408029d7010dc480723ceb98000608001bb0800293008a0d000808013571428ec802804014c00840800a97010e3c804e080e45500010880480800b8d041e38802a03e64c00120804627001ef080086f8080001e080480702648c803640f7f800a03e8ab8002408104ed000510800e98d1340064194a0c001e701c700042082605d0000cc823008732d9000034802e,
  0x80063d102e5c800a08003730552c0819a0809caf000364819808001af013b14800a080894d000ac8800c0387300084080015d0800185026119005408008bd95400080362a969c001e0800c730049f880240800281080065500df5100d8080065b0274e08086023ef402fa080040f0ef060800c08000673e0ba8800a9c5d54001e2134f800301000035691e78801e21681c00680801163006a94802808031210255cc80143db6440064083fe0b000204808c080222b041a5c803a080f2ed002340807e080c5db006a44801a19ddd000221cf2cc00023def28018a15fbac0030142af4002a080047f07b78080066a7ebc00fc0800c89011a24804802a98400c60802fcf065fa0804408004c1710728801e08031b102510c8034026acc0006081c39d00094880243cd9e00024148f9800980804be90007b8809408000a71e294086180800f0d0098d0815c058ab8006608028c0036080031d9814208038,
  0x8864c004208c9d8000454f00000562d32b4004e02d608002809e54eb000018806e080205f0018a4800a0804f630013f8811c08009d9012dc0801c0802dc50226c8805a61cbb4002a080033d0a860080120800ffb01d8448026080015b01ded0803c081ce9d0000988006080120d04ac9c8010391854005422a63400384c2d04001e0801c2d000de8800455edb0019e0802a2f0308ac80c80897f40048080051513405c80040800c5b03e424807403cab4003ca4e69c02a60a9e80011408015f708c24883f65d440c002e027b10003208068e100064c80580bf7b400560801f970011b0800a080227300e28c80ae080051501c860802a08006652806148006156a8000020800e4b005eb4801c0801d7100297c80300b96ac000e085b9a90001a88046080311900081c8002080235900794881840800283017970801e080010d0d52ac800608125e7000798804236f4ec0008,
  0x8003294f68c081c4abf0e802bc04b840001ab70e24001e11fc3000240ebd380042dba9fc003408001a30b2a1c806602d6f0003808006f1014960803c08000a308003e5037d99035a09ee4c00c0080230b01e1cc8018508dfc003a080061f0044d0800c1870c8003c0802335070e00801808000f1080058f01be110006446724006008000e91686cc802c094694003a082da9300010880b696f7cc00180800fb32f5474803408012bf0116ac802c080b93b0001c480100802ae300227480ae080019908001c905f2e1003c08002338043a880181574e80054353f100024035c58000c084583b0000f08072080077302148c808a0241c8005c080a7e300bc0080cc67ddb800220592140006080015d017358801e06f4bc00fe05aca001f208002413137ec82b6d8e490001e08a15f70000248024080002f0800623083f7d004808005d115fbf4804208295990001c88204067e900032,
  0x802773005df4800601f3c0006a08069d3016ddc800c0805873015b048044082209100017c806438052c003658af280056080644f0037dc8040080031d0062dc806e080127d015fb080541f9fe800ca0800dbd07c7f4801808005ad00cec48014100011902de8c81d4a5533c00107d36f4005a080003d0f9900804808000bf0582f08072097546900000c807e081005d0000f080b460fd3801b808011470072388018080bac10030f8802808018d900130880360805ca700108c801e08000c108004a9034411002a12ae6c02601da89c00fc0801dd701b0bc8142080946700db00807e08071f500458480140800665043f0480060803e810006708042080089f16608480e408022db00525480dc081223500039c816a08e75cb000028818a44a0cc001208003c74c52408038679e5000700820eb70000f08054081090d001f98807808238e100055880241671f0000e080092f011bdc8006022d08000435a7e0001a98ab840136,
  0x4d85c021c07abbc004a080167500139080961a1bbc002e89fbc8002c0801163008590804201fb2c00420800b5701b32880540800d3d003c80805eb9ba64014a0800ac15881b0805a5fc6dc00de08001a52f274080142c2478004ea5a0f400600800355d0855c81900800dc90067ec82160e7510002c080220f0285888034080008908d39080380806ca1001f40801209453c700001c807e080705100fb20800a0801ad70f789c8038b0bf6c0054080074b08c5e480420aa5f000d008006d30237f081b80801a230026608024019c78004e08068390005d48016045f3000a445b76801601baf08011a7d316c01102429ec003010fe9400161268e800142087c0001c1377d8001e08005d54103dc806208003b900e3a88028080035b14764880260800f3102ac94804c0805cbf01293c801a04e020019e08564d100010c81cc0801c2d00f2ac82c0,
  0x8003ad07fb3880100c25c8003201ca14002247886000422cb7f400020804dd7000b188040080a09d000b8880180ee5a80042048ad4004e0801f510ae6a8800601dbd40048080bd1d00099c8270446bbc000e4bdc70010008006a18c907080da080694f00037482aa0802a730012788018085817b00010880020800a8506bd1480a208001cf8641d0801e0839ae50000c482f4080018500c17c8018c3b164003013289c000a0801bc51be6588032082ed5700067c8018151004003a71fa6000600356a0006e080024101aa74800a0800e2f009210801e08027b300e43c8002031e700022087381d000024801808008f500257480a41621c401cc069684009e0802e5b0208a080220800f95005a0c804203aea8008c080021d35318081f641264400c80ba19c003a0800443012930801277601c0042080160902eb4880180923ddb00001880b0503b5800be,
  0x1a41b0000208168d90002248040757194007e8d1650001e080024b084564801408009eb00464c80820800de5084798803c08001c1080052f00945100182f5560003c0800a1302269880205dd748005a08139bd0000dc80166a78f803200803cc70309888012080121f004b64801221e9c0005a0800a630961e480c40b65ec000e01a8780154080006503a2c080d408009d900a3e88064081fc33000690806215f6a40006080390101a2008028080094d96f1b0802c01dc7800401f80a8001a09f3c4006a4f37d000180eb920002008018770326e0802208003f5072324809cc4d7cc001406c2b40138080b477000a7c833c5129e402a6080005306e0d880c008001c9013358801801dff80004080051500e0708096080064106150c809c02d2f4001e01c23000380801931002bc080e402fe58004c04d5e00006080085300632480360801b050e53c88080,
  0x80064107fe7c803a0fef4000ec080070900a01880b413f300004c08078d300025880020801ca302b8dc824608024b5000dd880060800a970e36d48022080040f0c89e880c6d5024c003013ad6c0048095456700000c8012083b73d000078814c05c51000760810a8300056480320800115054100807c5bf27800180800e21070818811a08000f1080055d0194c5025808180cb0001a480c05afa44000803945400780738340078080b63900b464806c1965d400100805b0f00084c80c608017f5001b008084077e08002c080008b12f92080100800d5515ee8080c20808785001cc480d60800a3d01a8508186beac7c001a830b1000100803eef02dd5080380801a35048580806c081fc970003f8800c0801115001e50804e080046901847c8006080dabd0075c8805a080044f03725c800a0802b5501e12080d808013ff25fcb0805c084a9cb0000b881ce3ae194040e2c3e0001541ed1b8002a080142f0043a4808a,
  0x44e5c023c1fbed4006c54d46c034e080493d02a3e080520800e5d11f9048014ad8414001605daf800bc08008410084d080180dce8000060c6b9c003453286c00e408011c30010a48008220d3c002e413418004e080258100d65c801e341d0000a80800517008070800c081646b0017b8800208099f100ef8480c40802ee700db24805a08223ed000e88803e8e314401aa1f6cb80106080160f06831c8048080023b0964d4803008048b900198c80180348cc001a080047f15ec08800408099d7002160806ebe26bc005808026f503a4f4807a01a8a000040800e9526dfd8800c06e280000e0904c1d00002c80100a6f2c000e2a61b800d00800dfd0125b8815c080026b00915080c6080007f08000fb29fdfd00060b1f18010e029094000e026f0002980848dab000210803e06b08400600802e570007e480a8cb5eac0006a539980042,
  0x5233bc007e08001fd800b8080629ad974024008000d30f9814823e08002931731c0800c0239e8000608000f1938c948032080e6f30049e8803008586550000e880644fde500014082aa8011a08002f500c10c81de080010f017a18824808011fb003628801c080257302dc3080360daa3c001e093b58001a0800fbb0032b480460800e2714dd68819e283dac00a82beeac005c083431f0000bc801c082c56300017480020471b80036053ddc00d8080044300dcf4806008007450048948012149f4800220474fc0080080026936662c8184035364017c2228fc019c0807d1d00201c805008009c701528480640801bf7001a7c81ac0808335012484808e080006709e610800e08c772d00005c80120242b000b408001070308c8804c1dbfb000320804d5100c764800479599c005c0eb1fc003a0bc388002a080a6d500039c801208b0f4d000060809613899c00b4,
  0x12a32800f0081617100015880b8083eb6d0002b8800e0c215c00de81775000c4043a58006c080041955f2f082900811cb90006b080b8080001f0cd080800c080025f11c9e8803c08000250cff3080c6080361105121c800e08034e1001c5880606e8168005468c02000280870303000090817014c35001540803f8b025a58810808116030003a88056525bfc002a620a68002428b4d0001008000650d899080240842503000168802a3e6904003e08025b10fb3c882b0359178017a0ad5d400aa0800a5702aa30808a7c840c0046021db0003e080018d02df14819208003f1093e3082500807967003030807418f8f8001e095684d000014800ad640e8000e080027701002480460801357064ef08120da4090006e0615c4001c08000590625d48008085b84100010c800608001f700f8e0800a080037300f3248026080016102cd408010510120007e16fb540054,
  0x54e58005c08004e128bfb080640839f3100004882ae0adc14016202ae0800100db678005436ab60000620268c005403386400300800425014ae480960c822000080801f7500b9f08022080083f0ad5ec8018080ab19000894800e081f72d000080801e08021b502938c806008045af0074bc804808002dd01d18c807c0809319001524800e0801d690e8d20806604a20402fa08001df035ba0842c05723800289c3b28000e04d08c005a08000c10a8a18809408002f50fdf8080300904200008327a70003408000c50fd638805a526aac000c6a5c24000c0801d210195848032080b2bd0057e080880800305043cb0801e0801a6900693c80aa084c01b00014080c03301400010081013b0040e08042034d940060081024000e08016070013c08058030d50005c0de368001008000fb6b54b8802c0800281008420803a08000c508004490180fd014a024f780020,
  0xce8c5c0140d6d8cc01da20f2f0033008228bb000070802a080009d08001df02eff500546a604c001c0800e271b087c80128121a800a20800e8f433614803e1cfdc8018a080033700869480420800dc707e9608032184a3c0046055830002661eb24000a08002c518c1b080080801979075bc080040a1a48005a080349d0061a48062be22c000160800d2102d42c8018830c64002a0800b3f22173080020801fa500673c80841289cc007c83eb6c01da0815bb10007388102080085f58067480c02c433c034a08005f3013340804c19af2800303a34b80020080024b00f48880780801b31008ae880341984b0007808018710a83c080320800dcd00974c80ba08003351055f8803607b68c0012080194503176880460803acd01c23c80183b216400264ddfd000480800aa900ac40802408105f5001d388018023ee8018607b2d4024a08002e3009b2881b0,
  0x658658040c08215f5000150800c165be80014080008b08006a101b2b1024c081070b0001588006080d48900524c805e0306f00042549144001a080065b4b97b8804603a5840036080109300b8e0801a08052eb00033480b8080977f000624801e4b2e800006080928d01002c814a08dea0001208006df05271c80480801ab1004fec8068081413d00013c810008059e301ffa4804a100001f3656d8846609139ef00003c804a09c6880018080013908001e70163d9001608001a3009b6480ea08000df6e71c8803223d53c003a0d87e0005a08023510048b4804208000950394c880f208000d3011fe480180294f4002e08b2180014c4ab30001207595c006408006114b5b44801e032448003e080077905da0c809a082942f000cd8815808009350048e88036dafc9c0034363c6c001e080017f0240d8807408036e30007d0803a591c840126271bf00026028dd4008e0a23180042,
  0x8007bb6535208024179e68001801a35802d610003a10d3eb4808643c0d0002844b7a0002c0214480066080285d0272a4819e080046301750080a6083ad3900003c80900814e7300023480382c16a40022218160006201a7bc010e459100008a080003d22883c8022080586d0007c8801a01c4e400186503a400a008008ef733c2c805a08005ab0540f08024080015b0236b8800c087813d000030807e098cb8900000c8014144fac004cb2179c001e0223c8000e0d46a401c6051b1003de0805197005d9c835c4a3104000c08bc7a300002c800601ac98009a5584140018327414000c099f0c000208004eb01161880100db25800020800ffb028a14808208110690000f08008080002b0800377081801002e0389ac00681cfeac002a080128f0381808066d8565c0076080b28b004e4880bc0d2650003c076d080108,
  0x804ad5001f888316080244d00c264802c86f0fc00460811087003768810a0cb7940016080006b1043e880147844200046080161900ba54809602b368023c01b4300006885efc002404b2cc001c424d940012080011927e70080a40c72f80136059a0c0060256854003c080011b08002f901ee4d0008080089f03edc480d2975ee000a228f12c00520802ff9000cd880300800dd5031f3882bec95154001e08009051d50e08014ad94c80066081590100013c8046,
]

theorem S0 : RSFrame.seg 52065010000000 52065010997936 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504511041010100455414450104554504551455554051450511410511414544551441115451115414514104115540515005514550455454514415551155544555551555545555455555555450515545555451555555455515555515554555555455555555455555454555555555555550551555555555554545555555555510555555555451555555555455555555551551455555455455515551555551555555515555555555555555455555515551555555551555555555551555555555555555554555555555555554555555555555555554555555555551555555555555555555555555555455555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065009991808 0x0 D0 7574 = true := by decide +kernel

theorem F : RSFrame.finOK 52065010000000 52065011000000 52065010997936 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504511041010100455414450104554504551455554051450511410511414544551441115451115414514104115540515005514550455454514415551155544555551555545555455555555450515545555451555555455515555515554555555455555555455555454555555555555550551555555555554545555555555510555555555451555555555455555555551551455555455455515551555551555555515555555555555555455555515551555555551555555555551555555555555555554555555555555554555555555555555554555555555551555555555555555555555555555455555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065010 * 1000000 ≤ n → n < 52065011 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065010000000 52065009991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065010 <= b) (hhi : b < 52065011) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065010 52065011 RSData.cov b hb hlo hhi
