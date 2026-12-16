-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999871
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:32.317711+00:00
-- url     : https://prove2.me/submissions/aa010f6b-165d-4a2b-bd84-0575018cf62e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999871. Every even n in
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
  0x80051b0b29f880fe14ae6c000403a1f4006e0e27080060080538100072880c402580000364350cc000e0805d6d0002d880460341c400062b7a600036080279d0018fc80060a7838004243812c00184cf7c400900800d13001b9c81381c46ac00180812b99000c9c886c08001f31cfc3c80221000035263b38800e05fb9c003c08414c000a0800a8100b550801e2a2904001eaa3148000e080538700059c801008126ef0004d4806e3e01a000600493a000040803611025ed88018080014b0800259035b0900480803d7900bd78803cabf1e0000808005bf00adb0801e01d99c000c1080d4002e0800035080006505ad21000e080a22f006e84801008000f11a753480264223f8005207254c002a08018b9021f608012080a2af00378c804808007bb39243c8006080e329000f608024181b4800601bdfc8002c1e9a40011e080e2030011949546,
  0x80467f00603082e4103928001008004cd055b1881ec0800ce500f75080847693680104080018d08003fb022f01005466bb780268083a54700067881f8080095f0085088024080016708001f70385b1001a098134002a0810bbf00392880300800607003098801c0840ded0001b0800201cffc002a0801b410c876880280802113027828804401f900001c08097f7000d3880a408002cf39cb80801e082d359000284802e08006550042d8801a0803103002e2480a80e7e24008808006470c11348188097556500001480a01a85240002395600000a5830ec001e0800685006e10801a2676bc0042080152b0092988004080094d0255f080541ae098009e080058f003fac831808028df006e5c822e080009737528081e0b8e5c0001809c250001c3ab5b80002080042700f6dc803602bbe800640800623002ca0801405777800181dbbe8001008001a305c3b880241f7a60003008013d90e7600806c,
  0x80017f01219c800a080035b0663f0800c08089fb005598801e080245f0013d48014087815100003481b4080068500cf0c800e098ef0002a08b775700001c809a08001df09be68823c0801da700b8108052080017b08001b100b01d003c67d46c0122081708f000350838a5d8c54001608039a1000690802c14e6880058080158f26c298800c4bc1b0006e080d495001afc804276edf0003a0803cf7010584803801fdcc004c0633e4003612d878007e0931da900003c80020800053b202e88028020e38002a08008bda3fd9480aa0800b1b009c508076083aa4b00009c80e60c678801ea04a28c001a08ff60d000010801808078a100efe081660800c4108bb3c806808018b90061fc8022080049d02430080a2072dbc010827933c016e0800407004a10801e080e4cd0001a4800e08024c5000ab8807c3ccd80000208009f5169504805a0801583011198802a08033eb00787c80066baba8000c13c4500040,
  0x8075f5000270805a08453bf0000cc804e080179b00e28081b008001fd9ea72083e40399180050032618003c0800aed0017c080160811d650040d480448ebc64002a8f2558003c0803091000c40800c087900d00005880100812b230009d88062081a17d00016c814402719c00fa0800b1585dcb88060080161322ddd8801e487bcc001e080300d034590801e094e34b00000c8014041fa4015a081b9f70010088036080224b0070a480b608210b90000a08124080edc50004f880c0080067f78fc18801a07808c005801e2ac00200800a93d728dc804e0800125013a4880606a8398004e082d85300007c80dc080008b0465cc82e26822c000261077c4004203ae70001e2aa054009a0809e17000180802a3fa7640078080024166510c80c23044c801680576f801b611b6fc00106eb65c005a5ad51800380800eed0d98088118080038b006fa8802c08003df01f9308066,
  0x8003d70984cc800c0800851033354802a080013908001511903b1006c0491e800140814d37003350801004fb90007e13227c00061151e800aa3e353c0040082c07b000264800e4d18f800820e5794003c08004450af5cc8018080019915edcc80060b57a0000e08002cf08003cb00a8ed004e08d5e59000028800408002417e80a080d80f4fb0000c055f08005c0804d830014e080fa5acce401a0201fac019c08089d100096c815606f648001a08ba5f5000014800c08001e709c1248010081ce610001d4806e09aa8001440627e80354974b70000402722800840aadc000260879f0300002c8016080002f4026a8804499d3c0003c049b98000c024c70001c0801a6b000b28800c08009ad0776a08048080051110da308092080492b0023cc814e21657000380b132000340b4438009e080205f000b74817208080db002b68800e0dc8ec0016,
  0x6d980c0006080095f048a80803c027768003e489c74003a0802e6f032a7880020543f4006c08010e7022a74808411f0ec00100809991000b1c801808232c70007d480da05c71000c64b9644007008007db0062ac833c08000e987f33c83e009ea3ff00001480160800907198960803c1ff2a8003e0800805001e94803c08c65c001c0a0e54001a0de3f800540802abb06e120804e0800257011864800c8fa8bc003a4b56b800bc0803079014cc080fc08033a1001b08801c1173f0000c3aab380012511d04003c24cdbc001e0830581000060800c0800c313b3508807a0811a950000d4804e08004e11790088022080023b01f32c80c80822fe5000ff481fe08b0b801da08008bd058ab4846208fc5000040a8d98007e03870c008c07727c003c0801e0b0020bc803a03a0f8002457e760001402b948001c0800a3102b6808012,
  0x806b750002cc80d80800527053894805a080f60d000dd8800c13a290002808002dd1b8820800e0381a4001c020424001a03a38800480240680064d55700004a04857400cc08020ff00af54818608001cf30ae38826e13af4c0062b7f008002a080d235000e9c801c0802fa500e274802a08001fd12adb8802a02e41c00300e228400f0a1da7400322e3d300004080002585f2d8837808005ab0e752880da08075eb001ff4800a080006bbe61d081040814d0b000e38800408388000aad5426400224ab5d8001a01e134007208070c701a15080f4080a8c10004f880d25a6d4400240291b400200b83e400901a621c00dc37b60c004a01b6b001120a30ec0218084655900034c8064081fc49000084826c0fc13c00e808024cb00fdd48048080e52100018c8008080038b08acdc800c0801e6d015fac8030030e6c00f4,
  0x921bc00340ee8b4003808083b900bdbc80280800869006fe480060800bcf0396f08018080092b012ea080428b7f1c002401cd7c002a08000c120bf80802a0a80cc001a0a0618002805b7e8000c0806f1100b67080489bbb0000080a0930002e7ec33c0014081514f0002ec80460806f9b00dc20810e080294700356480a40808f83000f9480960817c150001708058080019194b0608026080141b03877c8042080183b000c508036122ef4000a04ef30000c081a533001518806c080003b0542a08036080303b002154803008002930b717480ae04c4b800060dee7c020a14dfa80546073f74004e1277d000c80b2de0003c4de888003c06bd50000c080023b02855880120256ac001208000b31def90801608000ad413fac800e317048001c5eeff00006082950300009c80fc0347c4008c6d888c0034080808f0034748230,
  0x2f3b4003601ddb8004e0399ac00062e9210002801ce000014080307d0191c8802e080010f09de0c8006033090001e02cc7c000c0a63bd300000c800c0adc34001a08028d900ce90803608003a1004c6c8022d34520004208002b30265a480380550dc00760800b151a7b40804808009e30186f0802a080029300e78480421b1b4800020804729003c6481d4080ac7f0002fc87780818ebf001644806808044a500c944800a07d05800360329640056080cf550003408004080019100cd3880320803d3f00155c800a77e8c0001e0801e2f000d44801a06cbf000640801e6d06ea48800e1edaec002a08406a90004888028080048100bb088036089a7a700002480b01bdec400220f6948001208002a55985fc8062080048b3b06f080169a599c00da08033350034d080ae0800955b6899481f208032d101dc3086d20800239007e8c800432ca54007e37a8680002,
  0x80941300a9ec80080804d6b0021dc808408021970013c4801c0801b31055aac802008004190054c4800c081a1cd0000ac8024035684002818fdd4001e0df170005a0802f75030774800c9f8094005c08104990016cc80340800acf0080f48012080e7cd00012080d808008a50025b083b005099003f40800b930034c8812008007370443588020080015d00cdb8804c01d97000305574f000b42e1bf800f2080052710b3dc8018080044500d41480180903b97000034801e292108000c0a46f0000a0807a2700030c8036080f6df0004508006080271700d76480620800761b2dde08042030bd40022080058108ea88800c08003d74383c080080800161013a50800a4271ac0036080013d074850801a036acc00480dd6e4005a02d2a800be88719c058a04feb8002a08008f515154480160802e33002e08800808256ab000208806c799040031008001df039ea080982988500006,
  0x25c040222052918000a08000ef01926c810448ccf400461539c0000c0800d4f0013c8805a080b14100093c8008835edc00701491e4018675f22800320801231063fbc802a078bc001c6080833300066c802c037894010008002d79149c4817cb0918c000a080070900d5f0807e1eafa400380831d2300008c80280800871368454803c08081a7008124807a08013ed3326788010d856e8005602755400540800b930044a480160800cb5591708800e08008693c944c84a2136fc8001808003a10821288008082cbf3000bf880300800a5707c088805408006cd007520800a0801bd900222c8006080033b7a2ec08072080055d4e027c806c0800959014cac804408000a34c497480823eb90800020816ef100059c8052d6269000e01c013001f688451400800800b990131d4802204e120007e0805d5500b754800e7cd588004608008f9046074805601ccd00052,
  0x8001e70b8cf083400847a370000f080362b3044009008004c703ea9c8098081b4b7000eec807615c948003208034450027a480840268f4007608023f300207080f02c5ad00156080046900fec48020080015b249e6c80480f48c4001e0800b6f0031588028060378001208038570249848020155a440162080047f727600802205c3340032080970d009958804c01cbc000ae01c70401dc1fa7f404209b1ca40030019fac0034080074b043af480740800277025c9c801c0800b112b9af48006481308003223ce0c002217c7f0001e080015bb90c4c8060080230b000774804eda6e3801820728ec0046080063d075fd880603fb7a8002408011fb223620802a0326ac000608c9400002082535700010480c0180000751cf048006c6bf50000a3737ac0036080048b032c70803e08026350ccd548028080078b05d594832006a844003c,
  0x802c810688bc817c06ff2c00840800e75088fac801c0803ea1000654802a01bd0800240808a79000b1080ae0802c9301937482600802f4d0036ec81da08066010003e0814e26a54c0050080563300078480961f24e800066d691c0064853ee4000e0806439008ed88036087e5170000ac8016080159b00f8d0807e0848ca900012c809808008cb00b974803a081c57900195080b6559d9c002e080019900e3e8809608031450048fc8036080004708001f7054451000c08314c30001c882f6083381700012482e20805c0f016e6880700283c801a00800f5b00d89880702787d80008080f107002618804212e71400301aed8c004c0806ee9000d8c8006032f70007e5d431400860800b570090088072075e9c004c0805da30126b480360802ea3000660801e08039dd022fbc8006080065b0031988024b0d510011c08004ff0b567880b2080782b002a848006705d08000ed3af84005804ab8c0026,
  0x553d7001a63e6a14004208000e3acd000857a5c7b1c0002086767b000248804008028310bdf488048080005357bc28c01208059db013d3480d808023350095048042080082103a020802a051dd40078080236b0d0614806c0804325000654806c08002090101c4800c0800853015b1c8008085e04000c0807091007634801e08001152444b08078080102100104080520801ac91e2cdc800c08039af00054c803cbf448c00ea083814f000228800c08000a7152ca0808c6ccc58001e08041ab0003ac806c03acfc001e0808687000968803605095c016e084ff9f00007082a0081c07900023082ec01da18002a0d014c00e0088106b00013c8102080083f3991c080a0080005902c400803e1475b40018317b640028086b2b10001bc80421d3e8000124dab7c000208012fd04b8f88040081c6130001f8802c08011ab14c98080120a463c00660802e6f005b10807608011d106d0ec80445f0e8400ac,
  0x442a8003a08002f5045e9480660b6208000608046f900c0e480200893f6100001c800c086578f00005c804c08004e10b2a34800c08002933a56b4802408004ff00d4dc803c0372fc007e08035090048d88062139ae40168082718d00082c804c116754000208013072e12d8805a030df4000a2a8550003c080144d0029b8820c08007131715008396080b501000c8c821004eafc00ac080017f358e5480200a1674000a08065110004c88024080160902db40802a6e327400260804511003020801808023c900a1b0806a0801105419f4c8048080692f00534c801a080982900eb4880160800d3f192c9c805a08606d9000078805408faf0001a9d9b9400360804c070008508046045aa400260800bfb0190d880420806427001124804cd6e05400122b4f880008087b72b000028803408003051f6e608006a54b0c00662ec7280044081da670001c0802e0810d63000774805a0dfe900030,
  0x28dc404c2080eb070041b8802651bbac0016127a100014080120d002bd880480396f800600800b230665f88048d1cfa8002a0801999015fdc802e06a8d8001e0800bc35cf3dc803c12f534002c0231bc00360801ac90629c0800a03a3440078136e0c003c08005cb04e6b4812208000293c4400c0ba10000590d72048316081cf85000420805608004c100995c806408009ad012264822e0806cfd003f9081b8081424b0005e0805e08011fb01de14801458e1540016080012506efd08068022f4000180805e9f018710800a08391c001e0525c000060c06e4003808002c503a81c800a02b830017608002cf080030102d0c5001e080074500dd988004605d00002a069c3c001808124b10019ec80060806b95001050804408003ad162598806c080013300cfd082e2b51f5c05564374600032b8a1bc00126d18b8007e122d8c0016222450002c,
  0x1431ac01c24f82e001d46e051800d80800a85008f0881aa0856c0f00004480e2081565b0000f080c66bfa9c002a05a0f0002019b91000640800a610024d8806e0842d370000f48024083e77300010c804860c584000c0804025000e5c8064081516300066c80060571f8002a4005240072080b599007f5080c80b6e6000a601f734002a76e180009c4e1ab801740812c8f0023a0814008023330fbae080720800a3d0028f4804e0806fe30053e0807805fad000280805bb10037e080c6028b5400aa0818d9d000dc0800a1bd9ec000806be9401421432c8010408103e500023081560808d9b00c574802808002c50718ec800608062210008b8802a0801ae305580c803e08025d9003b9880dc08169e7001200801e0800df3002eec80440cb2b400520d6c98002aa1fab40056080007f0800337022539007c02b1a000266add2c002408b442d00001c8010,
  0x80152b003810803c080098f0a12c8801e05433c0006056a90004e084aee100008480aa080087101ab00800695210c005e058de8007a0a0488f00001480160286380014061bb000ca58ce0c001e08008e1004860800e085d3290001ac80c408072190003cc800e08370d50004a080f6080c5d70008a48064080435703030c8204080905300cd1482300b15bc039a0800167034fb0800208104ed000214801c082a88d000054809c04604400240342fc0006080737f0032288008d63528001e0844a47000434801046032c0014032c5c000408150650002ac804a0803c0d00eff880120802d65023a148046080064135dc48800e02965c000a07f6f80006085be9d00003c8020083e45f000044803a080af8b002508801402995000c008000e50d691080427e07b4001802a25400300801e011541548064026a84002c02e154008a080020b00e0a8801c080011502e5908176,
  0x3b88000140472e8003408000df82d310804422afd80054080835d0004c080909f5860007e053464005e0800d85015fd8800e08006df00356c804e080023b0789b08052080013301b2948006d4a480003c088de802660cab74005208000c708001df045349000827fed806421ce58c0046c298c80006078bf400020805f63000418801606b214007402a184003a063660006e081dee70012a480340802ab9056bbc80020804c2100081880060801a7d002a4c804608004e1034e00807a507364010e08017e901d83080282b9da0008408008f5106728801e084339d0001d4800808517850001cc802808000a301aff48030163bb4005a080121f003df8800c03c4b000300801e0716ae50801a0c4b7400300801c99044b0c801608005fb0196b080f601dcf4023c080a757000a2481fe08015f7000d3080e206c11400d843ca7c005008085eb000eb48046,
  0x8001e70272408036080006505589c80562c10c8000a165954000c09c8dc0032038f3800600f3538000c080dd53002bc080341302d8005c0801e2501e6a0821a080026b04cd04844008013690017fc8030080661d00af24802408029f30513d4800a0eead0001a0801997050f8c80b878fb4c001e080040f0164d0800e088e2530000ec80de08016c3020cd8810607c20c00de0803ec3006f30804abad0fc003c03562c00220800c5f0110a0801e08008050039fc8008548314008a080017b290800803411d43800180808945001db8801e3c52d4001a08007c902cdf880780813f07000f28804e0e9be4000c0801b7f0858f4801c0800d8d05430c805a080180704e738805602096c032e08007130608a081882c4c500030080517100053080108e6410001e0803b110285548080089ccc1000044806a080006d080017f3c714101380800335016170813401d818002a08001b108008290094ad000a,
  0x8000950275a080608f39a000300800427005b80804208021fb02b4dc80ae088e8c1000060832a080179b02322c836608043e104e780800c08006fb11c628802c0c2930003a080030102fc34802099e564001827074c008e080087102af30800c0800b9314f8c8801a0f3fc400d60801b9d069a68803225b3ec004232999000de1dade4002208004eb004d1081281815a0019007d640001808000610415b08026080420700f724805a350170000606ceec001ea3f288001e08040f9000a9c805a05699800360800af36cefa48052082dad3000228808008189850004b8815c09187002260801a7b0014dc82422835400004080002f7d33e88026085d1cd00024480ae0800b03010e108004080529701fa588024080015b014040800e16c4ec000408003e5005b148024080050343f2fc801e1d0d48001e08001bb4a313c80720bb7e800320835da3000124806605a8f800c4,
  0x8013f92fefe080d40800f0b21edb88508607cc800260805293001dd4803c077044007c553a040012080025f4caa18804e0808fb7002874802c08018a70b21fc8052c442b001b802d38001140ef0d80054050db0005e087248d000084801e080722f0003a8801e080006d0fd1648050037d140006080b3ed0002b0800a02d33c007e080229d028140804809951000264e12f400f008029a7040204804e08008bf094468803408002a5d5de00800c190998017a080ca250001a48390080024100dca4822408099d70029cc804edbbfb0007e080177b00115c8054081acef00063480540814d550000ac8028080064d005ff4804e0dc1b8005017c258001e4f4624002a32c528003c4d4e90000c0810bd7000ad880cc08062530002e0810e08263e1000c64802e080100307eee88006080004708003f112573d003e01c82000a20800d790136ac802e08003550369c0800208046cf002414808e,
  0x830f4028408000e501d7dc804002220c004a080015b080019102de91002808210c70000c08078080046303de9080380802e03048be082dc08000f108001df0141b901684ea5e800be08007cd00641480302079540042029b98001808019b5028f08801e21aadc0002900a88006608088a5002384802e080020b009c6080540800aed001548802408026dd05871080de0819fd500021c807a01d0c0007e080046303a594802a101f3001020809b17000aac819e02b2b001f2080388f0023b4830086b5f40018082777b0004b48034082204f00033c80061cea08000c0800151080041b0185d10048080013d05c400801821e8b00084080014b05d8b8805408023ad0016e08176080565f00b49480821467900006c0386400c6be5228001408008dbbbe710801e02d7c4005808052a500074480c8bc73ac003432129400026ee4080006d12a5400ae08006d300592080be4635240042,
  0x1f4720000a34dfc400062b2540003c087d0800360809acf0003e480500800b47086b0480880800b7b3379ec802604882000580800043044d9080840808021000cd8802408010c90220e08072080075700705c8066031350003c08012bf015d98807e2fe02c0014080401b00706c801c080b8130087e4801e080095f019c20800c0801aff0bb4b8806e039cec0022080153d00a99881e6080755f0006548020080109340a494808a0800b5d8dbaf8800c6a6750000c08001150a0538800408052430003f0801e080016f08002f901026d00020800cbb0028f0800c093778004809bdf310000088076089ccb900006c803c05348400e61e617800d008002d700b748814c04654001ae08000e9080044f0251dd018c08004c700579c800c0abaa4004a6a1e60006c06c698005a2b6804004e8af7780022082f05900006c80060805713025788808608361070003a480881e68c4008001ffe40070,
  0x8008bd013a2882e208000e50afbcc805c03e8840250080f8cb0000fc80b408003d7095cac80a80800551057ce4801e04642800141656e000602367a00006032b6c003c228644001e2856200040030360001e08035ef00153c806e08003d1012f28801e0954c40040080614b00ce348066080017500d14080508d082000181e94900052080004308000f10759cd03d408002d79ba80c82e8065f24001c0848533000204806c080281b05a5dc800208185530001c08006108b74002e83f4480038b3139803400800bc302ff88801e08041650004d4800c0829e9f0008c480180803833003f9c801a126410004063db30002c01bcf8002408041e70574f08046100000b0800029daf54500420b89800024048fa800020806c31012904812a0800a310088e0803e2ea3cc00820800623002520803e0d35dc00220aed2001280414d0038408458410001488234,
  0x80008b2221bc817c0802e010414ec85ca5915c0001008006f102fa608036080dca9000bc480020c227000d608029bf0050f4800208001bb212c80805201ca94005607dbd00100926eb0000e01b51400041e23f4006e0972d000100802a4f078f90805a08007cf0023948024080771d0014f48006050898001201ac94000c08002573277ec80964c48200012080136900174c801426e2340060081fa2d0000d48006080044f0c834880222db3040012080089f3dc1a0806008004097819e081f43891e803cc080143b001720827002c30000460800c4102841c80c2080007102eaf080d808040bd006bc080603f2780000a085735b00003c804408025d9004084800409a284000c08d3ba1000024803008008dd05d51c80420837f330002a080143b8c48002808002a5970c08802a080568f017c64812e3e18f800660a2e44001c08005bf09972c80ba080025f080035b0276c10054,
  0x5494bc003e0800685138f28801c080011b01d2e080840802ff9005478806e01ce6401b608007730f41f0814a080f257000dac801c08001eb076644800c080085dab57fc800277f228003a080050b98360480180801a110024fc803c48d8cc00120803f7d01b8e8801208135e5001914802c2fd1b4002814205c001408018ad003d3c801c080c01900035480f00800f252861c4805a080287501c878815202a65c051c0d95ac0144500f0c0046d97aa800120f8214005a08000c10ecd60802002ee20003c0802923001da880640800e2700dda0800c080001d08001850fff19000ecb826400b80c2dfc0024080093500f81c803c082f74002005c51c0066650230001c080003b09b4d8801e09270c00c0080094f0107c48032080c95f000e48801c0802659004ce0801201acdc002a080048b70db68800c08008e100f9f0803008014cb000c30801e080029508003c700d7dd0026080122916c168808e,
  0x82db8d000138800c048390001e089ec77000024801a2d0460003a08004cd0306e4809c080729b00039c804a0af1200022155ab4003e08019cf0363e0808207b90c01680801e95002cdc805408103bb0026dc801e0800199d81608848c0821deb0001b0803e03b0d40058080545f00036c80780cfbf4040208039250081f0800608041bd00066c806e08001cf00b138801e2d4654000608016eb0dbc40802808021490287d080020f3d3c002a0aba65f00000880cc0800557019700800640d23400362cb6d8001603bcf400020801163001898800c080134500c2c0804008008dd0020408060197100001808053ab007fb08020080004f04b910801208006a34c6c0480060f1fa0004cbd373800628b106c0006276ba8043208000df080010f01720500fc9f527c000a58c1b800542c856000300f9a8000b03894e0002a0a1c8400a0633fe4003c,
  0x8006850038b8800e38f4f400460800d3d0d0bc080500809a4f003fa080300f3640002408004eb2581888054188270001e080011b02099c80063ba848007c080119b4094708140049450033408a2197000018803075622803e605601400820804d3300f1f880a44bfb30000c0801ac9000b488018308008002a0441ec000a0800199023a0080503c7c60003402cc58002608010a3020ddc80fa080150b001248807277ada400240801543021ad4800e0983103000010801ca89498003e080e09f000124800608034f100df70800a0800d850ddcac80121e1968005408044bd047b50806cda6538042808006c506e588842c0800dc9004c30800603ad0c00660800b1519179880700801d75003fa8801a23150c002e0352980038080220904193880a208215210006dc80162ee7980008da9f7800c40827157000cf080020802bbd0110e4802828b2ac002a,
  0x2cd2b0002a080121d002bf4801607e1b0006808049e503a1e0804008277cf00006080781872f0000843cba000b4092978001eabf5cc000416ceb400321000125011cf080a80800463004640802a08013d5055c9c81e408020c30011ac801413219c034e080187d001f60804207484c0082042108001808003294473d88054222000000c990228003e04aa8c004c080205f0021e4809c08077d500a98c808a0801e8f0022f88014080156b05bb20803c0800acf001cb88076054e3400080858e6d000034813808001fd2c26e4810c85ae5c021c0800977022cbc8060019ecc00560ed440003404f158010e0320940138053fc40218052454000413a6f40134150a0c002402b5bc00160ec928009e04562c00064fa2f0001e081120d00025c80286dae1400260805e490005d880460807039013fbc8012,
  0x8014cb006954802a080008308000e51228e10230a01e4007604311000012261894003c01aa5400a847a42c003e36a498001e080bb610033f480180b33240010296cc4003004a19c003808012230483ac80460897915000090802c119c0800600c67a800363002a4000a080011b0f5088803804ecb80030080ce4d007678804202abec001811b70c00c4080038b006b04801408044fb009d84801e06a168004608023350034ec8096080026914df30800203e38c006601af20001c0802351019488805a039a4401b2108230000622c2ac006c25d1c4001e024e90007808004810405408118080005303d65080f01e3a50026cc4e5f803b20800755002034805a080d65d0006c0802c080179b00ce08802a5a7ef4000a0800053080092f02df01002a23e7c4004403b6b4001c297204002453727c001a,
  0x8016550321348012cb0b70004c080008308001a5155c29000c0800071033ae0800c0801633108468800608005030d96ec80480800aa9003bc48020514a5c0016082c7710002408006028c440012080143b35367080420800b3f03e1cc804a080078d23711880dc080696b01d04080ea08064850064ec800c0801a3f00126c80500800a9f040244802e08006492f5b48805008001df0800283050de900dc094980008619e584024a080b6a500636086b00800e590faa80806c0436e80036080b4c700200c801008960e900003c800c0f02ac003e0289480024080763d003d408022080b60900051c80060858fb70002d08012080d2b300018c801e08040a9011c70800e0dbaac0024c971bc007002b14c000e559690000602ec0c0070ca7fdc001eb8393800240800829017f40800e080af8b000284800606c6c8005e029364000202265800600800925003ea880342206b0001a080147505296c8004,
  0x800f470043a8801e4727b4005e08000430dc8008026a5bd2c001618eec8007e08002e34c746c801e0802b6f022a1080680dd080002450ba18001c0807faf000300800c0800065d98e8880367012bc00361ea77000600800d8b1e92d08036a8234c0018080819d003ec480ce80e9d8002e08011811794b48068080164f00163c80ca2e1328034807fd2804c8d69878004a1ce40c002a0bae50001c0820d710007388002080296f09e854802a5a6ac0000a080768b005a9c804808010fd00116480300800043080025710d76d00320302a8000c080065511c540800408302fb0003d8801a0800ed100d0cc801c080275f0fb28c801408010af001094803407c62c000e08005a71618a0809c081af69000548800607c8bc010e157fc0066c03f0080120080045d08004cf00d5b901e6081139500013c8034080058f008cdc801298a6300014080bbc90004e880881591980032,
  0x808ce90036d4803c08029e900476c80061ab3d00024080ef1b000118800408000d301b9c0800e04bb740022080014b080022308bfe101502064c0001e2951dc00741e31ac001c37938c05a60800a85003948808408008e9084b70801e080017f0211ec800e080a6f1001688801808002a50118d880464dccac006808012711897c4801608003b3016e0080b00713e000180801ea101d2d0802e2b3cd40002080bb91001330802408d7d01000038805a11f354008201ce900002aaf88400363920e0005a1e9e54006c0800c6d07c61c802a08000290aad4080600803ebd000500802208002f9a55cac803c0284ac00ae08151c300013880141378c000240800e4b00cbf8802826ba28005a4e8fac0008080410b003554801218934000340794e8000808074dd001ce8800a2b6e8400440800355d1babc81da1e3e68062408286b1000070807e033194001e,
  0x5d27802ca080040901135480406174e40042080043f9135f0803808000ef01ea00801e2d373c001e02bef8002808024fb002508803604a0dc00121ad1f8001e084ff4b0002c48012085aa8b000078801e080031da277f482d2c8fd38020408005090a522081060805e210064148012080351703fc3080180800241231c00800c0800eef2e7238803007d86800380810fa30005d8801e19d044004c1f52dc00e445d6bc00429f3f480048372738013a080683901a96c80060800dfd02690880461507d40062a1b748000c46c580004608001cd03be5c805a08001c9057e4080fe08011450128d481ea082c09b0002708324477dc800320800b89002d0480720800f5b3352a0804e0800061080010f041dd500c628ee3800340812f910000f0803e0513340046437838003e08001a5023f9c8004080023305de7c805404c794002a08001f703e38882cc081034f003110804e,
  0x8015290050a0800c0800665010c0880504e7bc8001644c1fc006c080089f03c81c809808002830247f4802808003cb0effdc815853b61c03ea6938e0005e01eb4c0038acd17c003c111674005a08040a3002be8806c08067850026b081bc0801ad70008d880840800595004930807202d454003408005a7034ddc803608002dd00ab48801805ad080048037668000c080146f004020801208024f70b0e148012051ee8001a0850ca500014c80280883bc00a43fc86c00160802a1d0005a0800c639d080042081f2290000cc801e7efdf801400801c7300849880221f96bc0164086b1c000608034c900277080fa08002590ed804808a080025fca1088801a01b914001008063d90059ac8036080018d01df2880060e616c00620811b1300023881500800a630854c880de0800185039a94809a02de58000e0801517012d1c80ac2fdb7c0048084e0f500027c809e,
  0x20090006408364fd00004880d82fde58008612f46400fa0bcb9800e408000b308000fb026d910252098dfbd00002480141a653400060800fbb15f6088030081150900182880e80428880120082cf4500055882a2485534001608018ad003a68807407c970000c083a54900053880240de590001e3254a400548e918c000601fb40000a03908400360423c0001a25dbac000608116b3001480801e080580f0003c480763a8ca800740f1a3000640e329800240802719000a2080261a0a94001c08000a3118e248054ac475400b0081a16500071c807c4188fc0420b28e640428418c4c001e08002cf08003770203b1003c0804207000e78800a041ebc000808004b1536f84804623f29800060800f17001d1c800c0800a63005c94801808022630051b4801a080132d004e20803007a000001e0804505024fac802a08aa700028,
  0x807b170092108066123aec00122578e000a20457ec0012080ae9b0009488008080028701c9a880120ddf1400100868a4005618a948004008012230e84e8805608000e908002f503a9e500a84155bc002801b65400fe080276d0885d0826420d0980046080015b024654807e8e67a001f80800dd5001cb0805a08007cd0020c4800808142e10001c4803a08022910008e8800e080033d13d9248060080100f13a63c80d2080016100aca88256080395b0007ec80060800b03c3390080143cf7b8000a2a3abc001437660c006008003fd080051100e3bd001608034130058b08006082d94007a0811eab0036b0801c080a6e7003528828408011050b1d1082be031dd40270087f23700013c80040646d400120343c800082223280024080259f000a9080222287440068067ba400160682b0001a08001f708004ff01bf450094120054007208017e10012908020175a900030,
  0x800f5b017cd0800ebbef6400100800e4b196c7481dc080015d0306c480460478b0003e12dcdc004820690c001018cedc0084176a54003e107620005808012530011708078046d4000bc01a608007c3dd8b0006206469c000601e980007808000a30537b080221951ec00740d47d4003c0834f87000134812c99c8ec02dc080a72900af3c802a2acf0800d80a8d1530000088010080122b0047e8808ac484ec001218c1800030080038f3ac4a08006081d23f000114801a0805a950024e0807c69fa080038080059903b8a8812a43aa8400560333c800222a890400841da27c000e04bdd0004c0801ea103577881f208002b300a5848110a73c6c005a08003b3015f408154081624900070882ba0800067047c9c814a52697000ac0826add000258809808010b1004c588034c32ca0001e0800ae7465aec808a,
  0x121440000220228c018402ebcc000c86592c000e08145ed003880804608008c360b37c805a05fc40001808002a101e99080120561e4005a21acc8001208023d50027b4800e173b28000601d97400d80800d03002fec807221204801e618693403c60cee00001c0800443017148807808000c1077d78801e08012c104817480361c47300008080cc61000be0802a01c72400c42cd29400240800199022f8c80380800b51a803a48054460bd400300b97d4000608015110012c88070080a9c1000168805408104ad00021080b4080392f00166881200960343000018806608005db04e7bc80307a322c00260822d0000c08001b1010aa8800c0800503d07a20807e080017b080025101a64503ac080095f004d1c822e38b4100002142d3c004834e95c001c59658c00200958dc0046c7d95800fc08002954e8fa080ec6706d8007c,
  0x90b7c003c080e48f002c9480360800593131088803805eec800480800577121f88809a0568140038048cc4000a0802c2f0c990080540801655001098800ed5bc2400161a9910000c1b58f8003008564d10000788002085b0510001c4803a08000c1012de080200322a0010612e43c00421021b0001211aa8c00420815fa3000108801408020e300088080184b1e10006a0801f67010794805a6b89f800548c1ba000560365a40060080033501e8fc82e6097cdc70000188060847338000603e994052403c9ec000a08002b3038f40803e0801999002b04801c2b8504000808574af00004480280b66c4003c646cec001e73a838019a0800fe900128c804208015170016408010081e76d0005a08014080017f0096c880040800a811a0f708014080d4a5001b88807e0803ec9002c2480348f75ac001a0800679011950803608013d92f609c8082,
  0x81b2db0006b0801c10000354128788008082f5eb00006880181ed8c8002809345030000188024085b97b0000c08002080081508fffc801e034a800052047cc4007e08002e3022f2080563d4cec00940ca824002a1371780086080013d01a2e480c417a66c00540bf94c021e03dcc001b6080025103205c802208085b7000d50805008007eb4b5b1081d808003fd029940813e065f640044032bcc013e0c2b4000c00801541195dc0805216b21c006e69a2400006c86b3400280721440086301ef8000a0800287011a248030070044005a0804f6302fa3080b4a59768005408066b901fe60809008001c90381008068b89490024008007552bb43080d20800af317a16c8426080007f08007c302864100480800b03004670807008b350001808009ad0038a080380802089010070804c0800373028848801e08000ad08001a512b575001e08290570001e0805c5e302800a6,
  0x86fd4001255a848007608007270901a4802a080015108c2f880080fd44800100800409006918801a08d8505000064812687464802163308d4013c08000d30354248332137210001664eedc00140bff6c0022080018d550908800c3ec4c000f80807ef10004f08016080006123931c8002095fc530000208058b40a500012080303700bc7c8020037f3c00280800e9b598b0c80140813d2d003cdc80d093ed6c00c208006850210108060733730000608001cf40f70c801c7bb94c001e0800d4f7f60b0801222d01c00500803f0b001b948096080166d0015408004081573d0003a8801a0821e45000b2c8018033c14009c02704c0028080a91b00120c86620806943000c68838a0808d23000c44805ec7fcc8002408001390aee70801e080060701197c802a080007108000bf07b1e100020804043037024803a497358005008275ef0003c880103346f80006ab0e7c0026,
  0x553a40020088e140016080064107e6c0802a0c747c00aa0910d80024080a9fd0009b080040800907085c988078126138012c08006b90045008104025a6802e808008595a6fe882800803079004c9880383451a800580800dbd805a58806608003130267fc80ea08020470228d88042080040f08a2c4803608044ad000dc880aa6653e4001608001df014118803c01d880001408086d70111e8800c0800623010240805203f42c001a6707c8000c080f6790003b0807e31b98c002a080569b000500800c0a057f9000008801c080b54b0002d080681932e002387e9d5004620806940060082865d000bf4803c080109d08604c802c080148d003604802e0800241006cc0800801bdd0009690661c02aa0618f000181c260000500801fbb02cd2080128310c4004802cee40022048978003206670c000c080a82b009524800a08202ff000bb881a6,
  0x805a3b00364c81180e24640012a8eb08003e05da34000c080055dd572ec80161fe3780026081325b0016dc80deaea75002381be0a000b633859402f2086ff9b000030800603ad1c011c0802d43001da4800c028c9400363df118002e08008cb7294bc8018080055702aa74c03008b1f13000084802404c41c001e0804db30350b8802c0800649028e8080760240cc005a080028d1cbf60814408000e308002650813d9000e08002e70051ec8154080022d080023303bc1d000211b93000e44138580078086638025247775400480801e07007174807808aedf700004c80dc0808bbb00e19c804408001b70266cc8210473ccc00fc05c434000aab2b08000808001f3405d58801e08001910800233054395005e7386c0000647ca0c00481efe0400320829d890001c080d0080116f0081608012672ffc007808214bb001254802409aeacf00000c809608002b300a3688036,
  0x80017f08003f5033451001815b40000e40801d950f3198804408431ff0000508046cc4c8c00682a6de4004201e7d000a0088db150000f0800c08004bd080083f004609013e127d34002c0801ec50043f4802e082667b000078817a0c2184021ca4072402dc08009c7bdaac4807a7b57b0000c17b828009410000493c72f08062081ad77000eec8012094118003c0551f000540800e87004be880420802e93000dcc8016080285d038478800239433c010e080754d00503880460800fbb001ee480da08023270041c8805208016db00141c80f60451380020080268f0007a8801e081753d0000dc8048032cec006c642db400b20c5040007a0473740016081fd6b0007e0806208008db0843dc8018156124006c107b84005a1854e0000c0800515007c48800a0800089050f94800808010871c51b48006595ef80054080059314b03080160815511001d3480ce0800cf101a01881fe,
  0x800a4900b5548012080298706d4d88036080427d03bfe48024080774b0009a4802e7fe948000e08001b7cb01648016709a40004a080008308001cf0376b50072080540d02cea88040081bd990009a880060a62a0b00000c805408003cb00483c801a136060000601ff3c004208006fd00e0b080288d81000014a5db38001c08001c100a620804a080201100199c8058080020908002e3007e550002835cd80024080d40f001b108022081c4db00081c801a927dd8005e18d3ec0032080157f013be8801e01fd8c004c03efdc005c08001010800281056be500961543c0001208031390149e4828e08005990b468081360db47400ce0810d210006c880ea232bbc036608a1f3f00005881d4027470001e0a0798b0000148004080a85f00015c809008023090936e4804802b85400440222c400100802d6508be3c8012080bc330031508008080ebab0038e0802294c05c0090080671300e2ec800608083210006308060,
  0x818fb90016208030067c8000240801c45158dd880ae080e963002ab4800c08002e7133c2c807e2063b80002080118d01a2dc8046038ad8004408000d3080018509713100ae081e45d00179c80040800869001bb480243ebd3400360800269007db8802a0804a4100128480020db2c000100b6d6000060d6df4006e08005810474f8806408007c91ca0108054080077900e38881c2b663dc026c0800a6304a4f482be0800409060950808408015652c11e8803aa5981c002a01db2000060f1614000e080009502c7588046080035f008274803c083474100009c804e04ed680026229364000485ebdc00020857a9d000100811806741000b40800305006a988120a429380020080380500303880100800b29003a988026a6b71c0028124a64003213e0f8004608046a900267c800e099c79f0000208028080109d01d670807a4600fc035808000a718b33485760800dab3ab6c08002,
  0x94c81800920810a33000b5c80b4080387d001c7c80060803d7900080080c6061d84002808051c1003a74802a9f9090004a08058ff0022e4802a0d59f8005e080eac70004d4802651a960004c2d31f80174080008308003e50ac26100440801ca3000bf8815a080137b0415bc80d20800095080015114cb81031e06891c0002080092b1a59c08024080031d01ad3880224d79240056d97c180028081614500025880aa0800f7f001f04801e0808ba3006fb88046456564015c5a89dc00c0080084101af7c80302a13bc001a080071301dad080428ccf44000c08041bd0033c48024044824002402332c005408003f522998480100ac7f4700000c80561d7770005a9c2854003c080130d0b3114857c0369a400060212000018080050b064070807e0814c63000104805e08006cd10e37880c208953c00d8080149907519c803c0b2e4c000a08012b30010088012080312d0571bc802a,
  0x80035512e4b8803a9087b4003e0806fe900237880162dc45c00668c9d90000e58b1fc004022812c0012080025f587cd08078080020b08002e700fb41005408032ed001f38804ed47594003020439c000e0804723029d80804694653c000608384f700043880d2718824019a080998500587080040800377041a4886d258e7ec00fc095064000607d3a000e603115c00183389cc00428c80600010080ad0500d2c08060080017b07bc008002080ce990001ac80660801025002bd080b20ae00c000802caec0030023f5400163e1b10000e08ca04006a0800a3987dd40801e13aa24000c16aed4001e08f72d100003080440890a5500011880720c52ac002e084c50d000258803e081970f001c3c8052080025908002ef01156900ba0800c6d00819c81b8091f489000014819e08261fd000b98818c08008c303d4f081ae0800053851a24803046be4c019e,
  0x72cb0011a08003470057ac80284d1384003018afbc002a3176b8000e51889c0010048b94000608059e90002d0804e08006f105b35c803c0525540048081228900012c800208066e3001a488030080062f0059d880b808000a7080094901b5b90152081079500022c818c38a84404f2425cd8001008031c70137b8801232a2c40042080049d00777080300800841018030800c080fe9b005598805601dd940078a293ec000a0494580050b33a5800281430e800188e12080054080022300bfa0809208001910800259065045009612dab001680807a7d0002c0804630bff400384b3a84003a08037000060800dab0027e4801a0801d53043b70801608027b90896f4802405b344000c57006c00a823ea7c00060b15b80018084a7d7000108803e05bedc000c01bc8c002e080018d15dfc8800602badc00080805beb01e434808a,
  0x9e5231000010800a22e29400300800c774309a48018259c8c0038aecbe400fa0806ff5012a98802c0806b590008b080360800dd301937c80040802185000aec800c080006b27927c806ecc50a8000439ccc0000209cd24007023234400660553500086a0cbf4006408463b500042c803622b6300014080637100614880764415c400260802fdb044d5080040a4118001e56a06c003e080990d00161081ae080010724ad04806208264d7000ad0803c08002a5020ca8804c080074b187f8084940829c290006b8822826a78800060804a7d002bf4804c32b7dc00a808016f700a8e48050080062300dacc8028080277f0169bc801e0d00380038080037700498880520b9d84001e0b86c8003206bef40034064374001e082af4100009080081dc68000467f7a9c000208006c5007930800c1ea77800c408002572184f0803c08002f505593880d4,
  0x1d9ef8000c086ebb70001808044080741b0006b8820208002dd012d7480e608003df00437881120800043434b5c8006080f3730049f88008080322900e318802ab088340030cd9e8c001601a268008c0884ead000130805401b0c800360800b1b40eff480880801b2f007284825a05afc8014e0800841003e7c81160851a2b000290801c038bf800300359e8002a01ae1400200800209068e5480884ed7c40108080017503acbc80921863a000e8080006110a31080d403ac58004686b41c0008082b3eb000064801208048f703acd880ca03b48400320802c770545b0808208053f500038480624c2848004008015cd005ad880082b1c6800400801c2d0040f8805654b744000a032c58003286509c003c0cced4081a05119800080801e07001e98800608765c002a080277300a07880220608dc00240801727000c6c803c080005908002091487dd0002,
  0x2f69a000866b305c000a08000ad0800119074281001a0261d4001c080055d03a6bc80440815151000e9c80c0113aac000c080a691006ca480460818ae10012d8804208073c900c33c802c080064103143c801e0dc8b0005a0802bfd002e6c801e286be0004008004a90282608096080041900606c81b0030b4c00440816ed70000d4814a02cbe800604ef89801aa08086b30132f480a00800463005e74806c08021fb003c84804ac65a68033c649100001e08000b502932480a012366c000c021474003e08009d900cbf0801c571008000817c57800b80454c80006112d1c005a03d8d8000e06cb5400040800fbb1c33148018080011507c40480aa0908409000010811858a220006e081342d000acc80d207c220002e0221040018092c05900000c8006219c48002c2e1b30002a053eac02fe080243d012de081260807ef1014c64807e,
  0x927f2700001080780814add0001c0823a081125d0004fc80f40805e1b01d96480c808082cf000eb4801604beb8000e080177b0053748018c8947c003c1ad2740042080ba79001ee0804c080c8110001c881328e78bc001e08004fd19a8988048080550d0156d8832008017f30009f8802e0800083080016701d8ed007e0800c253a80008072080128f0169748006080676f0006f0800831a50000060becb3f0000048108080a5d300020c801081954c0002025940001c4f5eb80020921328010c08001e71778d0810a0837fbd0001b482ce0801f39032e8080c808002770f1cf0807e02d284003c0804e1d008edc801808026b300d12c806008003590e2d6c80165a6720000c259818004808000670c27788006479fdc008c03b34400341af37c00c805435c01f61b39f002580803b39002a00801e085290700006c80260801e2f18b8d88024021dd00004080a0bd005058818c08001f731299082b8,
  0x8943cd000034801e080fd2b0012e080900800ce300d600803a0832d4001407441400ee0397c800240801ddb001ec0801a080028d005794801608006110b86e080c6080341900567c832a02a300035a2f910c00900b28b4000802290c003c0800329004a24803c0800fbb00b89c801c08005176cf42c803c08006fb0031d48006082f6d7000090804e08014b717e89c801417b0cc004e0800305271af08012080044f00659c80480801387066bfc8018386bcc009408000e3080017b0288e5002a080229f0029d0806e10303401080255a4007006219c00a208017b30b2920838a01bf5404aa9aeca80012848334002609282800182136b80016c899dc001a056b58000cab1e20004c08003a9083448805c080068501e050805448dfb80006105cac000a3128880036b5ae740042083afff000078806e6663f4007c08008330abbdc804a,
  0x801a2f001308800c0809f230010e080140a3048007c0819df300048080aa0882dfb00002c8072085c5f10001a8806a0800f0b172a34800e080db6b00042883060823c51000074800c108acc001e082e61f000218802207ece400205321a4001e080083f146608805e1e09fc0044080009501897480120800071209090800c026ff803900817a8b001148816e0800d4f008c3c8052a23588001e080624b01b5c4808a0803ad5001068801208111d30039fc80726975c000120830a4f000384808c0804eb3012f3480ac080023397ea5c8002088378003a1465bc004808006cd00597c807e0800071102c7880840800061028fe0805a0802fed01cbfc8006085aeed000060804a05f29c000c2aea8c00040800b9903cfe4800e01ad50003a1fa0f40120082264300054c801a08003370491c8803ca45670005a08008f505190480047ea2e4001e0e6fe800363929dc002a091a88000e,
  0x6ee1e4004208163430000d08082080078bd1097c806e080061100347081143c0e6801fc7dff10024c02122800183981a80012dc842c007e0801b730103c8806825c9d8004601cd1c000608000830800095054481004a084c24900019c800c081dc8d000e3c806008006170061948072021cd0001008013d9006bd0803c08000491802b881526bfe3c00d208088f30071f08450080112d188d1082b00c3ff0000c06c258005c08000ad01be80803659705c000a080030100cc00800208001390db6648018080051b0082cc80ba0802c4105e6788096549b24003c08036cd008a5c803a0800dd3144fc0801a08023c901d7bc800408000c508002ef04c26d00061209d8005ac5b044001e08014d50de138802410026290030c080a808000bf849ed080240801fff000d388062572fb40028256b0c00300829ff500030c840e0ba468001403d330007c080023b008118804e306c540012,
  0x800047080079f03d6f50034080224f00645c8026081f90d0006a0804e0800d690019b480b80800b3f00d2e4800e29b718003c080024b011c0080cc69a4480046043f1400140809e3b0007dc8006080425500123880ac0800f0d1dae70804e080013d01260c803808003470139c4803c08016bd017a8c80b8080032b00cfcc80020d90580046080156b10dc04802a08022ed000d388042082aed500024c801806f1a400020394c0006a080004908001670a51a5003c04662c00f8082036500007c819e080313900be188136080622700b1cc81d6242e10010e08109c900028483280f102c003208000c70420e0801c0800527646c08800208002590873ac8004080050b0494ac8056030d90003c0800823adfbd880522be5f40026503ae8000a08d144003008005bf0a6f74806e080116902f49880340bfc70001808036310524a0801a0800b6f0048bc809a080d4690008888068046dd802a011d758001c082de03000090800e,
  0x81171300026480740801a51006e2c809c08018d1000b6c803a01ff3800020801b4103df1c803a7a9df0006e1bc32c000a08026dd00066080060a3829700000c800e0800649012ba880d2089b96b0000a480481772ec022e04a9d800c608003e50107d482a6080621d00233081960e78ac0044127db40016089feff000030803608013df10cecc800c037104002a08000a708004fd02ecc9008021491800160ac4ec500000c801e0805297001fb080e4796ff8002a41007c006008035650038c4805601f4d8002e195654008605df40007e119324008eaa4f78013e0813c5d001a0480080801c4500c14c802807d22c00146698b4002e07fae8004208062a50026ac817c092481700001482c8080512300144c8002080016f04bff88024040790005e0a704c00244ebf4c002c12bc74008205b35000ec020e1803700801e8f0f7ff88002,
  0x2094d8005a082043d000084802a08010a505d660801e1f8984005008000534d1aac840e0808c27004298815003438802bc02ac900030097710006c080062f00c828801208008bd011cdc800c08dce9d00003c8036080009d0800115367411007e7797b4000e08002a1017f08801c081b8110002a0801401d528004e0802b4f000a64800a080e5210007f8803c08028bd006270801808000830800269040621003c08014b7001ed880440f66e0000c08002d7012968807813317800880800d0f14fb68816811587800900806f3d01cc08806c080115f0dce00800805681000300801517021a30808808012af078a80829008002cf00ad2080ae0801e0100109c800a08093e500423080c22b82b401060e4de0043209ce56500000c8030080f5210028d4800208033ad00d2b88076080044903606c8014080029503e0a48016307ff8001801dbf8001413300000600930247000040801e03421c004c080886700972c8048,
  0x8006fd01802c8010080024b008124802c097230100001c8022c73830003208001fd00a73c801e080055d002a108600325c900028115aa0003001aa00001208e47c000e0800d2d082040804608003d709264c80300800a97348d2c8006085533f0001c8800c08080230002d0805c0810f570039688048080015d04d4388010021d68003e08039fb0004ac802e080121f02adb08054da26c8024602433c003608002952f99708078080259d0007208032c9cc2c00066f9bb0000a0802ff9006bac804a19c1a8004008018550948d8804e0800a850035ac801208044bd000fa8800208808eb00006480760831d810000d8805a094a395000024802c0e7f1c006a2f8ab800cc021ea0004208064f90016d4817604b650038e17469c002008012bf0611cc80546f70540004035d6c0020080dc6f0002fc800408008c3067d4c8002086168d0000288012053c6c000c26780c003a,
  0x2389e0008a080229d00d6ec807a0805903001aa880108bd59800600774a80104080103d00125081f20802d1d000c74804e080e2cd001310800c08041cb0021c880c4a83030007825e6600354080013902b098801e08002ab009eac802c0803cbf030e5c801e09a4c8001c07cb30010408002ef94ee78800a080172303b6348026042568001e0806a69001a54803451306c00b40274440078080015b039f54804e558b1003f20800e5902586480720801db3024ea88042080916700a49c800a080067f005eb0803203c6f4002808001f305aa14800e0800a850020c080120bf3cc002808003290af3bc800808248f5000334803c04b3d4004e8f9d080040085a2d1000048810408008a5001d20838408a5a3f000058801246353400be080015107ba98803620508c001e7a0190005a08002f909c9fc80420800a67004128800c0800a7fa69b008002074854005e0800503131f40801a,
  0xba8edd000004801669d7a0003608009890ccfcc8104062af400d6081577b00018080ec08046e50175d8801e01b5ec0010a9a484001e08024dd1106708078858ea000503b5d800096ad0fd40018080009d080036d07ebcd03dc08062fb01d49c80a822c89c003e64652000580800071044bb0814c0801b4704ea2880dc0809e230008a080a8080044f00ab90801e0814e13001f2c80720800047080010108b9b1000808004fd00e720800ad7b23c0020019f3400c4093cd1d00003c811c04eacc006c0800f7f14cc84801208028d5096410805a082fa5b0001cc80ae080846100080080b803f69000c208002331b395c81ce4e713003e80824d3f00102080680800821007270800a1097f400065984d0002c080163d00137880700800199018d08802a07163400440811c3b0000dc80ca4639380024080134314cdc0800e20e91c001c0800517620ebc804808030bf01487480140802fdb0023bc800a,
  0x80563f017248800c08008510c99b0800a080667300c7bc80e608f9a0300001080780809343006920800a08035810156848038080e275000cbc80762a4dd00048080006108001854a4a21000c0993d80032069f7400840801ead01a9e48012084ea7900005880a8041ed80450080023b012a288222020d8c01440329bc00ea081a97b000aa8800401ba20001a16cc2400180b83dc003a0806f0d000438803008008e1008838801e02891400420801efd0088f8801a0817bbd000dac801c70683c005008115cf0000d48004c1e9b4001e0801ec7020bc8800808003a9004ee8800a0800a7f0130ec802a0800fbb3b3fa0800608235f900072c807ea4cd78005a080061f00afec800e0800071026848805a58e0c400fc09be3db000014810c080bc03000714837e0800233023f5881ec0800d850010b0801a6f7ad40016080e2d9001e908050080283f07ca90806c080715f0006b8800a08d1fa700003c80620800fa3280a80805a,
  0xa564980002082afd100019c80102cc7fc000e30092800183386d800b807e708003804854800460802e2502c604806ec26fb0005a0805d17012d24803408029bf00dee48008d8038c00ae0800655002708801668f6ac012801e884029e0a7df0002615cd34005e9f4a8800b008000e501b9e88034022ce00098080052f002f50800c40a4680036080085f00e7c4808201d2c800060800c11084894803009af5df00000c80420b80680038084aa8b00012880540522a00214081a74700025882f60800eb9005d4c807c02ca0c00060803335005088809213b044001e0800427396c98801c08002a12fd0908080080025fd51e708046138d8c0014090ed401ba08004eb680c8881523530540016082becd0002b88042037d4c005c2562dc001e080220f003e80802808027b302cb50806608003cb01ddb480420ccea0002c,
  0x2cda8010808005950030d880540800ae70024008038441d90001008083e900d2f0800e0801253001afc800608044c9001ec880540663e0002e0779ac001208002e713ff20802a0805449005b2c80180801b9d00c474800e080093500bf80801807c0900024ce8f5800ac080244d009c9080e60c829400dc08a8d0700003c84c215d24801ec08000d301b7b0800e080413f03610c801c080008301d97c802011963c00880800f534c2ad4803008004eb0ac2b480680bd97c0084339b9c003008091f10055c4801208000ef0194b0801c4d9d48001a080cd1f0038448010080015d11b1c48096038dd80080060e0800646f93f000180800be905c640801408516e30000b8802408127c90003508006083389500004c8042135c40001204ba34000404c14c00321d5bd000640800ffd06d3c880020800bf50014cc8046303ac801ca080011b080051500cb5502bc651e1c00d2,
  0x80022d1a421c804434642c0022021a38000208001af0629a4801e01c1c800a09a88e80036088df4004201c6f800c2883564000a0800035044a90800e0800097021e9c800603821800180800565077a988012373d54004008006fd013df4801a1b54e0000c08030fb000da8807833abe80010085d077000108806e080f8d1000d94804208004cd056c68803cac6b2001c6931f7400ce08008e1079438802e77a204004a0813b2f0003b880880394680014369e300078b9d8e0003c08002770600b8800434f7a00008038ad0001e38675c001e083fdbb000088804808dc68004201f34c010e0800101122b188184352fe0009c09caf802580801ecb185ef8804a07e83c00de08018b900ac5880d0080006bd37e98802c080d99f0009d08082098e98900000c802a08019990009488030080045d021ca8803e99964c00e2,
  0x800139029290804008001eb087990800231a50400041bdbfc00a210de20001e336c9c0062081a53f000920802a0800b8d03ab4c802a151ce8001c0e358000027bda5c0028080010105b4ac807e080095f2036d0800c080010dd4659880120801093035a9c802a0d34a002ac0800097080017f04048902ea72bf14001c79bdbc006608006c5003390800e03ae0400100804679002364805a080571f000780801e0802dd3001fa4804a080018d26c3f0804208020c50de4cc80283fd6bc01b00a61f4006208018ad03b998800c080041b2465e0801009ca8000860811d250005a480667303180058022668001ac7e934002a173590004e08008c30f115c80780801aa701d854805e86f9880060b97e58005602ac5c00880801da50067d480780fc6fc00a43a7edc00361a8e38005a11668c000a08000fb080011506b4c105d608008dd00258c8198,
  0x80ca09000458802a258afc0022091a40004a0809f2300ea2c81a208b54db00007880200b2aa8000c498d90007e7243cc000ca6ca140012080033d1dc018804e08007d301b94c803408005cf05b19480120226b00042082388b000084804a342a4801440242b0003c0c215800880802f51001de880324cf184002818a4f4009644bab800721d90f40002084a755000040801c22888800240800097052d40810e08122e700026481b061eb1c0018080023b0156cc816208170770003f0803c08018e51e42a88002080ca730043e4805408003710079ac8036591740000a0800be9015444800c080008358bf9c808003e1040034080040f02bb2480328ada68005e080080f07346480260801163299ec0806c080018d2a4888824630799402582ed8ac0196080018d013c8080f23ae63400cc01a94400a8080ef9f0000f48010080155f0029dc8032,
  0x8000354a9d18801e08001fd25685480980803b1b00261480f6095314900001081140a2d5806660b5984001e08001af026e00801001dca0007401a368003a0796ec00300800b2d814764805a080047f410190801201ef24002a622488001202dc24002409a8e3100000c803008043c700077480260801af30780a081300800d81003180809e06ab040052080042d008760801a0802429000ba4804e080043f003b308010274fb00024369048000e0802905032ddc807e0804f4903a1b0820808004c70acbc082700801a230319e080e4080035997180881aa14fb8c006808069010083fc804cbf1dec003e08001190bfea08030026300000c080eb3f000578801e080f10700024480280800dab00120c80200800a131f049c802408018491c321c800408201b300108c8062aa5168007217b69c0064b01e1c02a8ba65cc029208002ab02da68806008006a10301f8804a080085f2b22cc801e,
  0x80055790cde0807471f4b8000a2eb96c001e080534b0024a8802c08700c300007080a8080079fa42180802808018c70525308098a02200009c0659a800041ca940006c26c6b8020a054c9c02760801525001128803c080815300e7f080e6080064d385ccc813c3b4204025e0800c5b00fe70802c02bf88001608039a1000a8c805c087106900016c801205f41000340c289800141f588000240801253006a8880360339ec005208022030053b8800e12916c002a0813e0d0004d880d60254340434080a30100044c803629e718002408003fd003c5080181aa740003026b4e0000a240bf400440807dfb00204480522a8ca0000c0800773007c98804e080fe6900051c802417fba400a203af20005a080963d0071ac80025fb588000c02f09000105770b000260924d4003c09ef1400280808551000aec802a,
  0x83e7e900012c80542ccfac004220000038ab240c0320800971046ec4846c0811767000624803c08000a34553048044209f54001c084a7df00039c80ae0bb6b0001408035d500fe18800c02d110002e08000c10128f4802a08000b3b00a00810e761904000c808c7400f0080128f03675c801416f754002e08000a3a7aa0880020800293096d04804803da2400f0a472cc00f46cad4c000e08038470038308024140d2800420e9684009408027d100ce9481524ab0280228081cc9d000368826408027c1008a40803a08023f30054b48026080719500848080700820f4d000360800c081f7b70002b880aa0818ebf001ab4822208000a3080063d021f71002209bd1f300000c80081bae340030140c44000a28a4d800120800115065a9c800c03681c0012239f580042080022d08003f5022c5d00187698fc007e5d7db8004a0801051001d2c80160801db30047b88018080ade70092e880e4,
  0x8106c7000328809408029050166e08024080092b007f68802408001a3056df0801e08003b3080059500d375004a08001cd2a7f008016080003b0c0e04802c0801693014c3c800a080219503fa68803808013d9003548805212336c004e08018670252d88002080121d00149c806cbf50f4004e0801733000bc08040138540012c02be1800260f1edc0120029c9c000a0801511002268801e0800ae5217b3c802008539410001cc8016112020000608038d50013bc824808007d301bab4810c0802a01003cb4818008baac008608003370f4d6080d8080692f0033b0800408030d7001ff880a2094d04003e0229d800100954a8001a2e18e400e20800a31092c7081b208003fb018094803a0a95a80026024dc400660805e0d0077e0802818b610001e0800265106854807a03dba000d8023ff0013e0822a6b00098c808208001f7044b508056131044002802f3f4001e084ff430001388006,
  0x8000bf397b6c8452058ef800462b992c003e0801e89037b20800c080cfb500452880180800ce32d2ca8802818eb080056080016f0ae6ec802e0801247002580804e05aeac00ae0803c890015d880260800d3d363724801c01aa3c001406f8b4003402e89c00f00840f1300003c81ac080059560955480e20adc8801462c5b8c0016080b52d003cc0801208000f149983c8026086350001008016d301665080c20801bbf004124803c10f85c000c4d35b4012a08001df00ab78802c38e4f0005a21faf4031204bf9800c00804a1d000758802201dfac008a0800313029ac0805008095ad0003e0807631c5cc003c0833dff000924800c080c55100360c8096080052900af38811008027ef0f422880040803bb90127b080060db5ac00c81ccbbc004008016f9005454807a081975f001cc0808408002650097888204a786d0040202efac004608009252b04a0808c,
  0x800595032ea88030080f599000fe880e401b2b0019e080011b083d04800435d2f400500812e0b0010248082021198003601c0bc0060555bac00060c6f90006008006a3003b108030617cd00086193ab4000c2b7e3400820816e710000d880805c8228001c0800e1d00285083360809cd900024c824208048000280854f190000f0804408006b9089e8880040801d7d0ab960805c080207d000f088094080384b005340803812a63000d80805ffb01a420810c0802285000dc880740801db70bb1e0821c0b3f1db000008802a020044000c080c8950031e480100804d1b0084fc801a080a3e100059880180806b93005138802e08034f100c99c80ae08000bf04104080f008000971034a080c2080035508732c802e09870000060850b93000084807208167d7000150801808344830001208042080c66500042c8060dacf94001a0801169002288800a13f2cc003c10aff4006c32400c009c,
  0x1e0d800360814741001d34801a327f8800d2043d7403b808109c00da081d6f900008080220809e27008a6c80060800065045ed0800c08046430038b8802c081fbfb0002c0801c038c58003846fc18004001acb800240e6b50002a08137a10006cc805c96f364003c19c6f4004c082eff30000cc805a08001b1415080804a34740400a6613fe004d008002231f4000800a08000530c597c801408756230000dc803c080071f0345948016080048b029be08026080035b01142c80c0787b940006080110b001358800a080077300d35c80721cb210000215b0cc006a08002bd4bac088296087d0650000c4803c39b33c002802756400ec080bedb000214807c0802429019bfc802ac92220001a0b9b0400ac1146cc002a08000b5190f808542080091d004754806c03f34c005208005d1011580804ec4626c005013d54c00044535640002,
  0x5f6390002e0800185010b6c800e080b49500042880060800883082a14802801fdc40014072a4c0034083d69300033c80621178f8000408004a3005700802489c1780032080279500ef2480164a2878002408185b70002a0800608007bb00a4ac8054a39a4c0096080019999000080e0080089b35a040802802abd0003e13f064003c08016f907933485e208103cd00377880fa0308f400360801583031578800e08301d50001dc804608028970bceb0802c08000c70d3468802e0809a7f00417c802a08009f5002058806e082413100085c801608000970800337038b2100120804831000b0481260805903000330802c01e5f8001e080adc30015ac8078022e9400720927f800160800b0300234c801208014d50011b8801a08010390abcf4802e0f298800720800b5d101f4c80f00f7734003e0320c801f80b5438002430f9d000d608b26f300006c801e08eff930000188078460d280018,
  0x803bc30553f0802401b68800b8049f380044080082103151080280802ccf0005a0800e05816c0022082ca3700018080a2080004308000671595650012080008b119148803c080014b00bbe0800e08010fd00267480b20800443230460813e081f33f00009c83d40800fe90053a480480800493076b7480040800bcf005a24809e0517b8001286e3f4000a10329000a208000b308000ef1b606d0050081631500069480585c36f4009608000530fb8b0805008007c3007030802a0f248c00be92b140005a20fcdc000608004190e8200802c0802063001d18802a083bfdb00040c800a08001e727744080860800d8500fa3480360800e2166a228800a02e104017c05d4dc00ee08003df00aaa080360325bc0008081ce6100065c80300822003001414810e04251804c2080187701213c800a0893613000030807e08037c906d794801a0f82a000485854f000300800c831f4ff080b2080860f00063c804a08009fd0a50388084,
  0x8a70570000a480880800e3b001f2c803608420470000608054c59058001a0800355009f6480766a07b80042082481d00051c807e051a380038b4c878000c136f7000d8035d2002b8088902f0000d081020800cf102e5c480063eefa0002a02083c00228480b8003c074fd000084800002a28f7ec010214fe000b616aecc00be080013367a4a882fa0c03cc00260863abb0001b8801605624400140803cd1004cfc806a1b2fd00060593d900006084868f00030c80c00800ddb00216c80240800aab01023c80d4080109303f6c4801c0800161072c0c81580802d0706ca6c802408012bf0344ec8112080011908001511a2801001203078c003c08004bd053d5480960801a170118c8804a0801f85005ccc80dc025104015ec5ae30008a0800ef904012c80302d1ff4008a0800fa100e66882760bc3bd70000048016041af0001e080157d00747c803017c78400c2,
  0x80023311c9508040081dc210001508002080031d3746fc801008070a5004a4c803008005579d9cbc8014057cdc008808018f5021bdc803c0809a5700048c8024087727900003c804e08008e916f3f8802c080830b000800804c08004ff06cac880660801ae305a65481ca068ca804480806f17001818801a080dfb50062fc800a081a0c50000f0801208433fd000444802c9e0d94006c1def0c00040800b150db42c8012080562300063080660327b40054100004f8a5dfc80320a28b83000008805a08007e1003de480480860c3d00010480821bc150012012531000920804859010f84802e0f3cf0000c089c4450000188014088550003c0801993001f48805825c3f800080a9b08012408137470004b080aa096b61d0000148016080044f0634b08038080300d00cb60809603f10c029e080004f081918824e08005a7009c948070ca8ec40008070c04002202f808009e03fa34005e0806b0500147080aa,
  0x804be500229c803608000250e52b080e2080c51b00297c8018080e68d00108c800e092bf27000020805401fe380082080048b07e21c806e08003cb01bfc881481e7c38044a08033a300483c834e6b8e780008087f2d9000068803c021410002a1510ac0054152fec006a7a94c0001e0803a5b00999c8056080004fa81bc8803aaf3614001a0800b3f9909b0801c080e1430008888012080042d014ba48002080038b0046d08012099f715000014806c080094f00191c80060802b55086db880280807e730085688012080128f0544ec807a109060009008111a3000c40800a1351bc00020800b15086a38803c08000b508006110252b1001208005110ab42480340503340072127ec000b0082e7690000a08048798550002808020fb14bb00809e09ec15b000014807202be2001a208014cb30ec1c808a0802ac5018678813a08011e7025f9c8436080bbb10038e880200816171001a98813e080120d001e348012152188006c,
  0x8003a902447c802a080023b017cf0809001a9b001dad3fa0c05b808001cd223ad480520815af30001c8800808001af00bb888066080073704ecec803a14a1c800a22c90f4004e0800ae726e6c8804244517c001e080931900022880140800de7004a50801808719ff0001a0806a0802047005ed4802a4454580050080119b01ce088030082f077000088805e0801583006ce480120809b1d000528803208097d900035c80041582ec001a100000d0800059760a49007217a08c007605edb800303e42e80068025858028e08004557f249486d608007370035d0803e1837c4000401a4cc000608000e901cf20800208111170000d48016080031d142b3080606540f0001e01f3ec001208002d701557080561d12ec003008debd700007480066794d8007c48258000127991f4004e4544400060080004f0800071126f010012251ae4003808084a900223c802e7d6c10001a,
  0x80187100522c804808001df0369e48054022494002c2f863c00ee08006bb002c10800c0808e2500b628801a08036ad0008248064093fd8300000c800e1316c0007e0804121004b3480420691c0007648903c00929d75300006607e64003a2922900012202bb4006208007eb002438803418bfa0000808005c9016ab0804208069bb001b348006199c400054080d315000d288024024a90003a0802f6f0008c48302613bf800d8605fc8038e09f32401041b1964000608003e504f948800a8c30ac000c02697c002a08005810038e8801a08013070544ac801c5e8714006809bc3c001c04d97c000e4d37b80054080050908b1c080340827415000168804808004d5004cc8803808006a300c668809c03c260002e0804f070218048050080ca750005148034080085d85ec0c803002001c004408012730e137c8052095b500026,
  0x800e5700c914800a508b90009274655400103000003a974dc80622d7d980018080819d00446880061442d400040808f4b0001ec805c080033b04abcc800a080038f004ba881f8234078045c0807fed00171081d408004cd376f08800208005657201f480300802c2300656c801672feb800bc0801d21063140801c06c3180032bd81d4002804a7cc000e8d76780006080021d40810c80160800b8d0154808044080059f0e20b8801267fff400482c798c00a208000fb0164008064080017f08001f301393900b001e8c800820735e4006605e8a8001444e4e00252080115f001f84801e051d00000a0285cc00140f371c00100800bfb01e99c803004944c000e1d9338005a08182e100055480160800bb7294948800654153c003c08000c7bf17ec80b6047ea800300808d0b0084f8818a08c8fb3000054850a084d131000210808013021000fa,
  0x800ac138ec98813e0819697000144800c08008bd08439c8012080eadf0002a0803e0800de7003814802406244400642e002c02001d7d840088907a6406720871431000060800c0800259007a588050a250f8000c08034a5010750806608008419fe7ac805a0800c892b027080760acc93300000c80080a9de4006c08002835c477c80780800089080014b01c84d00240cb720d000004801008214c900012c800c0800f5901e2348026080069d015e008004083bfcf0004f880300892681000048807a081f8610010dc80060460780064074130006802870000945565a800aa5f50c402c8080016102856c8500323e34005827048c00320b85e0003a0b7e1c00541e063c00360808747000e28803e08009c77a5cc480220803707050da8802c6463c000160806e8900030c800c08004b100ecac80260802b130009b08066032fec00849fd27c004e080634f000740807006c8a0000e,
  0x80223104470080b405c6e8024216fffc01ec0801d091aa9dc81240800a3d1b40ec80ce0805fd50033c88106080149f13b12c82ba0809faf00047880700800ceb00dae8801408001f708002230131f1001e86dcec002a080033d03b140801008004a343c9e0802c080438b029668801c056e500096080059f0582b4802a080030502bb308002083fb4002207d74800060800d81653fac801208000ad08000e5019c6900660800b2d0ce3348026426c8000ac0eb698001a57196c00640803d1f01babc801208000c708803881a05b5d7801e601ff7c02dc08013930023d482b2081428b000560802e1026b40056b98358003a55bc3c002a1f80f0001a0800295009074809a08076730059588024080004f0493e08030050400000201ec94004e01ab6000647087680056080c4f7003d4c8018155f5c006a0978a9b00001880060f1a04000c1e47340030037dac0126,
  0x800137080015b01055100a80551e00234081129100128881c827fc68000c080b9ef004bd0804806b84000100800ae722d760808a08000b305c58c80020809df1000898800a05d0fc000c0809caf00417c802608000ad4e3310800c3d2628000a080059312cfe4808c089962b00001c80b2080446f000bb8809e0806241000284802e0234f0013e46119c014038dcec003a827b2000849dfcc802fa0801a9300230483f6136bd80014080009708005ad0297d100067605640024080142f028c1c807208041f9002768806a5ca3b4004a7d4890001808b51c3000080801616fcec001e0baa6800201561b8002e0801a69020214800208d177d000028800c028ca0003c0d5ad8008208030fb0230ac8008084027d000104807c08039bb06180c800805423c007008002dd01407c80500292c4000608008273b6b40800c0919580006080244d073894806424090c002a,
  0x80232911dc48802008001151884b880547a1b0000b8a48a70007401e96800121f5f940012256ca00070080229f00108080d80e0eb00282080008b31b30c823a0800407241ff8802c080033b118400804008000c12d1980807408302990009e880180803437015da880240801f0100c16080300802c39001e408028087f91b00003080320807835009cc480280541bc002002642c00180800cb506eaa4802a01a7e8005e080006d080010d0e643d004402bf94006c080178d00f8d4805208aecc100001880140801b731ca1d0804204c954013008020b1000b64814a0801b5900643880f80a5c58000c0809d2d000830800c080083f0d931880760805aa1000774810e0802b5500105080500805d17004cd0800c0809af30064d88028029d78002c094f100480861d70000a493824000c2df1bc00120210c0001808000670b319080ba08002a5043a94804e356b80000e143e34005a,
  0x80010728694c80280800ceb55ca6480480f828c004e0803c4300549081d617588c00241815ac002e080458f01518080500c7a6000a008002652dd7a08008382ab0004c0806a3702089880600805ae501e4388002dcdaf400e80807ead0020048204080b50f001cd4800e080a37300a040864008008cb01d340801a01a39c003008008a5431edc80244352cc003c053b9400100800481003d2c8068085f21300005c802e0800be91667a080ae08020fb000f9c800e0823b7b000868807c0813b6b000810800602c64c00420220e0000e080035f06ba04800608003cb7bede8803a089ac430000fc800208005c900478080180e9b3000460d437c001401bf34000a08013f9022d288006082059f00009c8012a1ef9800080802a8b05a02880720882f8d00010c804e1b2818001c080253d02d870801408004b101529880a2080091d001a5c803a1f9f5000200b2810004e08003df885cac8076,
  0x1cb38000c08002f90072a0801e086adbd00013c800a3dc5f00006178404001408049730213ec8024081856900291480880800d8d006414805a0800269080029300d111003608001a5385b3c8056147788005a0808eaf0118dc808a08091330008f082aa08001e7011e2c82640983f6100002481be4a267800280800f1702d8b880200800a39771b6880660800fa3002704802e62fee0009c0fb3b8000e9917bc01e00808821007cb4806408000bf01b3fc800608024bb0022988006080fcb50006cc802a0805c8009608f514100002480142851e4000a081b64700165080500807c1b0099d0809608011390bc7ec804e08007d303888880ca04362c00627283f0010e3e64bc00040223a4005a51c978002604a8cc00f001e1fc00c60800209c51f2084360801b83000d1480685cbfcc002e1adeb8007408005110089e08040cc1fe0002c0818103000158805208079b700024c802c,
  0xcab6f8001e01fc9c008415e8ac00220372f00006716b14001216a160005008005e7083600806a080038b0b879481f20803ab70409c882400800c11004f6882229b7f2400d20802b3304026081a0a0352000121720240034080136701494c805c0800d8701b8248030093afb900001480346d8ec4001208002ab007170802c9d4df8004c0800da3017e80800e1ff9ac002472eb9c00640801a05010824800e3c63b80060080018d1f97a880c6080384100d67c807c1a1d5c005c2b930400220806f4d00bb68808416a850000808006176d3e20803c080747b0150c8802e0c456c00060e7900001e09fa7400e002810c005a080017f05c630811e0faadc01a6280ec80124081022900048084f20800e2700639c800c0800043080013d410875401e08000f1011718801a094b3400880a085400b4b24c1c001208001390161b88080,
  0x8103e10019a4806e2c3b90001e12d154015c080006d080044f056e65026a0803f3b008de88066080028d00d96c800a080089b033b5880120e64fc004a08008bf0226d0801012cab0007a1680dc015448293401b208006a30fdb508046089c07300002480b0080201d0b057c81b6080094f3e92d88010054eb8004e081300f0006fc80120f51180026085662900002c80880808e630001d4802408030b9000ec4802a08000a7091080801402ac580088080728f0003a88036080008908003cb08db05001208010f11f6d288018080007f08000ad02f0b9001208000711238dc803208005ab024100800c0959a800aebae14c0306080330703fb8084ae08050b70004ec80a4c8280400061170100004230b380024080047f003480806e083616300006480360800e27001f7880220802eb100426c807812510c002a028b90007a05bf9400340800829004404802408034af0013748030080067f02b374808608032a70029608024,
  0x804fd900f754801201ea00002a030b8400306a51e400160850a590002a080300805a110012c0800821d0d0002a08147b30002bc802a08039b3005ba8806096783800b808005811100e882ae0803d4300d1e4802a0e972800304f1db8000a08005570033b480b408003352507dc8020095595d000014805a7cd738003a086d5550000cc81380806539007c74803608014e70011b880140800bb70042a08012163ff4008404adf4004e08009eb1a9068809c080a2830002e0800c080006d02bfe8804ea9da34009c08000e308001a50198dd00a8031b4c00f60801fb501f988815a421a7c00300914f4000816a3b4000a3c8e80005408001a3021d088030080ecb90005b882b4811f1001b40807d3f007d28800801d1b8002a084c11100008c800c08490ab000094804c0800bf500312c8018080016717991c802001aa34007608134290006a88012080006b087dd4806608017f302f7a8801e,
  0x8dbec40030080e13100053c80cc14638400240821265000bcc80040801feb06cf9c8060608f4c00a404759405ec0801d411bfc9c80120819f5b00046880180803b1b000dc8806c080003d127aa0805008697c9000140800c033cc8003408044bd01e84080500800eef019b208024080062b004a38800c3f464000f60250f4000a0321c0002008000491004008016394c8c0008095d799000014801e080009d023578807c082527d000270803609324db00000c80420812b3b00012080541c5a68003e02579c007c08000df08003fd05901d00bc0804897016bc480341fd7b4001208000e919a88082ba08043e7001cfc801808026dd0016048018080055d727e5c8028083fd8500006c828253a5e8001e0800f1700b3c48008a623c4004008009f506060c80ec4be84c001e01f82800fc080010f08001b11b148100220806e1500474c82d609f5100026081ba4002202f700004808008f94814708026,
  0xe2214005202fec8013e037e5401fa085ae1100003880f41e40800032085004d00013482a4061734009875f4f400460800b65438bb8800e0425740060069dac00280802f8100416481080801c450ccad48008080093503626c809c080d94500087480400c972c008a13dd00003c081a11d000528804acafce4007c0802e79001f74808408002b310101c8152020c3000d222affc00100807ef70016a4801a0800df3002dc8807808080cb0002a8802a05bb640052080de19003c3081086a3020006e080329f00dfe4816c2baf7c027c021744012c0802605022b54803608805000780806a91003300801a29a0dc00460801147022bc0804a0802fc3002b4c800a08055c9007f98801208204eb000c6c803e1059080030039058008408008270fba10809616729c007808042dd001b748178080393d006b04800221b380003c08000a397b5a8802a,
  0x815fa30001c080480800acf02995080645a3d68000c08033d3043b3081ca082b17b000c1c8016806130001208000fb0142bc801408015c500cecc804002d51c028e03aba8001a0812bd1001484809608cf2f5000038818a021bac01e008028810d68b4801a1cb1c0004c17d88800147a3780004e0803f0d01091c80721d770000240aae81b000008802a10dca40046081772b00016880120812ef5000dec805a0809ba100cf0080c20801073012f4c8042061a680010080027732bb1880061552d4000c08015c100c00c801a08006c50a05808252324064028208007cf0036c880b40801af306e21081a203f63c01f40823321000094800a02bfb0000630cccc0078080037104d43c800c08009894c0c5c80e04818dc007c080002b184a04800c08009553425c48002079168008208003ad008574801a080004f15f5b080060e89e400ae0616d801ba39b55c005c,
  0x32604001808001bb4c8b4c8006080136d0864c0803008105f5000ae08036682b5400b0020be4007e03bd28002808086c5000fd8801e080062b01b66c8014081a701001a4480940807c810003e4803867b5b400d80802f7d006c8c813e08001cd5e45a0812a08160330003848054080332f01967481520800059080067f0312810048042cd0009a49c14c039e0802fdb061b80801c080028d8c84b880081b2f380070080087100a968803c08001af0cf36080120808a4002c35a59c00041c011c000208003293e75d8801c08002e37e9420809c044c88001a08004431a91a4801c080e9e70002ac802a08001f300a8488008080024b012b6880180886113000148806a08668bd0001d4807a08001c90096a082f80801da701d010818008000fb02bef080ba0778440008bcc57c000c1571ec003608074ab00dac8800a33d6bc008c0c35a7900000480300807c37000ee480ba052ca8000c080086902783080a8,
  0x80094d03b940827208000476beedc80ac080513500ebd480e6065ea8016e18404c02046dbe0c003008005c925df44802417d13400224814b8006008000ef00f768800697371c000e0804a8900490080160802c090835a4803003120c005c08000b32a047c800a7fdc58003c080003b080021d17b651001e08003c706084c80722989500030da2cb0007e08012370b01cc803e08004e11c09a881ec080e0f9000e20833c0a8cc8004e35639c000a1d1c48001808000c7080033b059659003238bff40010112aac005c08000d3039db4803a08008690055688054080042d00585080a20800115080035b020f7d004a080153d27e4b8803408002d700b6d0803224c67400d6191820007803d5f0003c0898d8f000018806c0634e001c4080010d4a99c8802808092150005e8801a080088300260c801c080181d19a90480380a3b94002216dbf8017c1bcc50030c0805b01000538808e,
  0x801c4f002c648132080300104ae9881d63ec2f402e60524d001021aafcc000c08005fb0026f480020802fcf0ac6d080060801475000d848004080025104296c809008002c511708480246f37d4001a209860001c081c91f0004f8807a0800943d151b4806c0bf7b4d0000048016080affd0004b0804a08069c1005aac80300485d40192080f6050001e880a608007db1aaaa4802c02771c00180806bef000a5485c2080496302dc00801208001fd353bbc80320818d15000578802a096b71500001c81e0353924000a08003f5005a90800208000c117d99480423518f80040080029300b148806c0800251022ad0807e080d355005bbc800c080063d08dcfc80120207780002605464000447fc040038080949f00085c801c0803dc9000a44800208038cf00b180809408098bf001de8807e08000436f293480060802a5f00339080cc3bc1780044b5a15000e80804adb0237608060080049d1d1d2080a40802eeb00072881cc,
  0x80139f1b32d8802a01c48c00cc080b5010016548016080011b0800529016441027660381c004821cc54005601a2a8000415d950048008018850024f0801808027d10c6360801408148550000b88036a5a09c002a2090f800760808981000c3c80b604982000ba08001850397c4814208095350015d8800c080017f01023080622afc4400240801145017b7c800c0896aa900006480160276c000de08010f3062004801808070cf001fec803208437ed000170806a78d554000e080504500038084deb85744000608005cb0047b880142ed0b0002222fbfc002485d0f4004408005174d3ac4836a080036d093a6880ec070150000ccf3cf800160a443c00440868e6d0000dc80de53bce8004229915c0028a8a86c00380800f4f0067c4802408061cd01a6e48046d0b8d000260800c9100798480040b28e40006080394d001a70801e08001d3016f5c8024,
  0x80dded0007f8802a08009a91df90480020800af15495308030b851d0002808c71ad0000608008277f90008a03cb84001e043c00002e080026b01a40c8032d781c0000408008050ba2b880026b911c00340802b6d00153c80de080095907ec9080420800095080074f01f3ed00180810d350002c4801816d7cc001e14001000a408007cd00e8e8804c553e9002000dd3b000dc08024f5000e8884400800dab41c8588216084e5ef00022c80100855d3f0003548066080002913d1c0801e0802ea500ab548036080070903efe880381b41a8001e080061700597480228bed08002610fae40012080274d00a118802a217c8400100803cbf00780c80323624e0003c286778002422e0e0001c08001af18ab4880123c0a14002a08005ab036ff080660801c730055d4804e020b0800ba0816f9d00033c8132080112d0064b081080d76a0003c0810ad7005658802c08670c30000d0803c,
  0x80e87500600480220808bff0013c880440802947018cb08012021d04000a08050c90050288012080025700bc4c80380800b110028c48006080125f0018888174080055d003af081d2040adc0072080b93b0001388038323c6800780adc1a5000008802208019490064d4800243b400002e08003593468cc80360d64580012080193100e3c4802a24e34000300800989005760800803a570009a09cb4c00c808040bd03071c80d60800a6f094ce0840a0800329080051500562501b60465a000940801a7b02ea5880480803bb9012228803c089a300012080016f018b0480320f28d800221a9694006008118610005c4802c0a8814001208000df08003fb019d4900ae080644900b2dc802e088c6e30000f0800808002f50255a0800408015bb085e18806c080048b00348080508f98a0006c165ad800221a5224000c02a9240012080305502eb7880480805e21001f98842808352ab00078884b0047b180070,
  0x801a510097e8813008011d73dbb58801808008f5363f48806c080061f01c7a0801e08001eb13941c802c40d144008809302a700003c801208004c1083aa8801e76491c000e0801eef00ca0080a00801387019bc083e60801085076c6481422eeab000021cf894002e080002908000e905ca310044080512502add8800a0808a85002514800e431338003c08004c70132a0805a08023e3005efc80460800e872a16e080080803373000b90803a080062b06206480ae25d7c000120801aad00218480441a6974005208005d10035708036d7e83c00420801b4f10068080900806c35000f60801e09aea2100000c8006080008b01d628801e080082900fd5c805cb8153400880e5a1c000e089cde500008881c00800985071e088096d8f48c00a416daa40108080028300eec48448bb22640030031e6c006c08936400a821ccb400420800bc30036a8801a080149f019ce4804608003c7078618801412e5d0005a,
  0x2cad0003c0806997000ea88106762b3402b80869ba500003c8186869d90000c080356f062148806206bb8400121d4710000c08005fb002d2880460811be1000a14805a08000fb08002d703298901880808939011668804803c8a800e40800fd10d9010815025ddd0005e08074b9002cdc804801f8fc006c080125336273c803c68a714002008024bb003c2c809c1b33d402f20807a93000f4880141bf2900018080297504efe08118add4b0011041c3500016c1fc2c00240804f2d0051b48084811c440030080007f03471c8020080041b158a748004080325d01a4e48060080017b01494c80780396fc000e08300050009e080240803c1f02ab48821c080035b95ff6081920800b99002d04806a080105102a58880840800097a25760801e08007cf16a27481ac2f1d64012c0822a1d0006ec81c2080055701ce708018024c80001008008db005ca08048952b3000840803a870510488020,
  0x80056500ed408024080e6ad0036e8802a08000ad07315480644e8f04076e080001308003a91332010048081bb8300009080f6020cc400020239800010080009d20c820801408008151a9a088018353668001c0bf4f000504ab2d000120d7b94007208005ab0721a8802a9ffaf4001e0649b80060083834d00048880720800347011dac807c022914000c080023301fbe4806c83571c0002081564d000c08805241853c004808006552358b480120800805002af080080804b31001720801208f540700002c807023a30c0008080363100c7048042087ebcf0000b8800a08009e3005034826c29590401fe082a6530003e0804c051108012e080258d000a6c804e08001d3014d70803c026db8000408000a704c5f08038272fe0000c358378002e080c5fb0059f4800204cb580052080626500959481e0475ddc012e09e94800580bbcc80006023d54000e,
  0x444c84009c21a74c000608c59350000188006080052900cb34807a080285b042968816001b1c8003c868230066614e9ec001a08040df00e090800443d74800080800089038f1880a843dab8002ad8787c0096db9188007601a274000c0800cb30e667c810e083a5cd00016880c60800dd300a344801408006a3009e3c805414f35400122039d80004080026901212080060830f4004a080031d08003b901b101003c319a78013c0800371050cd0817c08012790075f880a80522b800a658e7bc04c204ac58001a032bdc001e08009fd032a0880060800aab006f348042080089b103358800408003132a3f30803c08f4bf700001880182d96a8002a5f62d4008a08001252e836080327d98ac00280801ae3002754808609b4e0001e2d48dc002419162c001005fa54002643aa70004814f9e0001c080015b08002a500c5890014,
  0x180b380118091906b00001882486c320800fc08021a1000a608022080904300258c803e0800aed24df60802a080979300156480067bed400066a32064007c0800d690058a4803002223c001e180000b5d9960801a53ec04006401b9b40056080064905ad2880a8240f08000c02e070012cb9d98800880801475121c688108084ac8008a1b639c00200803c1702eaec801208060370131e0802a08054df0003148060080092501000480160801fd3002e208078080ca370042308128088324500002081c8029a500382080696b00051c800c08002dd11b704801e080023902ec388008138a880082100001708000a31fa1cd008c76809400307eda2400281b2c04006808001df008bf480a82cb73c004e57026001920806e17000214808e0b0e20006008000fb080018d0d61a100680800ed50037d0802e04e8f4003c08032f3007e548026080d4630036d080061dd17c001c,
  0x60295000542e6cb800462ff9ac0006033a50003808002b300a3c0804868c510002811b860002608001cd040a2482bc08000e908001a303465d0156080006d03e0108102139584017a08006f106f9d8801a084c2d70001ac80240837fe70001cc80cc97ba340054080089f0269ec801e0800aab003b80806604ec64006425013400202154a4004c080900d00057c809c020de4003692ae100066080298f01b9cc8068095d1401720877b000ec073d9801cc08001b702aa8080620801ba701e5848022154bd80008080c133000c088154080024b5579408048a1e8f0002a08007c34be97c804408011152123a48042082da4f0005b0800c0265e801c6022a6401e60801e950e19608084058c08001447915000600e30f000460b4c54003e080483d00e768801e241594003408003a121da1c800620e908001410f3d0003c,
  0x819ee50000b4800808001c91e3d1c80469df9f800860cbfbc006a0a33380002080017b0371a480781ce4cc003a08079690004208084080008908003d702d709001402f3f00154026c28000e080007f030cd48054083bc8d0000c481ea3919500228b5932000200954475000020803a0c8c1c027e1488100078080012502c30080100817d4d001aa08146087866700006480280606e400080800e354d6f9c80220828015000630800843576000660800b7b016f4c806a08007cf002400800201a89c0112152328006808023f90014d8802a0949e40094080199901adb4809012a284005a08005cf019b48800208065ad00474480f002cd5c00e40806b950004dc84a80fd614000610ea50002a34fc2c001a0805917000808803404704001a6451e940028080124100cccc803e083afe70002488114080020900c08080d608079f7005f048018bfaccc001a,
  0x1000115032b20803873a5300006d55e0c00760800329121fc8800c6479a00012462894001e0802719000cc0800c08017f5149e3880540800269011100802c081bb5d00164880ee080055779bd8c82e41a25340018080206500199c80e408000fb014b4c83ca08aac810000188062038d4c00280b3b14000c082c9990000548066080006508002dd058f81001a0804f1900114480b802ae6400424f1208003c08001e7012a208002080038b45a2748016021e10006c0e7ca80020072aa8001c07fce0001241d444007aae76d80084b2d14001000801073123cc0804a03052c001208af3eb0000888016059634006801f3e4000ac7498800d208036b90021cc8176080082905202884a2088a0c1000024800c08000494ca8748002080046927d2088006042c74000665ee50000a05829c003c082f9330000e480964042380014895c7000a6,
  0x960e1c001a08051df02530080ca08071f500255c80ba042768019a0809e9500016c807008001336625ec800e020f68003cc97c70006a054aec005a0efad800ea08000bf08000fb03df4500260800455008a5880944c248000481f6bf0009216668400fc06f34c004e472fa800600801655000c3883285a1bd8011608005f33de44c80cc08f86400e4d102fc002486ef04000a0800017080001d13df410084081ec070000788030080024b0917e8802c084acb7000380802804e7b0000208003b3077e1c80d00856f2900009c80d2059d780044080038b00e0608004080364f00781880440805789003a9080e8295b00006008000e504e0c0804e0807ba100023480a2080011b19b360801808004ff6b4510809cd7a16801a608002f5080037700ac3500de0800577007f90815a294dd4009e0801367004400806401d6b800060800061080013910cf8d001a0fae3800700962e8003c,
  0x8003f500f5f4806608012bf00178880c6080cef50001bc801e378f000030875460002008005f30103a0805202e9d4003808007bb8b04fc803467e0b400240800449891dbc800c03915c006c0801e7100f1bc802a09cc4800a2095773500000c803e08001d3011c08800408059d101c5f080420807e2900c71481e8080f65b005b84809c019f34034e0813a6b000f388064783420003c080215b00fd38801e0e75ac0078b94e1c003c236fdc0006035fe8000c080092b0103e0803c06d578002676622c003430648c002a5890e001d6080052700638c80420801915000f50802202b1dc004417f0ec001e10ffe8004203944c002a08001010ef8d080dc05fb680120080199301b8b8804a080025701661c8294081298300011c80fa0800c5b00cb88826c080048b1fb6b0802a19f9e400180811381004334803c0ecb5400040803095078c24800c,
  0x2bddb0003408188ef00022882ae081aa5500050c859a110618004e05585c000a0802573000ac8800c080003d08000a70403b10012082b2470000b4804e0902adb000030800c027d08003e0834105000664801222e188001805f068009c376c7000c00803481002ed0803aa0071c00662ee450007e136554001a7beaa000300803d7b039140804608014e3006c24802008008e900e1a480220800a9f0018908024225fa8001217b17c00a857ee8c01da080dea7006b4081e8080059f0a14d0812c9e0198022608013430022448008af9dbc009a650058001803bec800720805fcf002c7c8066080151100a6c8803208008cb003bd480060800335005708817a060cf400780806367000c5c804201d710001e428d4c007e5abd380022064ecc001a01b26000580800ef936663080185156400012065acc005c0800761006a348028,
  0x8014992bb37880540804c1b043d40802a080004f0ba474801e080048b0045f0800e08069c500ece4817e0800b3f00fac8805408010b13d51b0805608001cf08002a5038e6501a43d8e5c0072081689d001eb8800408054eb002070810e08001bb00843c80388c21cc0010080092b0353f4805c08508a3000044804206cda8000408000530852608024081f825001278806011fa18002412dd10001e080649f0224ac805402b9d401e862021c058c173f4c0038080035b00a33c800a6a5d8000320801871000fec802e0800be16f0fc08080bf90c001fe0800107099e14801615f288005a39537c000e080080500c48880100200e8003c08020ff000ab0800e05de5c002e080e401001ae880180500e8002a0800b8d70865480020801b25015b90806a574ecc002a27c888005a07a9f40014181a14000a080004308001cf397c69003c18132000da90b8dc000402dd8c00da,
  0x80070900434480262127980088095d85500001880123676140032080bde3002000802422e698007008008dd0b40788110026af802a60806b0f00420481d4c34f04000a0df050000614658c001a0800eb7003110800c585938001c01cb60002a02283c00d408188cf000094801808051790002d48010067ca400060f7b48008a06851401ce080c3ad0080e881f402c6f000d263250401ec16f504000a080011b8a3f6080600802051001b60801e084cf910002ac802a0800e090031b0800c0803cbf02bf6880c00c0858001408133bd0001308022080010700fbc4800623c3400050d195600018030cd000640800d03761d488024080245f000f6081462ad2940072027b30010c081228f0001c88030043ff8006203745c000608001f7032948804237006402ac08000a3080033b0191e5024008338750006048096080017f009560801c,
  0x7e21400580801139075a5c80323ed950003c6e9488000a22abec001e0808a230054a88002080122900140c809a0800ffb0120f0800e08016550e0b9c804eba13280070214fc8001e0803c1700741c817c0800ad90028cc828208003a12cbcc08060083264b0005008012080115f3113cc807008139870004ec80b629a73003940800295015408800ca27830001e08000610891fc800e0811d3b000568806a08003fd0049d48096080075140dd788068080015101610880043fe0a001080801d950ae450802a0a35a1100000c800e193960004208014330fab1c8030513e54000a558ee8030e080087100235480ee0800ed554ce10800c08027b90096a8800809e4b250000088016080b5af0047dc800e099040005a13687400340876ba300003c803278cbc000128d2d1c001e080026b0e6a2080240800529026ed8801ecb0b34025e0801a51038ea0825c08001c101468880060806817005334803c,
  0x22f44002408051a700072c806e08016e5000c70803a0b126400444277b4002208221c90001b08024080002b080018d429529002a08886c002a080019121d98080380aded0010c2248c800720800223732cfc8012080033b084b70812c0801d9f09f3a8802008045c701f138808e02814c00c806e54c00ba5d932800e408009ad025450831674445c003e080001f080003d123dd9001608113ad000dec8008085d26500008c80360802a9d009620802807a6d00006080006704644c801e056dd8000e320dc4002802be54000e0bba0000900803d2d005920812a0800e6b07317c81ca223778002e080614b00651c801e0803ea100bee080320800bb90e66e48004080188f0957848056040a1800f62dbd4c00346884940204080b951001ddc829608001510141408028080001d08002c5220a11002611177c008208029e90bbaa0803c08002770b11c8800e0810b790055c480a067431c00d4,
  0xf829000880800af10343208114080006b0800419080e0900a2080848b0017dc81d6084367b0002d8802e08015d715972c801e082515f000090805a080263b01c2fc801a0802e85001988801808001cf3eee588028232458002a0800c41010c5c807a101b00001e42402400240836229000044802e0800251053d6080180805c4d001f50802c08005651433d8802e0435240050082864007e082c9150006a0803a0800d853cab24815208000a304f58880120399ac011e130ff80012080051704a8a4806e0800fef001a7880060fe28402ca020f3800e4c2d1c0001c08005ad02ab5880060802fcf015c3c805008010c90011248022140f58008401fb3000bc0344d801680586780156081110b0045ec80a20aceaa500000880286b9ef8003c067ef00026035ee4002a01f1f0002e8359ec009802ea5400be08008593199f8803008001a5032f58804808008cb0409988012,
  0x33e60000040bc5c8001408053810364f0801601e72c00560494f800904955d8000a10ee7c00cc198dd4004801acac004402313403ba4ad3e0063c0396c8000a08058ff0007d4804854fc54000e0800683572ae880183ce518002eda3454001208003fd21f768800603d35c0048143cdc00320801bef034648800c5602a0001e3c9d34000a037cb00060080015b08005270277510002023474003a02fce8009c0800653002a6080603af02000180801fe10023708036cd2bdc002a0800b116535b080120800d7956100c80860800a63710b00804c080050b00c7f8800203587c00701215fc00de0802777014b38801a08002d7026ee481e00801ce114a3348190047d9c00c204bf100076bd36e40002d25740005e1756d4001e08056d5000d68806008a70830000a881f80800a75037a888014,
  0x86c68f00008480200800c77068ac48022023100000808001c10105b08024080005908000c505be39003428f1400012080009d021b1c8038080189d002ac4801e538690003c3819e8032a0626cc029808003f500ee4480b60806661006ba88016082239f0002648096080b4f7000150801434b428001cc25bf0000808381d70001c080340404e8008c0b054000120801ec70087f4801006d194000e35efa0001808000c52d199080300ced100028080d495007080800c1d69280026080084100332c81f8260d8c006a0800b1b3e2b78802c077800007e6b9914004008102370034d4803c0801349004e9c8036080f341000120806608001cd00de6c82ac08008cb00540c815e271540007e09831af000014807008027350a953c80bc2acbb4006408000c5018f248012467b80000c08027af0031388054389f4000620800161080025103dd850010947e2c005608e8cdf0000108018,
  0x805a11001ff080ba32954c02c4316e2c002e8114e8004e04acc4003e8f7520002e15a2fc005408063c1005a6c805a0808927001e188024080317301c7a080260e0e04003608010bb015ea8804608000fb020ab480300800c918577e48036080227500bf1080a8080023300d80082cc50e19801f019abc800246354c00008a047d0002e09deb1d00000c80268f59b8000a080c937004d348030991efc0002080207d006530801627363c0008085a44001c08000a33e98ec800e08004cf014f8080f4a43688015eb95594032e080002908000350ee381002008042e3037f4080241fae78003c183f80000a080135d01aff4803e099c70003a080001713572c8014b6902c001e080098f01a518803c091960006408007c304a17881da080139f0030b4837e194598002c0f1ed0004e080c62300044c801608000c10418c8801a149edc0028,
  0x8003010800737006091006e98533c001c08031f7019c8c816e080045d0a4ee0857608003b31830848026537c08001c07a73000200208f0003608000590ad22480040804d9500339c800e08003130195e0804650987400e60801a030028588042082f35d00022c804616fed8000633738c00240802dc5000744800e09f753d000008805ebb647c000e08011ef002bd08042080045dd6ef1c80060801327003620801e7e57f400780800a13335c14812a0f2160017c08001af009e688238156468003c0800a6f3b8080800e08000c106e624c01c1aefec001e08006fd005f10801a0803a1305e9e4809a78f828006e066d9400e408584bf00017c80125d96400016080060d0b47bc8032132b3001c208008ad00373c827408004ff0f1bcc800608002f902dd3880061b4be400a80cc774000608007c90583508026080337f01330c806408013f900174c802a080b65f000dc880500817f83000478803c,
  0x12ddd40052161340006808020ed051fd085ce08005bf196e3c803e31b1e8003008156c700020880786046b8005881bc28001e080546d000dbc803237673802aa0810e2b00146480620800a5700ba2080847cf678002808002830214f88020085f93f000188806c080015119c49080160820eb500018c801e1b92b8002a080252700a7c480240c042c001e08967f70000f0801808080e1000240801e080597b007dac804208009fd002580805c3ae2f8000a080032b00ba0c850c2c7ebc0166080031d0983708014589d6802c21a8cd400a208024fb0010e08018d99290000e03fd3c000c083392f0000dc803c0a535c001c58cd64007293f798004253940c000608046090018788032080386f01b874803c04dbcc004c08097c3000f3c80480802b7b08c814806e080048b012008802408761a7000130800c106f5800160bafb4002607e8600028,
  0x80026b00737c8324dc114c04660800c91004ab8802004a4e800120bc8f65000004805e080051716b078803801d6f8004299b4bc0072083d47b0000d080160804121000b048032080009d08000c103f701002808005db026070805a08019b100c774801e08036e90012c080120808eff000714800e202e80004cadbcf8000209c6c8d000014801e050668004008007d3019248801e080035f07770c801a49b21800820dd9dc00fc04130400444afca400c60801915172558863608478d900023c80160828d65000a50802a080092f00519c80060884d000380805227000740807209d96c00420326d8005e080f1af0003b4807e0d31a0004a6135a400640f53040002080119b0238c080040289c800260d9bec0028052d0400062f9070000c08000598ff778803c0b568000960eea3400200545fc006c19b98c001ca2f2f40050,
  0x78918001e0813aad001d7c807a24966800660801db300884c80301a6ecc0028080011b080031301b8dd00120801b9d000dc8801a02845c002808006d9002ebc802c08084f100059c801608009853b79f0803008003df055770802008008050037f0804008003550290d0802689896c008a0a3070004808006170c04c0819224f1f4006008010f101d7f480ae58748000d229b84400f61d29f000f408006790093788236041d5c008208025e105773880660d2f9c000c09cbf4005408007f74a39ac811021e51c01fc080bbb1000e1c80ae080098939a2188006080033706eea4803c08005ad467e5c80240802ec30228b4804a443af8001827c32800880800b9906cd988036d07c3400e6080c8cf0019c08048081ab79001f30800409a09b1000018805008014bd000e98810008001cd080059f016549006e0801e9500ed74801001a9dc004408011834dce9c801838c29c0012258550008a,
  0x8284c3000360808c0826891000c2880600312e8006462c040000808137c50004f0800c080259f000c8880460800da30e6694803008002e7009f8480120806731004c68801404ef20001c642a6800aa78a33c002a100001719fa00806411c9e803e0047ed803120801f9d00290c801edb5c0800362949f4004601f620001a082c19500016c805e082464d000b108038a7f0c0001e080872f00c2bc80043de51c00420833ab7000048800c080052f006360800263b27c008e08000ef5eb9c0803c082475d0003188086ddfd7c001e080c46f007700803602d584001c080025f0800265044a85002a080019100d06881022684dc0018302de400426d8f3000f00806d73001770828a08002d708004d5009b15000a072a38002a0800c2f039b04806e0476d8008e04f23c011c1e59a401ba0386d0016a0f307c001008009fd00b9348036058e900024,
  0x8005ad16baec81a00800c07003f2c828ccf9c0c01b00830cc50009e48080083d28500008c80d609adebf00001880140ee6c00088080019908001bb010591002a0acc14001a0805cd7004fa880340cd14000980814cc9000250801e08003d1003fc4802e3d02d801080e2908018809e487f000008800401cb90007a0800ac103e7c480184a75b4000610000136658a080720803a5b00121c8028026c4c001a48c7b800180677980028080103f0ad0588054080001f08005810c02d1001e0afac400380806c31000e148024080424300035c8030081b5e7000494803c080158f038d94810608159ad00124880080801feb0915e880e807a058002a0801dc50e9664803808039010009f4800a0800c31008580809c08013ff1b00d880ae08011150f7e3c807a25aff804d20801c8d00e3ac82881dee3c000c0ab3fc00260800025910e20801e13afd400640801ab100153c8032080059f010ef880100800853010c68803c,
  0x80009d01ba5880d0036d3800545cce80077c08000bf02fd88801e08004eb050cd480241be06c004c080095f0233348026057fe0007c5246880008080041b02b1d8804e080395b05ecb4808e080067900366080180801d9901e5708038284240001e9b9344001207f72000460a1b6cb00000c8042072c30001408006df0ebb5880d80814999000de880641b25b00084080038f0438188008095c680034890310003e5cad1c001008077b901836c82d0080161501ff2c81e254c790001203fcdc00220812cf10001c883b045fc3800f63b5dcc003632581000220801d4b00159c803808032e9004b3480960800f4d00319080360801d090010e480100800fbb000f0c800e02076800460809715003954803c080b9a10003cc801a0422500048174bc0001608018f50aa7848024087fcc7000084800208016c3001388803c397150008208003b3077de480c0,
  0x962feb00001c801e07b3b0002808007370056a080f01167c0000c080139d0074288072080421f00e0ac8066afaa78005a4a8fbc00020803103014e40803008942710000a08030029d8000361148e400660800bcf00582880464868c40038081b4ff00008c80581a6f04001808004c1047394806202cc6800640800bf58d522080f203472c031e270c4001c0080f8dd001d4082de79fe74004608001df012b5880849672f0001a0800a93041104804e4fc8a00022050ed400120c4e78001250f28c001408009a30158848004080026b04db8c80d8042e94004a08003ad07eaa0800c0800c3104e53880540800551060be0808808004c705e2f081700891c43000070800602f7940018080121f0021ec80340807ea70038ac803008037010013a4803877291c0016025170004e08002dd078174803c1d451c0014101a1400343657cc0032,
  0x8005d1009060802008d4d2f000020834025caa0003c080510b005dd88014080a76500170080060800d8b001f7c8004144054001238fb6800200800281026ff8801e08004a33ef27c80120db3e80028080020b0b5fc8809c3358e000721b48fc01f403741402b8081d7730001248226080003d061938800261c0c400d608011e7234468803808002e3005938800a083773b00012c8066080745d006b88806e080187f002254800a0800713002d488048080102b002cb8817a02433c001a08005176da590801e080056503513480240ccc181000004804608000430434a0807e0840f730000b480260ba35800340b5ef000360494640014080048100568c80c40800c0b0f558c806e0dbd5805e0080312d00e7488198b60d48001488f3a0000676aa1c000a080028706ca808020510f4000a808000a308000ad050571000624a04c00360391b80052080079d004bb480aa082280002a,
  0x1236780090306eb80036080006b07a6f480484db04400ba0807d4d0052f880120800c730ca59c80021d83f0001e08004cf080062f003fd5001e08f967900002880580811a23001698802c8227f0004e05cb34004008000b3016fd4805a0801f4b009540810e0463ec01bc02165400325c99480052081966f00012c808c084ca7b000334803c3680bc002a0801db703a7c081f2081f9f9000ab481480229ec000c2871fc0014c0ee3c0040080160f000a2c805a02d9a8001a08230bf0000dc801866b7d4003003b0b4006a08000c10510c080683738b000240800133012398812497bc60000803607003940800e95149d188008082170d0000b8802808002a56ecbf8800cc80f700024080589701a928800e080128f0e28dc80226d7ad80072080a039001434803802467c004c14b4c4004e0800017080006d0b05810096085ae810000548050080408703283c812a,
  0x8063c5000df082580269e0000a0c414c02f608000c73012e080b4a8e648003608018c10013dc807e080b599000370800a0807af500eed480120811b0d0009188020067d68003a03c33c0036080026b00dd2880061db614002a080283d08c2f88032082e4e70002bc8004724734000822479400700800ec312ba848030226ac400080a19347000014802208175f900010880240b0f400030080029300cea080ae08008696639548050086599300025c80160803c890004988006747c3c004e0801c130028b0804808068d1000f008012080576d02115c80b4222d5c000c085e6c001e0801f0f0592e0803e7c08ec00160800b9b002898805403f09000143c09b80010083fe8007208024fb0060248018084d2f9000354804e02f328002a09a1e1b00000c8006080038f1029d8801e08004250e6a54801e080b4c700bd0080180801445033cf080143b27a8006c665cb00004,
  0x80008906dc9080120563e4000c0620d4000ac928e00002080052f03c3ec80c6080055d0084d080dcb27e38000c08046f900090080960800da30074ac811628877800360800be900c55c8010080edfb006c0c802cbb4944004608046450200b8806208e67c004e0800dc70d257880960800a7500a7448130051e7c01c808359c30001a480680801ce100b0fc821a5b4178027c7aa3c0003208618a700002c800627b0b000180801bef008960807020000035a104080b60805fe30007c48076c45108000c0800e5d0024f080260801f490341fc801c080062f006d44803e2d10900084420b48001e08005950070c4804c081614500143480c27b61300034030af800065e0704002608028bb006d308078186340007007a760000e05289400180801d21081d3c804608006a1906eb8803e08030d100265c800c08013bb001f848066081085f00065883f0080004904dab8803c,
  0xa73c3800040800107022530801a052384001008035b7016a04806c08025130458ac81a008013670016b4800458e3cc05ee8f28c00012026d0c000e1fe40000666ae31c001e0cddd8001c025d4000080801f9d00e470801e0c04f4003a0800053061200808c08003d11e0f688036080315d0013e4805205d43800aa0800329025cb480d2080221b014720803a060a74000c08043e10114fc80240c6f840008185504002a6e12480034035640008408004630266b8803c948b4000320804531006e248088103a4c003c8bb3fc007253e3b0004408996a700003885b008011a7053238814608266570000ac80060800a572b6510800a2696ac0012080017b56f8c8807208645dd0002648030080026921b1b4804ed055b80002283c64001e05fbb800360802c930293a4804c168bf4001805568c00180812fd70009548002,
  0xb78580384121e000006080064900273c800e56efe80084083342100005080640a0a2800080800ad90180c880827ff53c00240377f400301cfca400322f26480006047a1400840371cc009008002f911974c80106c93b4006c0363b4000c2d459c0032080167519ec40801e080142f0290a4800c083f04100004c802a1c605800fa0800959016b5481581abcdc007005399403f204f150034208045c700da24804208009f714a4d880820809efb000384802a18ce700030080001f08003d109e071000c092acb7000018804847bd88000e0832aa10001fc804c0800d4f5985b48024d35144004e79ffb0003808034190010c080126800b4007e08270bb0005e0803c08001e701cf888046a72284011c0b92633000004808e08002e702d5e8806008006471c42388026080071358b304800608003fb005f90808808281e10001e0803c0803b7b0006188008,
  0x65a684003036501c0030479514000c96bc7c00440f466400480800a61001cc480c00c59d40012080d577005d688046030d4400f205166800dca3488000d2080024101b4bc804a077f0801720cbc0404329168000006080069dc7bdbc802c02879c005208007c3020298800608030c7018f24802c12f9f4005a080092b0018a0801e045a34002e080096b05fa7880360225cc022e08002231327808038080222b0984708018080481d000920809c080017b08001eb02a27900d60806b4100023481a0535eec00ae1723600006916474000a081d86d000240802008001a503e8008016360bf4006c08001eb07d3348018050c64007404766c0018d48e1c00782eec5c00e208006cd082500805c080102b02d6e880ba80acd400dc26592c01aa080eccf003588815e08023591117cc80060800c11032f00801609d01401e6,
  0x80044301bb8481840f2afc005608002c5026060827a2d07d400ba0802c3900a968806c0b862000505343400006081b4f1000a348028080092301b27c80020800617ab6620806c08cc7ff000038800437ab8000260800b3f35b1b480d60800c1152f7b88014869120003a085424d00027c8002080eac50016188076080e7c500096c80d2b8ca58009206d68400ca08003b9085f2080f801fb10047a08009f71eb7a48024083408b0001f48028080046300e9ac8048082cd8300048c804e32a4380072081b940008155e1c00161426f80050081a9d5001d1880ee01fa4c00de08018d70539a0803208023d50c4f84804e081f6a5000620802e0800bb70808bc800e0228e8001c08000ad01815081d0123c10016c080fb47001878807a080e84f00049c803402033400d4087f54100001c8346179478003879bf2800903a64a800100800b3f0086b880680806e3b0010788016,
  0xadfa000020a0eec00b808000bf08000ef02fe8d00140da4f4006401bf3c001817b9740048080015b274b9c805c080835700098c81860803d21000478811e0801e0b041c6480780800c2509929480420802f05000dc880540692a00002084a0b300006480120a65189000008807c6f000000140460b80034b66cd001140800cc70063d8826c6835d00022080187f003d44802c0804f67032944802a0800083021e80803408007bb01fcc880660801d6915a1c4825e0b17b000da0800653106a5c802414cb3c00180254e40060091844003608016cf0981c8819e9c1edc0106042a5000724ee19c0018080f3fb004a7c802625b7f0006608fa98700001c819208060730192a0801c0873fd500004880c00803c850062888006080150529b4f4803203095800467e70d403aa0822da50000688046056bec0032080049d19c4d8800498dc60000601a2a40020,
  0x27fd800a40800059080058108b281004c08000c10532c884380801b7f07e3d881da08005fb04a004801a08009fd001c7080fc0802ba300432880460302c4003c0804261000bdc806e0800f290349d8802490ba7000181b22c0000608cb06300002c804c0969ea700000c80a40809287000b0c801e08000c7034b68800a01a8a4001408003b900db2c800a0805413000b28800e08040db04f9e4808403be24001803031c002815acec005401ce540074bee2ec00420803571016c708042026da400840800e570023a480b2107ca0008601fb140222098f3003b421050801bc0feef0004c09898800721e58a400300800065704b448002080075102c1b08034029268003c0802753000e708012080089f002a8480da0809c110003e8806408133000180801af3003420809004b240003c08094e70002e880060babdc002c0801ff30130e480700812e9f0002948012,
  0x8035ef000708803e0cbd440024080a87d000484800aa538a0000e0801eef01292c801008007db08bb54803c0800517271b84803e6e2a30007088e150000c0946def00001880300802cad09f61880480ba7c801ca08024cb01540c804608016eb053b68805a0b2f14003806dd140028399ec400480802795000dd481b616aef800d808004a918fd98808657ae940016080015b146a908044080364d00102880240c68c0001e08002e70fb9d484900800fb5002f64810a327b3000460832621000114802c0801159027cd480240803c97000d3c808401a0cc0004d6e63c0018080006514349c800c080836900317480500801a21007c2480a8080560b008ef48018967624004e08043b50005f0800c08003f528f298804e08051c1009a24805e08000e30356a0801208021f51297d480264f8490009036893000464112c4018c080124700a5b4806e01c390001e4ce80c0046,
  0x8036f705401c805a08001d30a1e60801c0461b8008c08002511eb630801c080045d0034c88014080009d78d990804c0800577009828800608274f1000ce4802037cf5400580800e9500d50c80e6080064100721082b614cf7c00ae46f7e8019a080824301715c8006080013d0239f8820408002330213408324089628700009880040800fb3044d30801e080046300a67480242b3f1400080815b690001ac804c080035b00bfac80420812ac10000c0801202ada4001208007ed07b408803ecbf6b400660824a3300011080940831f610000d88060707958002c0803b1b0022f080e8080a987000420805a48b2a4006808019b10075ac80060800d8d002270804e08006fb063c74801c538be40026098d64b00001080be2dbc7c002a08001a50196e08170d20040007e0877dc70000748564080013700fd1c80d608006df006870802408007c900265880566b6aac0052080b0ed00187880a2080224f023c7c801a08002cf1776408064,
  0x801d99014988801e08000a3080035b0625d5005ca528c4000a080025f8a5b80803208092cb002cfc815a710aa80048363be806da0347d400120cc800000a081780d000b648012080005908003770d73e9002608001a500cb9c80227054f800561947d400109aeb04003824ef14001e080045d629e40806408004ff012b888032773cec00540806be10004b4801c31215c000c0211d40060080010d039594804a0802ba9011c98806004c478003008000e501cc48809c045850004008029830504f0801e0648e400200800fa302dadc80667f0118001008096fb0001c882e4294040013c70213800444b8e40015a442a4c014401df64027c080260b001c148162080fd510002888048080082103c85880321bd69c0030082327f000bfc800c1079a400240834e6700017c803608001af08002d70352e9001e08004451a2d0c80061bc6a0001c08012290ede58804a,
  0x4f1f0001c0ab8b8004a19574c007608131dd000bb8802a3f9d5c019a0346300102080008b0800097041d3501027da95801900817161000228800c0804b490069f08008152a80057a08000fb3ef90480120800c5f382d888024086a777000060800808016930014308084172e68005e080059300f86480180808ecf00057c80207725140010b8932c0026080007138e810800c0800c41003778803a09a83c01ec08002e301712480f808d44c01720823d83000918801a0a919c00360842c5f000098800605720c0010074c34003e08009770093108084080059f13cb6880186629f8007e0805b4b00509c802e0818ce30001e0808ac832bc003c080d4e3000204802a080000b080023b828481005c3ce458002a0800b93002c1480063619880076027534003612ff9001ca08007c30439f480347b7bb400260706e8004079bd680014082268b000260804c,
  0xa8d1bb00000c804e080274d00183082be69fc9c00d210bc3003f608c5d1d000024800e0beda800300800a67003a48800c10000b3d3369080280800e71018c60803008000892565c0806c1993c80050cbc4e800280806c55020dd88074021a9000b889c760002c2bfb5800dc080010f092eb0803e05a67400cc118f6c008e08045d900b5e0800cb0725800060800095080010d0e31b5002008007ed00508c804e0801b410027208006080007f080010f021b6d001204ec70004c082b9b50002b8801808044a10058f881a6080215f0560e48096080363106a4908054080118d001378805e09a4c3b00000c822208082b10007c88228080440b002f588018089f2802c408005952190c0803002ac60005c0802c090069088060170ff8000a10c62c001a080388f000c208076080f60d00042c806206f770000a0802b7b000834800e81d2400036735e2c001e080a291005048801808005ad0a1db8806c,
  0x8252af00071c8126080413300bc9081a404802801d4022340010e38ee5c0034058e84001a08001bb11645880165bbeac0008db8bac00040922b3f00002480b00803509007b5c801e080105101b1e8801cdae8300018080018d011c408008080fa6d002710805e180000dae15548006080027706bf5880360801159037fbc801208009e3289f98800c2bf44000720806cfd00039c801a0b198a7000008840608000830782c4800e512c80006a9b5b0c00060802cdb09d26080140800abd0042688004080007f0317d080c65ed2bc03fe875bd8016e1e62fc000c02b63c004e8aa95800367964440030080065b01c274801697d0a0000608a0a0900003c801e0803bc3002148805a2ca02400120800905004440802c08060ad0141e8807808014bd05db98802e0802d1f002a5480aa029f78000c08000710800167091e11006c890f78011a081215d001414801c080751f0005ac8060,
  0x800305015cc08012cd15ec004857ea54000c08001f30194f480320800f670e14d080ee0841293000294803002eaac0054080042704da2483c2079628002e08010af14f85c801e224d9000480802f7d01230080b40e4978001a156e9c00a208094b500686080300801f8500a0408052b39a84000e08094e1000700804c08b9143000078818008002a508007f700544900720d0614021813a1d401123ed030000248eb9400b408006c501606c800c0818215000b14802a08128150011388024080e93300037080180877dd70000e0801008016c3039e40807a0551b4003c0802ccf008644800c0800c6d5ccd74807e0800449019b4080c0080010f08001c10d85c1002e031914002a20000079077708014080063d3cf11880040800029080004928bba1004e080061f003b1c8032080021d573b6081547f8df8032608006a100c94c8004074184002a080157f00c3908030083d597000090800c102e28003009cdc8009e,
  0x80006d08000df035409007608011c3002b8c802a081ba51000708808608003fd0063348088080259f002ae480121810380020080163d003638805e01bbf4009c0fea2400c208019970684a0847e4d9394008a08000c581f3f0801410454803520801183045a448096080207d061518800630defc001a078bf8000408020e702c4f08020451550000a080067f009e34800e08016132708208046080649300093c80261fb11800e43451c0005a08a46c006410e654001408003a917735c80783c6fa4006447fcac002063ebac010608002b3046c68816208007731b4c8c80b009bd97300001c801e080149f007078813008007d30031f88066032ba4005406f624002c080df7300011c84a20800bf501a4a8800e0800185172aa48052080051b024c48809e0757fc001e14a2b000340801a89011d788002024d1c006c08196d300125c801601c860000808003d11fcbb08028,
  0x959240006080ff8b000a18800cc2e480001e28d764002ac9f610000a47f8a40014080010703f1ac801e0bdbf8000c10f8e000240800653260f48802a0800419012e3c80600803217007a3c80be0800dbd127ff8820008003ad024dd881de2f9d84004a058c48000a083259d00044480308bd88c009e63cde80040080025f00772880266b8fb400520800d796d7e08802a034fec0078080010100ec4c8014080028db4a6e48004080a1fb0015b4804a080038f4c217082fa030fa40076091f6f3000030806c080524b00d548801408032630025d0824408001372e2b8880680800853516958835222109400389672c4000a09e430002c0806ac90006e8800601fa2c005a080103d00a258806c08004ff002ec08040055a4000480800e2723991080389b2e40001c08002590f13f8802a080059502295c800c080de1900564c80488d0e4c000e0800301007250800c,
  0x8064490043c48252040f00018c021328000c0800e7d062570800a08000e30335f480360800e7500a290803801f9a000222630ac007e0804ce70005a0805a2388540050080017505065480e408000c1111d2481ae08011590a82b8802064abb800be080002b26378480800b798c019c4b14dc008408001674e5094800c08002a51ecaec803805c38c0052091b0000500802f75001f60806c04e9f800d6089f799000084839801dc3c00180800335101ce48016c5be300030380550001eb2310400381f40440030324f5c00460802a6b006fa880380ac78b100000880420fd8ec000a0800ce51e27908062080089b04d5c4810c0805419001c5c836008040b1006c9c80d8080008901abbc8008082d69d00021480469799f8001e080061f13a9048050080cf6100279480060802383001580805e08003df061794828208053e90003c0825208011f5004dac803608d4ecf0000308086,
  0x8002d715cf188056080006b06acfc801e08005cbc123208034080610900064880060800d0f0069cc80680354740006094e40f00001080820979d17000024803c08003f154bacc80d411a65c00363c28c000588e7910000c9f5bf8000e08056ff00950c80402c09c4001a080016f0189b880e2080a00d0001d480542a575400c20811255005158805a01d1ac0082080103d30078080cec3a73c00646e0de401fa025e98001c0e5c5003ae1587b400081bf7f4003a080202902cb5080360897540036080480b00382880660800aabcf01d4808c0809025007d3c80d66a5fa8006c08002a52f0f70803e0802b9704677480124b29f0001c5ab928005008005cf00df4880161516a40012080183b016008803027e988013ab2f1bc003a08000290800119b025c100500806f1f001ea08046042234001e0803a670022388096081345d00102c80140800251015f2c8030,
  0x80ddcb000bf080460809e27002ebc802008000ef03c4248012293080001608005d10b6724804a082595d0002c0800408125a10002b88050080eef1000128800c080006587e600808208066f500038481ec0b1024015c577344002c03d2f400be08006a1004788803c046f2000e602c20c00181edcc4000622982800103ad1a8002a17d18c003002178c02a80861640310081d49b00039c800608000ad080012505368900263cb2040018080cd3d00218c801208038a700138880180815b0b000478808a0801e49001b34803c097f84000a3c5c88007e08045af00036c803c29ae4c003c1dab04008c08001cf01747481a49e54fc0018289b1c0214425b5c0012026eb00032b089e4001eb569f0002808a0e7d00006080060800ae5069bdc811006e384000a0833ecb0001e081f40ed8780436053184003203f0280010,
  0x81cd150001d4800608d370900001880240800449062bb08008080605300080080220fb3ac033244dba8025615c9b40312080059303af0880a408000ef0b51c0806a421c1400ce0804879009fb0806408662800660a9104000815d4840012082e3270000688006796124001802916400520800a3d018ee88014080042d4c4000802a0d9e6400062883a00042080181302b0b48030083452500004c806a0800fd104ca2880660800049227bbc800e060100001008011270565e080540fbb980024080c5fb001770800e080139f002d04801e080079d002488800608009851fff04802208d6025000048800e0d318c005408618b50000d4802e0811c230000d882b808153e30004f881260817c2f00060c801a08028bb010858801808082c700482880248945c000360806cc700ff748072080860f002fb0800a080738500149484400a137400180bf86c013208014e304fa388064255a800008,
  0x30470006a0cbe5c0036080139f2435708024080017f06b8f8802408003a10092408026081654700038c80ba578800010e1cc8c40148080032b08006550046ed004e080021d394c98803c029040001e08001d3009ccc803c080031d208c44804e1800007998910843808022b70b6b8080ccd8bdd8002add42ac00423d6710000c041f5800321a9fbc000c01f9e400420800fad008d68809633368c005277d9a800260803cdd0090c480700800119080080f00dd35003e25d08000580801da7003030801a08008590ec8dc8016080004905ae1080080803ca7007ae0802ea4c4e400080800a9f0183c4838a082d1870009a0837e0805f3301603481b42446440050297bbc00060800bcb0067f08042080026500a9c480480803f7d001c1c800c05ee1400b48a613400220800c25001968801e08050290052a480540869247000024800c081d75500027c809615b6100024080167501c3688012,
  0x801c5501e61880080b1475b000008801608003979c98ac800203606800122a8a8c00180b503c0042105310003a080138718b34c80140806e8900095c801802bdb4033a0801343001bf080ba01b0fc039c22314c01261e1b48002008032770657b8802e08004e10249b4805008086210001f48054083e30900007c8024080048b0e76948022b17458000618720c0026080014b080052f022cd1001008021490178b0803c083e50f0002b8800829909800b4080f01d000340800608028bd00d7fc802403f464001c08030d700072c805c080157f000c2c8028081ea450002dc801a01a2e8007280aa4c01b608002ab007e58809408004ff43788082300806c190015e0831e0808891010664816808017ff019354800a080056504b3008020080919d006a40803ca577d8003608080bd012ddc800408f604006008040bd02d4d4801e0816bcb0016c88036dc5d8c00380801f851308c4802e1000e00008,
  0x412a003f6084d8b50003f480b20805579009510809008001d3080033b037cb10008038a20004689c81400020801da501147080224b7a340006030b400042080a55b003cb4801e0801549097e00802c0800053032cd880e208000c1080017f0457a500980238cc011808214e500006c80320800c25001520801c,
]

theorem S0 : RSFrame.seg 52999871000000 52999871997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410510000114414004514004504110410514404514504145150404015450111400515510514545555055555510411550511515451515501551555555555554555555455555555555555555555550555555154455555551555515415555555555515555555551555551555555555555555551455555555455555555555455555555555555555555555555555555455555555555555551551555555555455555555555555555555554555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999870991808 0x0 D0 7612 = true := by decide +kernel

theorem F : RSFrame.finOK 52999871000000 52999872000000 52999871997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410510000114414004514004504110410514404514504145150404015450111400515510514545555055555510411550511515451515501551555555555554555555455555555555555555555550555555154455555551555515415555555555515555555551555551555555555555555551455555555455555555555455555555555555555555555555555555455555555555555551551555555555455555555555555555555554555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999871 * 1000000 ≤ n → n < 52999872 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999871000000 52999870991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999871 <= b) (hhi : b < 52999872) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999871 52999872 RSData.cov b hb hlo hhi
