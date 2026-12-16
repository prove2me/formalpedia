-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999858
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:16.025558+00:00
-- url     : https://prove2.me/submissions/ef4e52fd-37dd-4a9b-8cfd-b22361153ad7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999858. Every even n in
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
  0x800b23106bb4806e04d69000369cd2140282080038b00500081fe0403e4005e91e078001408012bf0056608094065088000c080e417000ae0801408042050006e8801808016750009e8801e02fe9c000408007090029dc801e08b86f1000018800608559c100027c802c080690b00055c802a08002ab035d70808808027b300384083f208001b101258480a0083143b00021c81b8080083f95d9f480900800e59460ad4801e08119390002508010030570006808000e9025160801053994000a80805219023c10801a084aa6b0000f4808208005cf00d00880ae02af9c001a0239a800781657580024d2235000705e05900024080044f07d388803c1c7df0000e0817df1000844806a10000594936e0802c0808b0d011678804c08001373befb0800e08014cb0543ec804c08095bd0011c48014082602d00106c802408019ed000ed48024080189b0081c48028100001fd5ab24800c080181d0a13f48024080010705e644962e,
  0x803577020eec802c080eedf000b5c800c08006bb038324810c08001f35df45c808608051f70003d0804608088850026c480021ec22000f02a3380004e0400ac0154080009708003f103f4ed018e9c6da000280800e870087f08026080038b0158a480880ca1f40030080ac09006ce480020802d4d007f10806a075e0400fe081b3e90001c080ba0a75e400466fc0c000a80800e59095eb082f0080024106c6b0801c0212e80006080980b002784800e09770dd000010802a16759c000434f3ec005002689c022c031e8400fc0936ec500000c815c081315300227480d21a3628003e0444f4006a08007d3007818800206eec400180807f3d00270480ae0216b801144800002c7a602c09608465d100011c80300810f51000484800a51c060003808081c7002650800408005b30b7558801a08004eb004814800c0800f1704b2bc802839b304006203dee8003c02fe1000e2,
  0x8024b500ca5c800c08001a508001cd09c51d001e0808ee7012db08078dad120001812da70005c0800985030fe88078019f78000c08003d10459d08010081e20f000270803e08058f900ee0c8208084f9c300021c826c15a16c0064297f84011a091892d00003080200805639012190804e080098908434c802a0801273015d0080b408000e9037b38800a01a5ec004e08119a5000ee88030080b0b10032288084080005303e28080b00aa020006a243c3c003c080023b0111cc81ac080052906f6ac806a080bf4d003198801434a180000c0803f5f002008801808031d5014a088006a7f044004e03c0d0048a080b44900021c82580948540014080166d016b5c803c080051187f2bc80340b718c002405406c0050070acc009608007130068f0806408004ff0162a8802c082a191000530800c081bb09000088801c0216c0002a091eceb00002480300b0b140056120560000c080529d0006b88022,
  0x248c0000b45b4308002a0800d0f00263c8024086aec7000104800cd06244001e0839b2d0001d8803a065694009008189a100051c800609de1800140803263003ca0800a36e19c00aa08150b5000118838e080031301c674800c08001a50244ec805a3f693000020551bc000a08001a30252788042080142f00111c80320884cdf00005080221167fc01980807beb0034d48198080174103fd2c827e0801c8100fc10800a5cb1dc003c0b5c14005008010690887ec802a080065501b49080280800d55001fe0805cd397c800240897200024303ae8002e08071cb00cd8c803e080008907d600800a0665c400b021b5cc00220e722800780800647802a8880b6067f7c00d008001b701553482d212ac18003c122ab000062f15fc0052169980002a08007ed080085d00246d000e08006d31916f0837c080006d0589f880c80525f800300b98580022,
  0x80201d0a19f081740f93b8001c0820d670004b0800c08008c3078fa8802415183000420800d79025b6c80060800577025da0804a08d5a1900005c80b204b4f800600802c3902b7b880320805a1f0039ec808e0803e4102dbb8803608041ef01f9748060080e14300030c80c80833a8d00008c80360826111000080808208038d5000e7c806008001a520d4ec801e08003c78d9780806c08014330073988006680034000806ea7c004c0803f3d00f75c80480803ba70651e4801804d64c00380804e37003b2480185cedcc008220e0b000240801367002e688078a9fb7800080845c230000b88016080103d001eb481380802267000ef480b0997e94057408000c508f49c801408034ff000874802e23a5a0000808038cf0013708064080748d000588802a08014750273e48084080121d000e048012329f880026082650d0000bc8036080cd3f0001d0808404c7f8002e0802209001374803c0f1734003c1b96e4003e,
  0x8009d9003ec480a2080036d005430805408434800d4063380024c376b98002ec3f93c0056080082706bda080a8080028d78ecf0816008043b5002c108194081e0530003c8801e026404001c12723c00600800a7500edb4806013125c00ce080032900e678819c088e23b000060800621d1ac002008001a3027d1c80703d4d3c002a19eea0001a053624003c1d27fc0052080081500d5f0803008002878227b080080252200100080062b0723608176cebeac025208003df004db0806c0811eab0048f8800408002510062d08096080151707ceb480124648200020311060002e06f75c001e0800665009c18805408001f701ff20807e0801d7d00558c802c080276b00308c83f008016b50060c481860bb82000100801cc900390080245bd5c8008c719920001209cd54000a02daf8001ebb25dc000c365d9c007e08024f50021488014,
  0x14f514005408015cd0e91e480b008356d700067c806436f81c000e0801ae30d36d880120c6edc3000004804808531e5000314801e0e71d800400800a679b4c4880141569a0000c080009d08000bf06ba590036080108717bd5c80106c456c00300c08ac000e08513f7000080802e0801a11032d6c8006165d080074080016f080019104d5d101022c246c0004128dcc0008085c75900008c801c080478300039c80840805ed902349c8012080014b08004d5010c5100660800ed1001554817c080340100498482620821dbb000bb8809e08d58c04c608027c500cc60800e0800283080076100a985007c5b77e4000e08441d90000d0802ecd08cc00420801505043e30803c323ce800548711700014068978006009a3180072250a9c0010136b6c0014020ccc002208033f10004f880020801445034abc800a080fdeb0012c080680800cfb0f6e908036a935340042083628300040080040a40580072,
  0x800edb21847880301741c8006621753c00680c85c400120803cf1031d48804e06764c007c0e3994002482cddc003e080179f18a090800602c774001e0800611002518804c1aed10004e08913c00780800acf00993c803c080e05300276c804856f8d4003808000e94608d4803c02056c0046080010f30eaa8808c08005a76d051086d001bc90024808006fb02c6808070b93ca00002080038f65dafc8028c483cc000c08020e3000714804e01d2f80026220c04000a0847d19000078800801b8180004033420002408000670445388002080ab5b002b8480520888d75000030801a91c0340018080023b01141c801238c1380004080016100b46081d6080191b0bdbec80100806b0f01a4b48008080120d001624802e08000bf04bd68800606642c003208003df030778807609e65cb00000c88ac08004e14cb3fc801803bafc0020080004f0a80c48010,
  0x7447800020801b5919d6d48042082cea30001a08006085d53f00002c800a180900000e0802c1700365c80100815767000b34804a080059f004430805e082f55100027c8032080010f08001373d5011004e092a7530000148036089df800420833abb000334819c080a3e700309c80a808008f9002cc481f432e9ac018a080033d5e86008144080a93900a698815e085397500005c8048080425b001f54802808018550014648096080dd35002df08072124b24006e61c0900042080092f04c07c801208447c10000388010080010700ec28801254ba9c0084057ccc0024212b2c007a0800c7719a9c0807e6d57c4002a080028100799080dc55cc38000e30dec400360802fab0073908048080040f13d8a0801237f3cc0100084a1bb0003cc826604235000060802383006994801008000ad08001a30886bd408a0823dcb000090800608068450002c48056ab5608006408069c10125708158080005306d7c0827c0826ff90003e88190,
  0x801aad000aec805617c0e000420945e1d000014803402609400300801609012084800c1097040002039368006c13f8a000dc080107b0441a8817c76f49003000804219036fb083dc083bfb3000318808c0802e93000ca08018080594d022190803a08000c7124b0c80d2047478001e0800d1f0040748044080018d02912c80046de024002a08012d102bf68803c99db00002c0851f410001588064080025700d9e080486a9b9000620219ac000c080013d0958948018084d3b30000a48022bad800003208120d30026ec800612ed70004002433000020800d3d1866a4808e081d2fd000150806e080363b000e84809408dfebb00003c81fe080763f0073508174082aa6f00022885c408155d5000180808606d234001208004bd00343080400800fd3004ef0801abcc744004608000ad04ab50802c20d5380006088933f000064805a2136f8000c0827e510000e0801206cfd4000a,
  0x8003a1003dc8806c2000005352e90803e081208300020c804608002b300937880080800455018ad880220801ead029c1c803c0806a4b00036c80240800c0706d524802c611e4c00400800061080018d060bc5001a825268002e0803eef007fbc800c0800e5d00207c806e08001c10409a8803a080022d02c31c805a13713000500800d85005f508012080038f15940c803608007550c22008064080092b5a18a880500b651800f61b721400b804cddc006608000131ffe308018457d4000660294b4000c080004f080042d0676bd0080080258d0d5d7c809a080016f08001991113a90104080416500632081f008003fb85c140850411f2c8000e4ba6240006080011b011cf0803a08148630008f4800c08043af02469c8032080de830008e08036084219d00052c808408023f300175c800c4a37a4004608000e5043a288044080010102d280801c08021d70bc0888006080346900c99c802c081f7f300076480428bb26000240802813000ed880e89046c8007e,
  0x8073df0013448024136bcc00f208d5c3b000038804c351930003207b1840048020b0c001e080048b004c40804808008c3001cd0804c0803bad00f138802a169c5c00200801319000fd4804e08bf7dd00002881fc080033d0dbc308524080026507c048804c696630000808011c5002680817ead433c001e01bfa8006219b28c004c08038c903888c80067bc960005a0800d3f0caddc8002066308002a08012b900e1ac8058c5796c0002080aa8d0002e0802805d15000120fa74c003802483c0034080a03f00369c805007ca2400549eb43c001e08035d5005390806408057070017b880080800df3042818804cba5ca0000c08007b5001d88801808002ef038fe88038205aa8014a080030500d96c802808003130b8164802c1a0e8402a60d442002e60802e1f000504831a02bc600006427bd4004c02a684001807b84c0012,
  0x9e1679000010802410d8a80090080b48b008de880225698bc00327331800034791c88003e230f0c00460800ed5099030800602859c0036354bb802001192a8006c08049030040c0817a0800af300d17483d6080100f2d4260807e0800b570062048096080669501b7f8800c080125306b3a0801809677bf0000308032080201d0032a4817808004550fa44c80c8080219500733c80480801813016b1c80300e91ec00121ae6780052083fffb00003c800e0803ed70003c880401136280036086cc6100009c80da08018b300098881361679ac006608050b7016f208032085c6d7000094804c1fd5440038080091d536adc8010080003d08001f315fc0d011c0241dc013e08000d3080042d0122e1034008001fd08004090146a1004e6a0b0c000c080080f01985480a80802c9306897c801e0800dcd0033608060080130d063720802c0800c7377294880de3d8d0400b82a4e24001a0800ad90066e8804202248400b8,
  0x7300800060801c190514ec80140802113000d1c800608000b542f0b8801208018c10063dc802a0800cc70abb80805407137800100801a8900412880260e9e9c000603c5e0001e080024107d39c80060800283020ff8805803688804d40802fc3000e40845e090f2c00600807d1b01549c800c080020b8bfb14802a08533cb000038800a49746c000208044a10007c0801e4f1614005a0803e2f040cd080040800617029988800608182830001148026147a70005267dbec0042080028d3233b8803e01aa64001c04bce400080747bc002208005d50051c08066080183b00ce94805631b578000a070134003e0a0e927000008807e087ba370000948142080017f30d7e881b80b7cc8008e0800335a53b94808c0803f65002ac4805804e6240062080035f042a6082640801d6900fed88004029fd000963acf5c0042080628d004ce0819208044c900c96c806e0818b350002208048,
  0xcaa58000e701f140058439ee400020cdb98001c11bec0001e1b237c008048821c0126080366b00795880c4080a7d700087082480b54e000040800b8d004ed8806808000ef08001190744f900a66e2c8c002c05b73c0118080127100147c81c408082cf000c4c811406b8b4001c0800b5140506c801408034f105dbe48018080253d006d7c802e056718000c08044bd02a6c080120800dd5002d548020026c1400823b75b800300800623d0cab880c20910fc0070036e7c00080a3b5c002e0804c07006348807806cbe8000608006df00d6bc801a0804faf00f3e880460800a9723de9480260802ba300092080040804e6700a21880200800277642bc8800a089c2e70000fc803808005a764f6f4803a080003d15d7a083ae08071c901926c806208004d500d9c0845a080f0bb00636c8026021ac000040989e8002c9c7ee000400800ec3001aa0806c061b4800a8,
  0x163f30000c095c5e100002880a00a76e8003cc71fa0001215f3fc003c0801f990faaac801a29ecf000280800107080010d016e010030080830b00be20807a8aaf6c0012246f9800340800e87012ba0800ea9972c002e0800df314b78880320802881079b148090080193301cfdc8034080138b24cf0c80480804369005e8c801e0800175080038b01a7f1007a081eb15000d7c80dc0800e090010ec81165583c8007608248110012848014080082755d5ac80180800d79021d9c808a0806d0f000740801208017bf00215c80284e672c000e3fa630018a080ca2500024c80ec59838402168a60980010083b32f0000d88042080056500576c802a2dd6e0001a0624dc001e0a6dec5000010802208008c31a2c5c800c080a7b1000b4c80ec22e64c00b203e0b8003c03a920009805e970003622db9c00f650b88802020810b83000f6c80ce080022d0f39f8808e2ffe44008a,
  0x8100730000e480020801d7d0755f8800a080023905085c80129e0f1000020335a4001207cc280018167938001224859c003c080a13500017c80b808007c3027abc809c08007379e53a4806c08006d301812c807408023e30425b48010718734009e080d27f003538806a08003718ed694813e241e4800d202328c0042ab06c004ec0806e750005588186252ef40018039a5c00c6080046901842080082a6df0006a0eca240014020ec40006080e4b5000a7880120c962c003c080010d06de1c801e080341901319080243775e800420813d570032b4803465b3d4001406cdac0084080402500ade480300c0ebb300000480820bac780084080df850068a08092c35ec4001cddd5ac00720855129000120801a08740e70000f4801e03fe500040080016701ca1080aa080ab0b0004e4810c081b4690000b4830208002cf0cc4c084600801693002d008008,
  0x3f8d24000c0802597032e5c801a08005510072a08054c2b3b8002e08096350056648006080b7ef0011708024080364d0285788192080029508005ab00b0dd01d4040d9400c00803229021bdc813e081b02500078084dc0ecb18003a022884003e080260f002cc880280807cf70019f880260804fd900ac64807e63af40001e036f4400181351f4001205bbd0003008004c100301080780203600048030070000408000597aa9a88006cadfdc0012086e38001808153e50008b8804448436000163800003aa0dcc808a03c5a00080023f60019c0801145036498802c03b1b0066c2d2c48014e08003fb00aa04800c080988700063c804a0800c410b00b0802808068bd00156080488d24300002080b2ff000704800a09b55af000018805c08004fd004dc08004080259d0015a8803e08d1e4000408000fb01cf8c803c080002b08001910ae0cd005a08021b313e0188012081f381000144809c,
  0x80146f004bc48004c21d8c00060250e0001a03e09c00880bab9401684ed02c007a080496d00b3c8830c01f84000340814c9b000d3880d802a198013e0800a630b0cc480020800355017818801207fedc000a99e8b00138080293f0007808008165a10011a02ee8c00f0080028d00a564800a01add8007aafe8240042080041904ae30802427cb68003a08005810c342c8012080179b001590800e0e2454005e0c4b48000c0800007276000801208005cf16dafc8042256c980102d1b9140164095c6c700002c8612024778000c025c9000420a9fc400460802f81003fc0809610548c00187c074c004e0489a8003216a95c001c080040761470c800e080009d0172908060153fb00022080fcfb00027c802c09ad840006080238f009c9880640806a8701e060808c0840ab1000038802208009550226bc800c,
  0x3c4908002c03e9f000600808861000cb08088083513500078081c408000e5135148803423b230008061315000460803341001ee4802a080e35f001d7080f008008ef111690804a0e7aac001e021e000042080557902a22c80ea080090500290880cc080040f55c63080ee080555b00f6cc800837c934028001b9b400cc28bf3c0078080006555bdbc800230eac800720763fc002e080055701d9588006080003d061a1c808c03b95c009a09f9000146080013708002b3013d45004008006fd10a6f4803823837c000408010a554ac44806e04f960001c080028303808884560b9634005c080298304b8cc800a08009eb002bb080c208d35d7000074804c080027702a84c812808008333a981480be9ee8780008086b5800062f257c00580801df900653480080802429000f14814802abdc019a08009ef1f44b880420fd2c4001008003d1067f5c80cc081090300048c811c,
  0xb4f38007e082ef3f0000a4841408001f3067bf480160235080012296f34008a41f730000e08ca4c015c9dc2d4002e082c3fb000060802a08bc2cf00003c800c0801d2304937480429d8f30000602c3f4006004167c00083c78940034080006506372c80180802a8b02d5ac8038baa39c000a0700f8008a0800ffb005b5c80385651740046080357d00085880561970e4006408016c300189c801e08006a308ae588168082906b000e8881046dff600016080006508ffc4803e1dccd800040bd87001740800bdd45562881bc082e19b00093082e80800a8502d8408038081f2a90000d080b20e6c7c000288746800120800d8500298c812c7b641c005a08074fb00125880700a4478000808162350004a8800a4d8854001a407500002a07358c00b2080006bba3e88803808002b323f8b880ba08014cb0d305480340800d8b05dbdc802a,
  0x8008f501d00080247dc9980004080084101bb1080664fe6fc001e453f7800328b574c009a08054190010b0807a08010bb04cc34800a0802417050a78805001d8a8014a08002ab00e72c81ea093300001408016190023c880460802f09006c84808a080788b0046f88002100144002201a190001a64382c00dc080049d004164849a08000251210d0800608093e50033ec80f408016f700ab3c803203ad7800180814d730013b8800c080468d002fb0807c0803aeb001488802a5a111c000e0a919800040802eeb0090c0803c0b2e78000c0800bcf00ad70801818000073f8d00c0360cc924009202fed0002803e16000181eedf0008408000df013038804408002cf033e20806a5794bc00125816b800380800115039bc8809a08009710b337c801a339710003c080055d0257c880cc08004450e608080d80c2c300036084cd40142080013d0152a08044,
  0x818b650001e08002080a021000d9c805a078aa8011e6726e40122080571f027fb8816e02f614002805da1402840667040232080003d08000434172110020024d900034081d28500049880180810f51004f088042078cb4001a08000950d9d00804008010c1004080801a05be1400460808be10065408048bb92f000020407140028125e2c00803a879c0064059e74002a59b2c0002c0827a6d000748807e0af18c00d03e26ec0224439964011808c184700003c806e0831f8013e41f9b402be08000470a9880807c062a18004408003f117ef00800a08000a70c1c44802aaab0c8004e080014b08002e301206d002a0eb8d800e49aba20001a080826f012794802a1e3368003c08002f500c76080040802965068b0880ba080019155d4e48044c127dc014a0802141000bd88298080635f00058880380f168800469cc414000e,
  0x33dbc008c3b946400580800c2f00237c80260384a00004025e48005a7b4644005a08262bb000d5080140acb963000008802202c5d400ea0801af303ccf0801e170ea400020803cd1016310809c080003d03c0c8812004ac4801080804511000778803a0800067080015d10ebf5004808000df05f6c480423c70e000a2080112700585c801803b1fc00120827a87000288801e20ce2c0006080007f0800107145681002a12995400ae080067f0776d0801e0801ebb0076bc804e080071300a36880420899a5b00009c801e08010a50017b880060800cb30029948050ddafbc00645c3fac01f80803df30285cc824e081de5500116880428eb24400280802acd000ffc801e0808c39003918808c08098090005b0802e02529c002a0809343005e20803208001b1064dbc803008001c90800281010cad005e08020fb16776080561086dc0034081bc4300014480f20af079b000008808a080049d04feec802e331998000c,
  0xb234fc002a08019490041c8803008069c100b9f88006080153d001f6c8072080e1010018288060080b69f002de8809c04ae700172072f9c023008959400220dcbd80032083c38500023c803a08003730c6b70800c4afd7800782e5ac800320f9fa400941d2884036208145d90012388024a6f0f00036080cd97000a54806a08003d70695d08030114e700026080032903005c8076080023b022f08802a080170901e29480180e6364005608013f900c7d8801608007f7005094803e08042dd03e860801083d240004e101ed400ec0800f43621f8c803c0806b95000bd4808a09afc0027c4fa2780204080a80b0004c0807e080071305a49c82c41a4ae4007e10b140001007896000360801c45005f348012137bb00002439f6c001c06006c002608018a71924b88034cb14e000a8a7dc3000540802fe7001cc8801e05bcec003c,
  0x802b4b0017f0801828cfa0002a08041cb00cd3c804e5cd11000040802c81009dc880424561bc009208000ad0289c080a00812f91000c00827e2e78e401720349200030033cc0021c0800e091555688066080109d001dac8008560dec000aad4288001201ab5c000208018e517ed50802a0baa34000c052d44001e05ab0800060b1cec004e080785300c5e08186080240b0b8ad4802208002830066f0819806e46000302e05c000f0509820039207a05c001e08087f7000d00803a02001c002a0804ed1012cd880387dfd68007e08020510cf104800608df40002a080050300e764800c0832b3f0003bc80185bfd2c009a0802441011d308120043ad001f8082ec0003003e0a0012c0814a6d000a08810e11604c00c042371400143cebfc008a0803f0d00175080103205b0002c20ed480006,
  0x7b3620001603b5ec0080c08eac0318accde403ba0326f0003c0800a5703c448803627c48400d607dd0000440800167013ad8801c08039bb006840800e204ecc00520b7180004a526aa4003408001e71a0d2480361a7558001288f50c000208178c9000130804c080003508004c7066fa9003c080153d00906080f008004e13ae30080360b727c00bc08164ad00014c801255e9e8001c080173303c540801e081391500042c80de06fb580008081fa1100158880460c9b4c001803411c00145da07c002a64fa8000d608011a73d4c34837412e7a4023208015290018488194080c7f9000ce0800c080ae8003ac1c1dc008c0801c2700547c801e06d280000a080030500ac74802a044a48001e088eef500003c81560e2f500042533394006e0800199151f70800c0ac738003a12a6d4000208001fd04aec08018,
  0x7db1400420800a750784b080540800821498d988120048b58015208010f305873c812c080037708005b300571d01fc10000f1029cf4802c0801a87007f7c800c2f5d7400180804f49005414805a0800607006920805e08001752982fc8006bc7a6800ae08009ef1a0bec803208051d3000d1880529603b4006008ab0df00003c803c08013bb081f9c81920a6f0800aa08020c30033ac8064506b5c00a808035770242348020081b34f000b24803408018e500f1bc801a085f70000a0811e3d00189c807a7e40d800340901e000e6085cd5b0000ec84ceae6d58005e080028300d4c4812c0803bb9019cec800c08e131700003c80021bdcb800647a4f00002633ee4c003008edeb100003480540fc5540118080166d0f4a04800824584c005a08014bd00aa7880ee080159b002964807e08002a50184e0806cb3ede800202665480010084268b000528812e080eccf0041a480caa1e7e8002c,
  0x800419073bf0806c08014d500f2588008096e08001e083ae8b0004f48022c79008002408000ad080040f0163e1001a080003d057f748024080099b00a9248036080028d0b5b9880060e0c2c00c61619e001607bcd2000b627fe2c029e04b1380030080033d010ba8802613dfa400280630b4001410955c001e080c7730073a8802e04172400900806d7b000cfc814c08002870a2ecc8028080050903bfc48020094004006a08004bd88ea20800e0800fa707d87c803c080a5a90003a4808a08002d70d7ac8801208012471a38b4801e2eac18002e0802c5900123c8006080003b080006d0ce8b100d404f478003003dfb8024c0803f65015a3080ae0800455008fa480be08026350ee158807a5f4f6400d80800ed50097f4818008f1db3000044801c04baec004e080164f008e80801e08018430d668c802008035bf0007ac8070bd378c0078095be0f00000c80780851821000354801a080076d0d7690805e,
  0xb3358008608002410197548006482d8000180807f630005b0800a0ef604005a094938011c2a8fb0005208086e900021c8108509604004e882000002a080074b00248480180806bff021ce48074080635f0026b4804e0a2b0a300000880d20a29bc030c269be402f41a6f2400ac080025905a654801e100000d080006bd578c100261c2bfc0010042c6c004e080092f037098802408001af08001f7020191001a100001f2613dc803069482c005a073f8800d008003133947e88012062ab40006080dc0d000318803c25b960006c0800d2d06c2e8809e061724005808002b30170dc802413c61400060801675000ac880300800427566898803e08072d90022c48018082365700028c80603c82dc007208006bb00767882200800959375a08825e080023b00897c803608008e103aef080540803cf70003a881700950fbb0000288282045a3400f026a15400160800611006dc880e4,
  0x8e188c0006080050b00a1b8803e0803bd7011e9c80248d33f4006608002232fb3b880300a02880070042e2800a80800b1b13ffc880b0026528002801c5d8001a08049e7000dfc800a05a0f0003c0f7008003c080001308000e50c4e010002bd799c026a0800611053e58846008445cd000078806e0800e8700ff148018c05534004008028bb043be4801a09e4ff3000008801c0801c4500a53080382ed200011e080193100a524802c02996c00460800119010620800c04a358003e080d10300019c801c026bec0120230a8400480801073002a6c802a080011b080035b067411007808000d31ab200805c059908005a0b05b400f60802da9000578812408000e301956080b00836455000100800a56918404aa3dc3c8000c08001c9030a80800608172330008ac80aa05c1200082080d3b100065480aa0564c8004e080215f0502cc8036080366d00374080640d3b480030,
  0x800167080020b021b110002080031d080039701d085005a080512502f1f8800c43e560001c080296f004f0881140de24000180a6a7000d8b60160015e08001a30ba28c807c04632c000cb928fc000e1995c800541921d0002e0a25ac0002070f30000a0801de1097dc48084080146f008a6c80de6c9b88006c0800c5f8007c08038489430005e080271900cb948138080016103a0ec80ec03a91c00ac0727bc00ba08002575b6b008038084ebc5000290800a08017cb005f04803201fe38003c0549a000d823a9b001ba080015b3736a480380802c69018854802208009351e169880440800a574d9cc08126080033701c8c481c0080014b31073481a608001370512f88012071aa40010d3ca4c002a080045d032910803e01ced40094081a7010005dc800208002510800355010649002a4811b400220802db5086a3082b8083a31900006082e428a698007e056b6c0004,
  0xe7918004e080105102ed1c800c04a01c001408028070979e48040080b6390005ac80244e72fc000e0813ed300059880962c12fc000c080018d080045d023a65007209a4dd500001080780800ae704b100806c085ab0f00008880583dc548003e0801b4703c40c823a06fe1805e80801a7b1147d880d87eae28007608113ad000174800e08043bd00f400804c08000a701ba38801e101574000c43c7040048019eb4004e08006794c5018800803f2f80018075e0800100806b0f0003a8807a9cb1d400823fb5b0001e64143c0032386350000a1dfa9c001ea05960002c08001fd191258807e080b7ef0002bc802a38b5c80052342d8c001e08007e10026b88030027738003c0800971bca9c080b60800e8f00236c801c0c95c4002a08003970ecd7880780808e150002b8813208703c012e15e4c8038a080ab73007ed48040080035f5e5d8c808a,
  0xbafd4000a0800377a9e510800c0800d810967f8800e0800b5d01d594803678f0b0000436f888003e128864005a080b4130004b880782d1258002e080009d080031d025b85012e4b87b0066608006c509865c808e057d68000608071e1009e64800208abd800044378500042082895d0006cc8062080c9af00041880c00800125080033d05edf9006408000e302f7608134037198001008009ad92b428805a088097500002480080801511014edc80060a5b0eb000008808208035e7001d64801805b8b4001e0800727533bc88014080102b094df080280807d33007920801a08b214001808111e900029c804c0be47c006e603c98008808004eb08005bf00325902180313a8004635e92c06300b8be4003004f50c001208000c1080091d017959001e080005910e38480020800e1700243880061ff084001e068d50004009675000060800305005dcc802c0803df30453dc80580803a31000c6c8072,
  0x81a4590003c481420800bb7081dc88036100004708000650334a500de08000c11bdf5080080b03c00016080346900083480300800517007d1c802009ae340022080107901be10801a08003e508005cb004e350046b63cd004ce02b3a400680801421007fc4801c52427400480800209090dec8032080ac150052e8800a08016bd2d0324800e081e3350002188048352e38008a3cdf7c02f808001a3070c5c80660802309001f68806804574800120809497005ca480062eec28007e089e8bb00002c80600810a4b00328c804e039410000c08038b7008548806c49af00000c0806c5f00b2e8803408006414f878080120803055002364800e081cfe50019c080220800d1f00168c801e285e4000d408000f100f848848a080003d08005d50503f5001e0f94680048080c3e3007c9880146e02f0001c0848817000378801e08cf1c003e5d4ae000100800c25028500803608013eb0012e4802cc9fd34000c0283340030,
  0x11ee84004e080035f02a8b880320881a4f00010c82a00801e7103a15480ea080341300229080360adc2c00a808005ad01ddbc80ca05ce80005a5acbdc00420800067822498805402aba00024512d78002a0823edb0004ec8012080370101c320801408020b9001f28801ed4e4540054080083fc34ea4812006b134015408009c708c8d480546cfa74005008015bb23f18c81cc6b4564021c0bc2a4003808f11510000148028080cca300722480080809fe500020c800a6617d000980813c75000140800c1b4858001c0800e3509dad0801208002a101751480541447ec007a088c300046080022d8744dc802c0357c4002aae43b8017e08388370002048182833ab8040209702d300001c80ee08022bd00685880560800a6f00253c802e08bf02300003080180d4a6000023312c400dcb88d14003e08004eb01eae8804e0800281119cfc802805c2740020,
  0x8028d50c0058801c0d22a0009604a4e4005a0a0d400032080ae2b00b8ac813802455400ae080fccd002570806a08000e3691be480c206ada8000408003fb03a6508042711cfc00120801ca3003468806e02abb4001c08018ad1131cc800e080033d8037388022080164520a2f480a4d83db4000a080133700385880200f9988007c08000590e1c008186028b3c01444e723c009e082c7e3000050802a0802f090005e480242729e40022080069d004410802a02d5f400c6037530023a469ee4002a156c780038082d4af0006b88034080af7f0095d08020080792b006410804008005b300d05080a405f5b800121212a400660315e80028068d780008080244d0130d8800408008bf001a10802c080141b0553b8800c081b00002a080051501fda48088145f2c00ae08012d101d1c0805c13fb5800be09a71c0272080337306da388022,
  0x5e91d4005a080cec90001d0803c01b248000a2d467400240801a170188c4801a086be99000028808e069ad401e8080a9bb00175c802a078ad801ea08edd6d00006c83a4050a9400a60800f310d9f80802a080465d01ed1480028ec7c8001cc134100104afd7e800580432d8001e0800805625e6c805a0805bf10099488030273ca8006009b9e8002408135610005a080200802a970733a0800604ff0c006a4aa0c0001a08bfc4007229487800180809af7000298800408011ab009450808a035ebc0008080013700e8fc810605ab4001a608019ed10f5c480d0080057700c2c480860810c4f005498801208412f10000c48012080063d437600800a2b8c0c003009ce2cf00000c8018081e6910001d48008096f429000014805e0801693000b7080380800443254fe081ce0802d1d006f148280dc9df40042100000d080015b4b270100020b44c400900800d6986a6748042,
  0x31f670008808007c9006cc080480802417000930800203c724005e2057d0006608000e308003a902097d0008080026b0069748040329514004206525000ba08059f30024e481aa08015651cb3a8831483b9a000b408019b500f3b88234080a6c10001d0801208c3097000064802a08004a300c1788012393f8c00489466c4001007701c00180214ec00620895b3d00005080b80800cb300cae080380410f0003ca24e28008208000f108003b903807d004e08df4800720450fc002aa531e0001202859c005a0819213001488805c01fc10029e2ca9e400621327900490051db000720800a8b0368dc80300800da304fc5c801e080032b1fac1080440800c950129f8805408000a71a80008028080022d226710800804afe0003008000478526408016366aa4003e0cc6b8005808b93170000188006248acc001e08016691585e0802008005934885a0813e,
  0xa66440206080079f05d5e0801e085b37500007480360808143016c1882100800419af12e8804603a41c005a08008cb0019c8801408ac8ad0000508018080003d080007f12fe010046575d9c015862d28c01c20808f9900a5408028080240b001b90803815c080004208002f508003fd01c355005a091ff1b00002880040800a390f3b40804e033d2c003c69ad1c00d80ceed4003222272800b808006a300a5d8838008007610060c880cc2114b0003a0e327400540a347c001208026dd026e50800c27004800265690cc00840801c091f451c801c2749740060840624001a47cca800280ca54800308b4da800240800101080012506b4c1001e0803c9706528c809c083482f0002c4803210fc2802d001b9c8009c084d1b50000508096081bddf0000dc8004080199301de2c805a0da658007e0da55c007808000c7080030101755d003208003f1c2c06880a003c43800a4,
  0x92cb400601000067626c6c8010080332f02fff4808662e510001689a06c001e08016d9094db8806e0a369c0070d2b22c003c0fff2400020981b0002408008ad01010880b2947574003e0801d530044488004080136d0015c08006080028d00cf6c802a080ed1f000de0801a2f2bd4001808c6bc00580ec4b4001e086970003609f3cc000808001070331c48232080385f03e5b0812613b66c01fe08001b7031608800c100001f1a7570804e01f43401bc03036c008ac091080008523768000c1b0f800054037f48004c080749b0003c08078084dcbd0002d0822e08032750981cc803c08000e308003ad05edf500200804ed70019dc805a080006d080020b2f5dc90036088c4a300001c801c06b514002a08001a5435a50800e080c15b00016c800c08003d10e978c804e080107924adc0802e0800655063cb4800e08002ab017dc8805404b760002a0803127001ba481f0,
  0x8011450116d080441c9c1800523629c4000e2d41480010080610f011778801a080238300a8ac8016130e18000208060bf000b8c8004080014b080015b00d17d003603a7d0008a080023b69a4c480300d6f8c001e3b74e0004a08030fb02e244806401c554004807d28c001a68eac0009a09e2ec005a080384700f408813468c8f0026ac45f0400a2080062b002c6882fac86e24017a0806817006ad0800a5d5f640042a5ebf800020800061080021d15200d001265e03000282ba0a000480801c2d002850806c75aa88004262dda400241377fc000c0800425003f6c801e4ecf4800ce5feb74000a08d04800180856a430000488008080ddab000e388022097d7c00627e1a600076080014b01f194802c080139301b25480721fe83801061546a400840d7f4c02c6080151f020b7880c60398b40408,
  0x80366d0093d4802e0801a51001680803e0801e131042f4804201e38000100800049080017b852ae1003608013ff006c6c800e0800ceb077d28803c418ba0001e0800a974dc15c80600830b1700007c80e808181b1000654802a081ed0f0000c080f208000c1096c7c80120801b9100090880300b0f18021c038c20047847dff000120800a310065ac803e3f39d000249f6938005e0800347057b6480360802ba50091e0803208001b103c64480540804453001f94800c19f16c0036080094900e2d0805e0801b3b04a1e480080802ac5000f1480046234e401140800463029f7c804a0800f4357b0808018044ad00040042b10001208003df33b184803eab7310018408000fb54c1088110968ee80012275bb40048d89ecc026a08008215c4680819c0802a2500ed4882ae0801517001fdc8052080074b0ce74880120800b2d00bdfc802c0800de70951ac804e0800a49003a70801c09e62800f608029870b1b94801e,
  0x80004f080019905cd1900141065e0000a3c4464000c0802b3d001944802c08007c301b35c8066146630000a7d157c00660800d2100603080260800a5727b38480640800049098ea4800808016af012ca480700801a110a305c80e408001f3080078b00ce4d002a02cf10004e0800647080077900329500020807c930005f0803c081b4d5000398800c080089b00826080480805f990002b080fa6df194054e08000c7045c80801208013430146548048059b24003408000df015c9c80b00806b57001874802a0807efb001190802e0800089080009502b6a5007a08005c91e1ae080ae1de54400543a51f4000a0801a050a213880560800a2100eec4805808016f9000f0c80028ab1e8000405b1a0001e08b2c1b000024800ca23834006c08011d10d00ec82460800b290244c8811a08000c71dbcec8026080074f0089a8809008001eb00d6e8805e59e7f40246402cc0004a33db5c007208009f712a6588016119d24009e081878d0024a08042,
  0x8057ef009ad4803e3c6670000a56bc44002408006411ce594804a08c79e5000040802208e0a40006080123700927080440800277072098809c0803bc300b6b08018080099b00650080e8037cb0004a142bf40016035070000c0800565737dd8802a080337f0009e48038080017f0141f48016083f6bb0004688084080ed95001320818cbf362803d808117050031f8809c0800aab053ca0816a080199901bcac80120800d0f0021e8805a025ef40022080010f080026907557100800878c79000070800a080899b01137c803c1e603c00261f3948000408076df00fab080e00fc5b000827effe4001a08002e7011228804008001a30a06c8808c0813019000800809008130690000e0800632e03c000c6b231c000a0e8c38003c08001b10b9190801813da00006c0d0c08013801f0c802900801b410b943880580801c4511c2f880020800c891224ec80ee0819d87000a08815e0805b87000e2c8202,
  0x80018d13c29880d208005770a067c803c080f0a3005b7c800c292c9c001008000df3ac2cc800208023dd009dd0803055b1f0002a0903b970000148036080023b02b37080046d1178003844e83800720805ea50012048004083353900006c8024080195102129480020389000012080152b00c53c84f208003d7019e2883ac08022630374a0805a665dfc004e9049b00050846f50006a083972b000234805408037a900273c80260221c8000c0801acf001bb080820819171000bac801a08016a90025d880060b0d7c005e02a27000780801ebb010320801e0ca0ec006608001b708001df02e5190066089298f0000cc80320800067080011b0768c90060080b8c10067a880220801517000b94806210dce0001e01ae3c01680800313679274862a080811d0086808016495b4c00d24c21b0000808108f500196080100805db9002e8080e003e0c000341402f8000805252800c0023de8008e,
  0x8004a300fdd4800c0828ebb0000848020032494004c0f344401ac02234c00a20800481ba05e0848c08008410153e8808a1310a4034e08039ef0011c88028063288002a081aba90008ac8032410ff0006436f9480002190f94003493e4fc004a08095cf0001d8803650c99c004634e7b000206f0650003a08198eb0017dc800c6c3c240008b89c54001c0324240044dd04ec0004080359b00708c803c03914400060800101058308803c08163c9000150800c080009d4ec16880620e87d4007208003731183f0800a08019db012ef4806c080085f3b0d6c81f85ecbfc01aa0801655161ac083d2360684031809ee440026268460001099f00000548040480018080025110e7c880084e69e80018034b68001808005930951988004021e70001a28703c000c080062b03baec800c0859f5700004c8012,
  0x8061f1000558801e08028810eea048008080035b211624802408018fd000e54801e03170800480803a1f01e4d8802808034bb02e7e8805c08014990061c0802a0800b1b00259c80220987ff3000018800e078d5400164a7d20001e2ad4ac00061af65800180800b8d6ada7880062174c40020066d6c002a080760f005ae880180800c255f9468800c0235000048080180700ba10801c023208005008165130006b8806408003fd95ea708068080093501a000809c0201e800a0080152b00886886d40800fa10036e08202082a155000aec80061999b00032084e4910000ac805a0816d330013b8800a08047ed000984803825a284006053ffd4002a08001a30a88608030030d40003a0804091007eb4803803860c000a08086d700d9c8803210000491dcfd480180801e2501d30c802201fc50009c48c8e80020073e38000c080069d005b60801c03c258001211214c000c,
  0x5f40c00ec08003734a0f848150046c0400240a94d4001805b984000a8852d0000808000bf080016f1e0161007008005ab00d3808036080016104215c800c0800c770a1b4480360800df3005c70802403211800122a4d340048d383e401c208182b10006908018080029306e9a083bc080094d14be2880fa0805ae5000a8c818e0800af10047988136080166d02fba480ec3c495400dc0800b8902fd84801a0b1b98001e0802e9700094c8058080052900c0fc80142486bc00060280580004ca4d0000920801837000cc480b4061fdc003a264600002a0800c8301bf0c8032080b1d3003ff8802e507594007a8809b800a001f698015c08003295f6400805a0800d8503e814805c2879ec001e08075d100035881781c04b806740800f4700fc80801e153a24000436f924006008001bb080026b02d385002c08120790003dc801809dccc00360800427013a088070,
  0x800685712c4482c6060a90000408000c108001252500690050021ba8001c08002a502163080300492f0000c10e318000608068170071f4807205302800740800d13151a00807c080021d02f9e8802a08017b90173c4804208001a501d01080d404cac80124080a8290002408006080015d0a512c80020307300010099c90003608005171f4b1480b0085215f00019c8006258ff8004008001370d1b08803c080071f01b0c0804a117464008a494828028e0806ef300032c84ec06ff740010a6719c000c7a013c0026083ea000045ac7c80014afb550001c08001f70076f8800608002cf05400c80325ad268000a080116901760480540e405400620812e1b0002a8801e229ebc001c1792a400020800fd3001e50800a01d13c00b4d0e0e4001208ce0030000308018080004f219780805a08009552e824c8096d258e0006008056ad0002a08036,
  0x3e560802de272ce4025e0810f0d000e30818015d450008821000001ee08796ab0000f48004a30464005a03b2c8003c0800dd50d00b0804e08065930007bc801206c870000e08119cb001244801208c2b8b00005080280800c5b0f6720809077a780000e06109c000c0800aa90c57748084038e0c005a01a290001e081f0370005848070082ca1d000c0c805408025930157bc801a0904a80178080078d00c82881a608040a900082c813c0863c3700008482d208002f5020bc080e8b02350003e01ae94000607541801540468c0003ccb11c8000808012472b69188052825ec40032081272100037080169e1b040024072c3c000e08003c7080041b00b621003cd5129800ac56e5900152081075d00249481a4080062308cbfc808808057470018e4805c08000830800407027ed5003c77476400180800a6300e234805802078400a810000110800097d63ddd421c,
  0x81023d0006cc804e2da63800240800c77186f90800608002a1021e9481160801d9516931880060802777001174802408014bd012fac80120800a4900922080360881b51000044801e850118001c080000d080028320d00140bc05ef1800904f3808006c0808b21007990804e08004ff00b884814408d081100002c80280254340012093cd80026081500d00032c800a088eaa70000d8802c06c8c0001c02668800c825e6f8013e08001f308002e3013bad04840808e8d00161480d2095910003608023330161948038033d6c00464ba038006023890800020801cb5009ae480760804e8b002c888030080035b080042d011899002c08003b9003f8080280800137027c308066080033b3f22ec803c0800b290218348024080188f001e3c8050111214001e080b465000a78801e1746ac0046080015d04ce00800e08001f702a884809c080993d0013c48004080cd090039b4800608013430668288020080fe0500033880760801505001a048072,
  0x3a744017808b85405000340b4000a080159b0ebad0805a08001cd0090e48014029084000c08015432967748012080009d080011b023ea900100805fcf0169f8801820f1a8001a87859c00880b796c005c0801241014804804602ba40000c2d3d0800ba04581c001808381400620800d8d00ea4080fa080559700080480e608638bd0001008048028ed0006c081039f000188802a023f6c0042124e40005408009f7008e7880042c64f0001e080108507635c8054080048b04ef3c8684080006d080011903d465000e080222b076328801c34293000021442b400221e97f800480800a1f1f07e880c208116b900019c80466040f8002c0800337005c5080460802a25007efc800c058d7c005c080079d010934802a10756000300802da9000e80803a080089f16dc1c8020081ab4f00013c802a0800515002de88018bfa7a8000c1000049d4657082500800b7b006ed0840e,
  0x80a60d000bf080760800097080062b03f11500320780400142080039700ec4c801a081d185000848800c08006fb02c1b08034082255f0001088146083467b00008c808a55d338021403e1c0002a080cd5b00072c801a0a8203700000880160f8b7400183baa8c003802236c0052080155f00e95880f001ee28004208151e50003b4809c16d30402d686cb8000b608023d503ce5c801008033ad0008648032080061f013a30802e025e84004a080100f22f820807e08007cd077f6c802e0800f4f388f38803027c948002cd18e100010bc349000200800199319f70801e080008908000a308465d005e0801d090a6c08804e0da33400080a837c00ea9871a8001e0b0d14001204fc58011e080045d0c4adc8002080003d066328803a08672401b008000bf090e3480c206214000042e6cc8007408004cf01925080181abd60000a080b1730001bc8014081ed150002a48018,
  0x800373014128801e0801bbf00115c8028be2a2c004e08011d73b2770804808075b900cae0804208023450717fc800e731600000a3dbb1c003c080274d001344801a0739c0003408003cb009fd880a80ba3780048080002b08002ab08a229005c08016bd006d40801c0815fa70007f8832408012fd03aec0827c08026ad006b5880320802543085fac80660801a690248988070080762d000a688008053c980016a48a04003265c288004c84828000080815e39000950801e08005cb231fd48070080006d080017f04c98d016808000a70632f4800e0800905064dc880240838f4d0000a08040a64ca0000808080bd0076308078080010f08002ab00e621002a664c6c0006209540005808002830106b0804a449614000aa126f8009201e5cc00f608083290001e8805e08001a30800427010ecd001408007d30687ac808406a70c002a292168011e080122300320481100ab20c00780800223a6389480dc080011b08b7f480c2,
  0x8003f5b7201c802a675f60002c308b88002a2b599401ce083a8530001d880486def58028e08039950087ac8046092b2000cc31b0a8001e080b66f00264c808408007550f497480180803533000a2c800c080082301e1a4800c5b203c0006080eec10023b8805008000477532c8801008205bd0000a8800e0801609161774800c275984003c97304c009602774000580356d001500808995005f1081c20a365c004e08003350cfb10800802d140004e2aa49c0096083c6550000f880ca0802737014a3c8044055da400ae0801aff00158080340803463001a28802416dcd000323bee1c003408000ef0219cc80023ae70004321752ec00d20829e15000d78800c01a360003c0803f0d0263688084080080f6c2f60805808000e302c3d080307b69f0002a1e3da4000c168f54005a04e4b0005c060a5801180aa80800f8,
  0x4d19c4004207418000be080cc190077c4800245ad00009c080102b0702f88060764638031c0ef1f0003c08000b5016f08800c3fc0c0002a080205f016f74801201a7d80020080069d1f4b28804c08000c108000df01d5b1002601c30c009a0779d0001e080b56700039c80fc04f04400620c12b8012a03e90401d432ac540066080001108001f333e911000e0805c51001bac803004dda4000601f3e80066080dae9005104817e08000b501f9e080068c226c001a0800fd10ba020808205a4bc00e0030a6c000a08020c3042df8816e0a686c01260895749000060811c3b64b80012989f2c0012041660000a0808491002f04813812788400c01853ac0074685afc016208067ab000a1082760aa4a4005208265af0000608008200b3000160802da90006e480a84c35fc006c0800f3110aff4800e080092b007d608076,
  0x801e95001bd4804844a4e40004540b4c00120803c170004f8800c080293f00201080440200380046080051b0282fc807808010fd003294801e030450000208000590ee83480585c237400aa08001eb01a7c8817285349400600279e40066237dc8008c08000d3439b8081ae080230b00fbf483d8081ebe900135c80aa080059510b1a0806cdcaee800a2044dec002208000df080065b028d41006008009a30252008006080005305229c80804ca68400101f1f04003809a962f000014800ab01990004408001a3195388805e66cc240002084ff4300012880d80d842801a208006cd0023ac805406d5cc010a080ad450009f881ba4a0f4c012c1912d400440801e2b00576482ca080089f20ccf0807021c57000d2d53744001a08001cf0fba68806608099ad0004e480ba5ff9f80004069390000637613400360803acd0004988038684e980042,
  0x80eedf002a20803c07da88003431ee40004a50aa1c00361b37c000120800f593f6bb480040801ec510a9ac8024035a0c00c61e2dc0000e0800f0d001424800a085a4bb0000308092080163900115c804008031a90182c480840806265013644843e0e3e6800f00800089a296a882ac08003b300cab080d8080004f0800509043f81000c08046d50024d8803208b55c001e5ac2a8003c080024b0462b08058080a6730014a0800e08011ef000df480ea8ad730000c080065b00264880120804c0f008074800a080028d00612080020bc32c0004169dac0044082c64d0000948024055c8400240dace4004601b4b0001a25a56c00525373d8003802543800fc08006790228d081f881578000c60d5db400700801b910bd4a480cc0b5b3c013a080063d3341d8820878379801ca06bbfc000404bc3c0096080012504701080420801237008c648044,
  0xa72b0002a467afc00020801d8700432880183cd0b8008e0800bb9085f5c8008080091d00eda48022080538702ff88801e02f1b401d4081f2a9000e4c80ea0be3e0019e08055b101f56c8002080064d0558208048080595d010b50802e0517440504080772d00a3bc810204ea980008080019108002230c8fd9002a06cdcc0018081f183000704803001b77c002a08002410f196080420801307005ce48012767248005e04c47c0032117c38000c08004cd0333408024080013901fdd880400800a570110888042080881b00030c8002716050006408005770123d8806208009550217dc8082080b4bf001c20803c292818000c08001c1080020b0087910030080074b00645080e0080049d009c108184037d2802781f7018029a4918940172166020007a0800d130019f480600d30ac001634a1c000c209d664002e101b20001414d278000408002830072f08008,
  0x41e65c0006080429d01a6d0805a0800419032fdc80b609fc7000640811ecd000af8807a08281d50001dc836a0801025012f00800c132d38000e06ec9c000a08005c91cb01881a00801fe713deb880480800935052858801098fda803b00804c7900b0488012025094004e080013908001cd04cad90006106aec005808227cf00078c800c096c4dd00002480060805bfd003b8880720800dd53f57fc80128b5fc000080800a970248b08072080102b00496c800408095e90041c48042080193117db40801808ea889000030803208051f700b8dc800608002230800851009be102e0080151726f8e0807a02bcf40058080009d01b15c800e05ba20021c08052b101509882c41bbd20001608014e3001e9c80240817419001be4806207494800dc0f057000fc021e5800260803455001174802e080041901a670800e0802dc50019fc801804a65c0046cd9c38004208198bf0006fc80cc0a427400aa0859e73000298801c,
  0xcbb3801da5dff6c005402db34000e08000b3033e90801c08015112019a880440823cb100007080600800edb13ae108060250c1001a408094010079b88294c4bda000e8aa65500078035fa002b80801ef70009f080020800d55039fbc80120804bbf002ac88016080beb500074480780224ac004808038d70005f4808c02660c002e080160f05da08803808015bb03d178803c08058a900cb0080461fac4c007e08005e77d9f88804414f3f00028084fbd90003608074080010d21bea880900532e8001e0805f0901457c8034082c8730000b48170080b0c01ea0291c000ec06197801840801f5100d9e0839e080018d023ffc802e080038b08d1688008398a6800520a644c0032533ed0002410000118c7968800408002bd03a620801808008530686d0802c08018e50a4dc88010080f8800140823585000a708034097158000e08005d5009914801808007ed25b13c8010,
  0x8003f507b504800e04bf98001c0806989003480803658d19c0030079b54003208003012f62108060083c9730000b0804861f30003104819e0007203ba8400de1386c002e8080001f08006490eb831013e080201b03bf6480fc6d845c00380800dd55ffb04800408004ffc8c334801a0bcb10004e080cd93000734803608056ad021d588024027a000004080006b0a7658807408019990ce89080060addec004c4ce6cc005a0809221002b98805c080460300490080841dfbd8022c665760005c086b55700018881b00804b85004bf880065c2a7401c008016d30aab8c8032086190100014880701811b8003e084c7ff00013c80769990300050080230908c9b08022080453101c38c80540737dc002a080427d00e3d081f8080007102208080c208000b54dcef4807048f24c004a6df4f8000a0800713003fe4805a1f9bc0001a080009548ea7c805a0935c3d0000288028,
  0x8016cf0f0b40801e08000e302e28480307f554c017c34983400ca0888c55000078830242154400220929100050082842f0000708036080271700e8b48060080ca7f005404814a69d6f0007e375b5402e2080b281000cb0803607253c00100800191091a048006037ae80018ad2f080086080095500482c80120804297021f988004cc6cf000360800dfd7caacc800c08348710004ec803c06ed0c0018080015d01f85480800802bf3059ec4806a08015cd022d10853627d16c00100bff4c007208027a7055ec0800c221c28004e08018f5001bfc805604bce000060966d4003a073da00026080586f0131148202080181d004d1080121174a4003808000fb01b3c4812608f73fd000010804e0806073000a3c80ccd6f28c008823373c0018554c1c00f00800c61160dc4808caf04540040080d7d1000edc80320801b83003fe0803408001df0159788012,
  0x27710009c042f380004a0fad0000808005d5002800805a3a120401062279400276080109d0a0d7c82be2eee58006e71e07c00b4045e6c004009d4c400322e2790002288a10c003e1352b0000408006a30204d8801a0800e5700d75c801232f2f000de055de40040025f2c000eb73038003c08005090e4ec0803002de6000220814f570000e48012031a28002a6122ac001a70bbb00058b9754000c208058d3031f1c806008002a15c704480180c481e10000048012081ad8036008024bb00180880040d76a000ce083fa2b0002d481900801da50474fc806002fcc40002d01960003a0801181303fcc80264cea6001ea08049ab00438c803c08007b50039248006081ef25000318802c0800a67005b70807208004eb59d1dc8082080201103b3888044077b00002808000e90800115011671004a17ba6c002e,
  0x8086c3000c6c801eab6af800025ff3540006158eb8004208193f100030480540805411000494813808091f10001cc836005928401507e4e7401620807eeb00029881da4a01c4005a96d330001e0354f40016081d365000438803008000a30285d8802c0800043078650800a0844ec006c0800d21003804803608044510110b880180800089c46fc880200650680046080219501e384806c0800d1f0f6b04801e08011e7011cb8800c0800b51003b10802ad599b400060814a2b000570800c050e38005408033ad0014d0802408016e504a448801e080411503f444805407cdf40036578e68003c886500001e08007eb76ef9c80d203f120013ab3be8c001e080465d0048708094080a175005a7880ae081160300018c8338245dbc006a5494c8001808046d30005e8802c080083f031760800a0800251254a9c803280972800240314600106081c3c90010a48002,
  0x804a81000e2480160804c610004e0800c080250101b34880120801087009e4c8014056ce4000c03c38c00400c249c000e07f9880030098558001c08047e1005e50802c080050300c77880e401f6d000284ac040001e080019102baac808a08423ad00015080925e005400c40a72ec017a022ad002b20811213003b1c846208008590eb75880027075cc000c63fd84002e034cb0003205637400220291d80032082317f000094803c080a4ef00067480065014a0002808015411ea7d080261194ac003622f298004608003cb062a2480021356f8003c0939685000010803008182ed000470804c080051b007f68800208086d1000ba480ca080074bc7c0808014082da7b000058801c2f7ba0001e092417100003c808001ba04002a08005e7005ff0802a080ab010010648028083ce5d0000cc80080d0e9400a814dfec00d60801f75015420804e,
  0x38931c003e081bb59001b1080180820c7d0002c0810e37316c00600282c401f2573e0000240808c39000cc880060800ce30186c4801c63f66c001e08000d301d9288002614654001208ed331000010801c080040922dd78803c08047710018608072080276b04eb7c80060800503008f708026081576d00028480480d7f3c0028080293f00120c80140801c551286bc8028080047f0bb1ac80849f16d4004e036fd803fc08002a103921081bc08398cb0003d8804e0801fb50027848024511584000e080044f4d2028805a0cebc4000a01a4900024080da8000204edcc001204d980001e081f7bf001204802a080149904187080703baa5003a8166140005c184d680012080013d013c34801eba7628003c083cfe9000170801655896c000e080179b2757e880a008000ad05d6a880a425bbe0001e15535c024606e0c80112080259f00a6ec8074,
  0x802c87000c848012080195b002e6880b60469e400100802527012a8c8014dae624001608001d3034e18808a08f18400f2080002b26a3e081421c0a6401287d39540034082ac190005dc800eb60158005809ba56b000018800c08000ad080047f014ac10014079bb80058080048b010ed880aa2d22840006080119b456688807c5bcb3000120790a4005c080268f0056bc803a0837c0002c8435f8015a0819f7f0001a4813a0804f7b007640812007f18001ce0800eb901c9f4800405b38c016e080746b0003008008085850009603a92401b40d68b4001408034690352e4800a04b4e0006e080f48b0002fc8004099191700000c805c08004d5083474804608005db0147d880ba08000e501e3fc8066081737d0010c88006b6ff34005c080068302353c8018080432501e6d4808202f040006008001513dd10081ec1328b80060dcb5e8022a1c673c0154,
  0x80064d027150805408193030016388032cbfd940010080094903a584801e0802f270027d8800c0802cb7002b508012080977f00065480300800251007b3c800608021c1042060806208084c001c080025f016b84803c08018770039e4804e08011c304bb70803c06c79800181f1ce8005a084105d00051c805a230340006608006f100a02c801808039ef0198e4802085253c00480800665553a44801c08005db00e574805c080cb650026ec80469a21c8006001d05801fa0806695005bb48024ae17bc05c80b3394000c0800f5b035574803008aad40008063ebc00420800d3d0012e080186643f0000a03e7e400960804337007c50800c48712800080c5d980054080220f003c20804e080022301a57c80520746a00030080045500618080860800bc300153480100801ead034044803e08003f100e7e8809c07942002640810b2f0002a88070b82408007e02e2b40090,
  0x8005571a23f4801c068244003c0800be902769c8060082a84d00005480143b18b4000414b3bc0078080cb35003f9c80d802c19c002408003370ae7a48036535da000080939ca900001080820802abb0bf9ac801e08149b10027f0805c1caf080018080033d0bd548800404746000140823a470000e8802e08041bd003d8c808c02fc84002a08027370644b08106a31f0403f24709c001de0801b4f01eb0481d60800853002cd88076070fd40014021cac004808ab12d00008c8058ac56cc000208000e301bd0080040491e8001e02bd1c000e080010f011a20800408032b701372880740a22a51000010800c08000f1013178802208096cb00dcbc80900800ae75750dc8014c399dc002808031ed017f4c80b008004cfd2ef54809cbbafe400ea0401b0027015367000404884f0010a08059e3002a4c8078d3786c028e08040db00197082400805a95006a108070,
  0x8003fb033edc8008080095f00394c805e08001c1034c988092d1297c00dc0200f400500400b400220803c89000768800c374160006c861a98004e0ac74c00180b6b2c001a040df80070080346d03d128803e067c7c00464c1be001160805d13001d54807008045f7033ec480cec115d80070080357d04df88821224f7cc024c08018f5002134805a0805afd0241a8800a080234500189c804832037c002a3d7df000964f8e1c0062080446f027f4081b07834a000780800167031c10807201f724002a080abfb0014788028081bf37000ac88032031c54003a03d9b0004a05194c001c9f801c004808033b90006b480240a90bc0114080075100d71c805a080036d0bae108056080ecbf000884809a88fe30006c12f8e80006313c8c00181270d400321398880006027d7c045c065adc0150,
  0x800c2f2221e0814a09a1f5f00000c81b828d614006006e9ec005808030fb00b9c480324469c800280800c89008238800682e53400305d72b400d80800f4d01f47c806e080035901880080a00800823001d40800c080006108000b30bbe19001408000b5016a80804608003d70800869004efd00140816fc70000dc80542e2f6401f2080327b009a4081960800f9513479c822a0813f610003408010084ed67000060805c19e53800280800071080092501fab9000c6913800042080eb6f00060c802a0800511058ea880261f06dc00cc1f7b340058080d9430015548026cc281800420803d21030bcc80880e775c00de0b0a7800920802803001a3c80c00800c41002ef480d6833d4800c8080047f01e838804e2f9444006a08001e701f6c880d2083f0a300006c8746080609d00089880160801bf7009504801423efcc002808054410009b4802001f73c00187afda40016080063d0219a880140801fd30499d08046,
  0x80d20d0041588018080f74300049883841989c00300059c40000c8dc1f8005a4bb904002408004270c4efc8014023684000a08008050184508020080b4490016d0805aa2dce4006408013670e667c800e1307c8009602b414001e1ae6f0003008001c9080028d02311100340837df50004988062081f7d50009f4803008043c702e00480220804bbf002100800e0812a370004e480b4279d9c00060c7ff000182107c0006a0801c8101a544800e2a667000180800607522b6080640801327000f48810a0806dc1005e3481c2083f29300044080bed4c3c4008c08095810041bc81c20747c801080286d80288080001f0844b880ae058514002e162c900084080092f316098806207d974005e08a2b80036cb9e440060080010702a8f48080084a34002a0968a800041e9b40005416b528007e08002a100555c80420800c5f1c4088803c,
  0xa08d801dc08001cf00cc40805808023f9007290801e08007ed08817c80920800d8100745080840952ab5000028805208001f700e21480446ac35400160800a81b904f080120804f7b02ef2c804a0579f8004c08004270f1680803c080003508af488090049f3800180277c8003804e6580006080059903e6fc801e03980000340802bf9023a48801a2eb2bc016208000ef01c0a0800c0800a1f8267a8871808023dd0039a880260801d9908797c8024080a39700127c80060800373007a08803408006fd004950802a03f47400ba021228002a08153b9001f8c8020080280d001b7c803007cb740028080049d1e2c64801a08016f90025108054794b88003a0291e4000c01b924010a08282190001e8802a05f26c0064080040f038b4480182d516c00067fbb10004808003fd09bd6080260800b290061e48054080009d1d873c81fc01e5ac0006080e837000468801e03642c005a,
  0x99e19d0000208024082ed050004e8800a12a884001e0802335026298805604555c00428152b80504085932d00017080cc086ea80046083cc2500006c800c0800e9b33efdc800c0800fa101ca6480500837f0300014c800608039dd008950810e01eaac00de080289700f6688052024a4400420802a55054f30807208002574a8824824218c068000c31a89000344d82d8000802ecb8000a0800fd900810c801250cee00018080166f11bd10807e0bde34000c0800059080009d1a535d00d83ae81c000c080224b0337d480c66f2dd80024081565900150081ca08084a900569c8174080153d2145a480b8080025900dbb480907d4864002a1bb0a000140800dc74c5778801c03bac0005603ed4c00240803c6b000404809c087fdfb00008c80ae08115a90021c882441636500290080bf7b0004108040086e43500009080060806191004ac480083688fc00700806c9700918c804e,
  0x80148d000df08036085853b00031c807e0a0298005a1509d4001003ab9c00e6033f6800640802f6f0a4880801208075a10089ac802a084962d000078802c080011908001f707117100823d1b4400442d3ac4008a0804d1b004010809003c430001008313690000f0803008001e7080021d030691019e0800a7b001bb481220800071080015d06aff102282c1b60005a081c45f00025480460800335004e60803008002f5005700806c0809aeb0003488014022600002a0ac2dc00460800119013f20810a085549f0000ec806a19db980056362cd4009a25bd0800ce082734300053c803008035e7007d0c80b80800dff0015848008080095f00580c80220a00f8003228217c005808093ef00018c81d4037c440002080100f007d18801c08001a308002b30117610020080380b032c20806c120a480046080007108000df054bdd01f8080051101104c808a0800af311932880380810f5b000248802e08079b7003d5c801a386878000c,
  0x8058d5000d48826ea9184400ec0862eff0001b480e8080094f15345c8156081ad110001c881e00802cef03cfd8813e08000c5019e2480080e7c1c003608016a9036020801e0803c9701ac548016089b6800c60800e1d03d41c804438a1e400221f05600030080252701d70080245d181800020806e750056a481200803ec500158c8036084c91300032880100804a5d0194e880420807183013ee4800e080085f001b988078406af800182f8018001e0806943000fd480e40819d65000e9c81fc08101ab00588c83260eb5e0004601c5e4001e50bcc8011c080035f007060802e152c4c001208000c10622e08044080031d02a87880120735c40024061b14001c08000b308002d70d43c5002a080e1970007e0802c0cf89800540804c150017e0805801a8b0012e080204d04949c80ee08014750044e8805a080028d773cc4808408012290e7a8c81200abb94019e080037700e1c08146080069d40eee48072,
  0x8013450895f080061af2240004073d04005408005950105e4803c04b5040032331898007608021e9009c5480c008010690019bc804808007130c344481ca242248030c080022315aff082be01e464002e0801d8700a578808a08045c701a4548018080729b0020dc8030080033d7be27480080801a7d09f244808e0c7a8800020370cc000c145d2c0004b325fc014008002b3c35e3c800608054410013a8802e080018d0558fc80183f9984000e06daf0000a31d4b4007a0800bfb055b68803a254634002a1000053033ae0806c663588005a063654007e080014b00b058839e08006b94260448118080020b2a8514800c081d9cb00123c800208001b75e86b0803a16d3f4009e08173170000a08058081b761000150805a08024d9000714801408daf6300004c803c08058c1000d94803406723c0002080bb090008508048bd256000581334d0001a15ad14011a,
  0x808f230053548004080023b0181a480500802b6f0069ac808e0ac62002480802f1103ac3083105be93000140800251080044300c189001660a644002a0816bfb0000a880061ed5e4003e080013908001610d1b01001c08aef25000018802c0811a55000a10803408007c96224e88062080289f0011fc8030086caa9000064801e042f68000c08120b3000950805808003f1036060802a0801ff300117c803208010f101b0e880b2026bec002c080074f09ec9c8036083551500010081f80803d7b044150825eccbcd4008408011690020bc801c08017bf0343448036080e9a10013c8804203eb1402900802fd10980fc829a080015d0223308046080019908d39c803c08005cf00e844804e4f0890003608faf01000024800cac59fc001a0800dd51f09788028730488003e026344001203d888007c0f07500006082282f00021c803c02745c00180a1ae400060801ae3014370808007fc3000e8080005915cc008008,
  0x1a32840198a576840120057f7c000a080006d08000a32ab839001a08007db3e17cc8004080970f000414805408001b102424c805008013bb21eeac803a081f83b0001e0804e0245dc00740862b4003c080becf001a84801c0d45a4000619bba0002409745a5000018801a0801b2500148c801c0a47fc012e033b3000f40800ad90081788056234ca4001c08005a7004f2c80061871e8008c08b04ad00002083de080399b00c8748442080044f00e16080265bdfe4002e031518001863025800020c9d6c003a080189b0030f08038080101f187be080100800da3396b40800e14d33400040806f8f01ea5c803c080135d018c0c80143c1b14002e08006a106d7a0801e14b50c00020806cb3000460802204f794003c0801cc9109aac809008000131571dc80eaa512f0015601f43401a4961d1c00089d4884001008214510004bc806e08001cf0105b08006,
  0x94728f00000c809608064430004e080c008078770001e0800808007d30ece308082080040f04ac9480020fdd68001e08002f5034774800a133f08003e2a1bdc001008051a3006a8c800e108dc000b40800dff347f1880e80456d80026c3731c000c080045534a854801c0806b0501a8a4807a0806f2f0036e8808a08005170215e4802a08007f70572f0805a080beb70001fc800608000ad0feab085ee08006b9057eec82c808012c1004344800e08087470046a8802208061cd00b9ac80540a1d540008081b26b001784801e021f70000408004b1003d38800e0800bfb02320c801608006df032dc0803e08000c705509c802e08000e3080016f0358c9008410e96000c808054eb006c708094176ec8000e08010850d66fc801c08019450907a480122634900038c2f840004c0806b110115f8803c03c4b00258080003550370081e8080012508001610688f100540841651000278804808003cb08006410054e90082083363b00009c80860801b9d0014f88126,
  0x8019cf00550c804c185dcc003808000b506a0c4812a0804ea1001cf880120a4ed4001201ef90008608007cd0035cc81360801b250015d882d20834a6b00016c800a027e400006080b07b00909c80a2258d50002a08014a1249f54808c080046308a70c81c6080005306181880380442a8010e08042cb009c5c80181c2a34005428c0b40010080108700203480980800283007c4c806c0814e5d00068c8246080386f00eba08034019f9800020814d410037548010080364d00111c801808c390d000024806008017630ddff4803e0803b59001b8880a621cad4013a197408001c0800509040dd0802c08001b700c62880040deab00020bf6350000408001250520c8800e08002230800503010ec5001808b4ab500004c80160802239065a3080a8080029508005ad00c7810012087fa2300012c821e0800a9f76e6a0810c080067f4fbd9880ea08025d90005f4833c221f0400423640f800380bdd780046080042d4392b48018,
  0x21c0e4000c08cdfc0012080664d0005b8803c08034ff0005d0800602793c000834c96c00a008000e90800133017a9d002408cedaf0000848002089eedb00002880703c3858009201cb6400c4080305b0672e4806c0223a4004208036af021360842e7f8a7c02aa08157870000f0804e03ee74019e08002f50070388026082598d00017c80180800a492044ac802808010b1004b0c804e3225f00062107ffc001e24b7b000180800c3101e7c0802e08005db0a358480140802597009a4c808a1c331800480bf4c8000408004a3023790805601f07c0048080c037001b74801c07ea2c00f0080044f1bcf9c809808003ad00b7dc851c08f2191000064803608000df02916880540e7940000c08020ef00d6d8803408029bf0c27c0807e082237f0001d4800208225050008c08046080022d007b0c800e02b298002e0801cb50130ec8018080011501b75c80440812dbb000ea4800c0801feb009184806c,
  0x8cdf7b00005c80340800fad0029048048035bbc00081fd2540040025fd400cc3cbd54000203c28000123db07c000a08002e3005b38800e0814cdd00016c801208005c90097b8800a07abd400020924b0001696231c00540801f390740ac80680808f5900102480340844e0f000114800633f5b8000e080021d0c525480060bac70003408017a5005ad8800c0b8b30000e0800ed50174d4801009bf3400067e736800e40548a000f60802197001c4482241a22a4027c082a7f30000ac839408007cd00b13c802c083412700010c81560800f4700453880520807d53002b8c801a08028bd0008508010080bb4b00585080180801fbb107460802c2301880010029d7800021b8974000a08000bf015bd0800c0805a9500031880240511b0002017d31000760801cf9001a34800c0800029080002f75600d001401b2ec000a08023c5000ff0804e08001b121f9cc8078,
  0x647bc00360819b800120800c5f028724801c080184301b42c8084480024001a0800dd500593080220800ae700264c806e9c8ef0006c01a798001c0fabc00014080037108004fd00f1a900042854500038087095700002080040805b2b000f4880380803b39003308803c038f5000640800b2904f0f8802441ce2000141be0a8001008004a3434b0880f0080003d9f247880625d757c0318272af4009091612c01a408c34b100002c8396156d10004808005272ef5a0803613cfb400ac0800abd0022ec800202f408000608007790030dc80045e49dc006608001c1321858801408001e7281170803a3798cc003c0800a494954a48038bbf8ac00040800611022e9c8024202b9c0018081bfd30013448012094e30000e0804393001634807c9ed45c00de08007c3025440827608000bf08001370388ed00200802f83002fcc863c0802e3303d6f480365676d00006,
  0x805ffb0008ac8030081801100114c8002080187f000c08801e080524302669c8064080106901f374804807637400960e1018000808559800826e9ed40020749534004e08639230000288076045714003e0861ceb000050801e03f4e4003a38c4000048040470004808000614f2a208042b1c69c012c7764cc0632080010fa64120804e0803a51000454802445956c0006080375d00ca108040080032b0f30908054080035b6c94f880120807dfb000a148048080010723462480800800427032564800a080017508002ab013ec1002c02436800180800713570e78803c309a4000c00800469062fc080220800463db741c80060800265459b10800c08153d10016c8803c080002f77d6608006021024003608bf8190000188048083b7f500040880c80801525006b9880ea0f921401b00801a9300382c817206801004e0036270000c0800565009768801808010a301e8b880060365c40014,
  0x860f470000b4802008000b3038fd4801247d088001c0800e1d18da408038080217d002c90805ad88234001c8d20f4002408002bd0b4f9c80a408013f30012dc8006080090700b8188024080729b00a70080180989533000010802e6e35ec001a08004d50042408016698a6c009808019c7230f4481800800b2312971c8450080a5c10016dc802e08003fd00c10880d248924c000c080501b000a8c8080b91b2400101eea84005a08cf72500004880240800acf001950803e08006df05464c803c0826d790001e4806608009ad00755080246a1918007031ca580042080281f015b64805a05fd900042022c74002408001070220ec808608029f301947881c208008ef083974810e75a5c8059434e250014a080fe0900055c800a0802a4f002898802a08002e7327054803c082d493000054801808026c90006b48002080c5410003e880289f8f58001e08031db00288c803002dd2c000e4d1220003a,
  0x803e0f001628803c088d0d7000070807617a36c00d8080aba70002348002080006107b2f0801c0a8b28000e02546c0028039edc00080806689003afc8066080642100bc3080240a99095000008800a3980ac00060895e690000d880240e7540004808013bb008550806208009a33320fc8012084107100017880180844f29000458804e14bb4402bc2a3ec400322c1820008e0827deb0000cc802012085c01b4087138900003c804a068e18002408007c94c5e00805807149000c2080d63100335c807e080360700b39081260824de10005548052030d20001e08001f308002f900b305000e126d28003c08001c1015eb080104caeb000f808020690b2f00820404304800220802f6f006ce48042080048b37b1b0803c0812947000c48802a0800d792033ac801808035bd003a1481320800035080010104c771000c35e9f8022808243f70003788036db52740066534f3000bc0a214c1000008826e,
  0x154a400008b65690012c08023c51018d8800c08001a5d8e540800a080072702e26c8026949060006c61a468008208005d1042dec801215b0a000140802a5f01502880a20801c19195eec80220cdef000080802b1302a3208046080388f000bc4801208000df05c2b0803c49054800264b97ac015a08025b1001038823002ce8801c025cc38001a2f4fec00100806745000c9c8042080013d080025f070bc10278095f9000b20800fb3270f9c802008012470ad57c80060827719000220802408000e902d388801c028020004e8040e4002c0291ac000a06ab48000608024d7003c3c80aa08003fb06c778800c0714e00016080d1710001448054080555100054c803c571efc009208035e7013df080180801087001d00808e08072cb001d4c803207468000d69b4da402ee09104c10000188468075e28000208137b90015748058390dec00500802ba903a61c8066,
  0xfcf2000302c0740001808000a702059080360804e4f004634806008285f700055480402022b4003803961400060ca058003c080564b0043d080b80800c8920388083e60829f990000a4800a0490e0000803e1700070080013d08002f500cab101ca08001511911bc8130080193101dfac80780878ddf00015c807e01ea50000208001f308003d702dd65000606dcc000a26b52c400720801d630915f8801208041f3022e0480b21446f000843320b80042036c9c002a0ad9d000780800e6b01eb40804a0801d9f015bec80360801b7f00404080ac08005990b3628800c19e810003e0bbc94007608002dd112b48808c08000e508001510108d100d803d1e00010411d8000180928165000030809808006f70ebfa085fa0803fe9015cd48076080bc330015c080720e5284000c29019c003c080002508000532e89e50006849cc0002a0de114007e146cd0003c10b978009c,
  0x2455c003a0de6d8000604a64c001408ec6c00222be660001e01db5c00120801e0111df00802005f440008a0815aeb00058c813608001a33d374086da0863540180080259d00089c805a082af91000058801e89d964001008040a9000504800e0dae6000460803cbf000b6480ba080008901d3a08038c40e50000a0473c400364d23b000080804f3f00736080464c356c00080800251006eb4801c0800137080026504593d003e08006830046f080040a1d78001219236c001a185db0001608001eb20754c8030081925f001ca48018044ae4006e08028610084b8829e08251db000c3c81c414542c002e08000f102c7188018080088302e638804a38258c0034080166d00fb0480ea0800137047d78834e080061100567c80c65d6f3000020764e400161f1460007404dd38000607234c00100800071080013d05562d005a080022d1027c8805c,
  0x21754000a08004439082508056080202714f4bc80f40a090e100000c80a83b8ddc00d208021970e3aa8800c0801e2500b2b080849cdba80006b04474002c080e837004154804e080bd35006268800c0aa0b00030099e7c9000010806c0800bb9006838800c080d1bd000d40801c08020650740b88014593da000402f50e0004a060df40054b8b394003c73136c000c3c3e5400280672cc0014082e66f00061c800602ef90003614491c00224ee8e0063c11a6d80012080016105abac80b0121904003608019790960b880300800ceb0f03e880280ea2b80032080147100116c801e080017500c41880a809cb557000008801e037174006608006470040108052af593c007a08119a50009c8803a08001f306c03c80060801319412998807e09acc1b00000c801208003d70800593009529005601bc1c002e147450007e1523f40036077b98006e,
  0x1fe6b402b820937c000808003293072048028036864007408ebf400540681c4002a080317f003ec081300206a00240080103d005d608006080008b79f89c8002bed9f000300802ac503c410808e08004cd01ab5c80a8a093bc00360800191009d988042080035900e754802ca8167c002e0800a9919c620801403a048003008000710fb618808e0802fc3030c3c80cc13b8dc001a080017b080025f056771001e0801dd701007c808a180fe0000c08007f7043cd8802a6ef7d4004808015cd004c0c8024169b44012c0929847000014803c5acf44001e0810f03000370820208143230008dc800e0b4c5001fe080187116b074800c26384c004e0b368000460800175068afc8024080152b008a3c803808001eb02c524800a0c32580008080028108002a1007c49003c08007370144a0807008001010f4740824c08050d502008881bc0800b151e24f0802a04f5cc004208025bd0a2288807a,
  0x55c2a00060943a6000a80b4f1000ca0b4204002608aef00006cb501c00220a36e000082a7b50001608000fb0800373083a3d0056080061110314880780b0a98000a02f3c4005a08038cf02c580800618408c001e1d23f8004a08009ad04c84481961719d800f00802033003af88152080dd39001244826a63d8a0009008001fd080044302a4010060b8e340000a080904f009f2480180806bdb008dfc8122080105106627880ae7cfd3c002202d738005a69518400140600ac0048080247f000cc480540894c8d00002c80464c3ba8001a0ba1bf3000004802e06691800b408000df039a80801e15668400a208001617e1500802a0dcaf4001805efd4007808149f30016ec802a082640700007880140802b6d07a030801c0801b2f06b35880a403d2d000ac0804e350120a880140939f97000010802e08ba51700003c805a04a10000c6,
  0x80f2db005e3884a01ff178003c0800eb10693e08058040a70000601f29c0006043518001808336a90001f8801e0800a7f06c15c80b6647e40000a0298ec0090082dfd1000084800e0800ce300583080160801c990f3f84807a112270011e08039bb000f0c8048052224006208000a7080010713994100f008f055700002081e40927d800660800ddb02f064808008c151300005c800c080094d68a74c80060801da50cde88803c08129000c60800443012d8481380801d21061b34841e08025cd00415880320804c1b016f64805808701dd0000e480060922c27000018801e0800f670017648048080015b08001af14c1fd000209ff4bf000008800c21c490004c027c180044532f70002208189dd000d14802448c2c4002408051cb00d4c480e4a096d4015208000ad2c51508078ceb8a000523b475c0074080003506d9648066080b8bd0002a882740293a000fc080080f59b1b880260813363002c5c801e,
  0x8e77ac00ae08001f703a29880ac8bb1e0002a083af810006b4802002168c009408023e3028fec801a0924489000010805211781c00720800e35002b08801e08006fb07a49c803607fc80005c08009eb5c5648807608141af0001bc808c093294f00002c801e081b48000a1c797c004802423400800800aa9007ccc85886cc56c0306068ac800527ddbc4005a3e06700012034704000c0804f8100099c803e0800d217adb9880240801655226c1080220246b4004236f408001808076f10012a88020080683f00e738800611105c000a08002e74e41e8807808002953b4f48804e095cd7300000c801808004c70093fc801a01c94800e807af5801340808f5300059080360805beb000cdc802829321400022a13d0000626f05c000ac1d8b0004e080067901de1480b6030548001c0800b7b1b9150801e0802c230778ec80f008028c108256c81ce,
  0x80159702625c805c0801609000d34800a66e4780008025fd800342386b0003280497c002a0800c7702174880c608027530011e48078080064d21f5d480042fbe5401ee3349a800fc02abc000b20800dfd38652c805414bc14002602f28800160824269000084805008d94400060801f390012b08016080050b20ff948026066d48000408024c5002370801a0800397006c7480780366040036080060d13e380803008014210d4c60806c08104bd00170885460801b2300093480160e349000660800043154aac80060800dd500e9b880180ae828002a08058a900345c801a08000c708005ad037a010048080594b001df081ec08001c905553880580801475001e48800c0800dab019a108018c38be0002c311228000c136810002808035d5051960809007dac0001e08000b30800151019bfd003c080022d902904805a080083300775881320800da30018fc800608008c3002e6880360800067035b5c8014,
  0x1a58540024067d4c001a1dcdb8001c05e860000c0851edb00004880080205e8012001ec5806e26f87b400120802615000690800e01ef94005e08006d904ea6880140818067001bb0803401b648000e083269300020c8024aae40c003603c45800182194a800ac198b10004876c680003c08007d30181f880083c22d8007c08005e7055b0080360c78fc005a0810b550008a080360386c400b609e5ff300000881200801a1700614881de1b3b0400e63898c00036080260b00d8948186031328008a4f9564005808000b59403a48062084d2eb000040801808008db037f908082074a9c00980806c9100023c813e0800d690028608142080097102b86c805a0800eb905f8c88036407454002ca36f6400520801a2d0009c08018046ad00072080011b3430ec801a2ce3580082081db7f000324839c08135f50005c48114,
  0x15de980012106534002e080077350e068807e0800107080012505b55506240800757015594807e08004b10b18e8803c0800c770036f0804208011c3072dd4801808062fb00129c80567120d0007296b81c0022862cf8000644d2dc002408068170034ec80da08007610430c080e208a299d0000e480aa08c0abd000068802abe9b8c0034080017f21ed248020080289f000af4801824dc1c00c005871400481786ac00600a99c4004808020fb00887c807803ec7402ee080019957265083060d31740064080a42300089480181e51b4000e08061c702119080160809e170003b4801208031db003c60800c080955d000948802406ae000068027770001c5bad180024080c037000d50805a02b2cc002408023630008c48006063fd8000e080038f01dc5c802224b8680092080ebfd00089c8046083dfd500013881d00aee9a700000880d6066ffc001e203f10001e,
  0x92dacb00000c800e364b40007e84ff14002808005953a3e848006612e580030080051b55a598809e738ee40016080177b04ba208066301e54001e080041b28c518812c08029c3064740801213d6c4003894925c002e080022d175650806c08007db0fa9c8811617512400b8080095f169c2c803c8052fc001208143270002408032810a7c00280801b6b02a1bc804e0802b3f08bfb080300803bb7004d1081583f37a003c00805e690002e081500856c21000040800c08d828700002880340831ac50000c0802a566cf400360800e7d004800801e08369130004bc8006083d1800720801d8700087c8014080214f00d16c806610a36000ea0640f401d401e05c003408000950800493069445005a08053950013f8800607aae4001e08006a303b100800208000a307343c806c074194005808004fd00afa4802c08022b700073480283b3f4c003c0808dd900705c800608d46650000188020,
  0xa86db900000c804e021a200014d773280030080926b0022a88016082eead000744800c0903fc002a081152d0009c080b0080115f0249a0827408022bd0bf898828a5ec6b400f008011e706ccd4801608000e508001cd053689003004d47800180803f670005e8809c0950fa3000030821e088bf7300006480120802383003df080b82d2640002a38ba040038080108700cc4c8036080540d0002f08090080f58d005350802a0800bcf0039bc802208026350cc438805a31a5a400ce08001a3024068801819f7780118082aaa9000828803c0800a8b05a7b0800608013c300198c80f20800c731cdec0814808002775d6c90810408063b30048f8801e13d42c0016b8f8c00020080302902ed80804c080121f0621d8807a084ea1f00019480064563f8009a080077900627c801e08002b3d28d4880060800f4f03222c80020801b050976a8806643276c02ee080128f03d0c083009374c0000a035bec00500f580c0058,
  0x80009508001510be1b90036658fbc015c1088c4003c08067c100078c814c07c5ac01480b3cdc031208010fd0bf640823008097510002608078513c10001008000710321f0801a0800c6d06ab44800c2f70bc006cce9c6c0016080017b080033704ad01000c0924c1b000018801e02accc00068ad4a0008a08002e70052a4811a01fe7800180800c2f0742f8801a01e514003c0860ff70000dc8048080026521379c801602afc0002c03809800340800295080064700c301001e0800013080044911457d004a08003350145d0807e674a940028080357b0006cc814c080013da4e76c821a08010f30688088008080269b0cc96880480820bcd00011880ca0800ec3001d7c80ce0ab26d3000008814e12afbc03c8ac74d400049f18b4009201ccf0000c8242a800169cb06400360255c0001828ac7000020801e9507c64c801e08000e3080010f013db100a80800869010580804601bf0c003c,
  0x80030501a0c4801a0d9af8001205057c007c03a11c00240800065bd5124803e08030d7065d8880469e0fac006e0802c8102d8c0803416801800603a378801283fa4180280353c28019808000c703cdc881500803e6500b9e8828e9f21b4002a0ee428000e0801e0b0017bc807e039e3000420806ebf01345c804608004d503ab6080140981e800120800fa1030e8c80243a63f40030023c9c002a01d0f80082110f7c00124eb19000800800a6100e8d081bc08163c900014880b408008e92aecf080041e31f8000c022fb0003c0800269048378814a0547a4010e08008a589faa8836808034f1010598801008040210445c8805c0efce0001222da14005e08002930858c08020080a3db009d0080960801ae302b5c4800a080005308000d30bb74100300675600026080024b009de4800c1cc3dc003c0801d7100a1fc802e02383800c0,
  0x800259008b048088118fd400840884d1500012c80b4023c9400c2d3508800a85c309801fc080075712e58081ca030814028608004ff0345608164025e68007c1138e00018029430004a08043e7011204801076cb0c002005abcc004e4d61a0001008000590800071106ec1002608000e9080026900fcad00280800e2f6b427c803e4586c800180c4958003c06c680000610ebe4009c108fec0082080013d4295288086080fff10017cc806408569750002f4808a066cf0006001d2500066080066595b9ec802c01a98400040f5b5c025408013c30e7dac806c08022850013fc80ac0801e6d04089c854e08017230fd73080d250617c004c08007d300426c800c0812eef00021c801409c554003a0803d3f034b008006082431900036c8014080052700383c805453cbb4001e101188005208018490302dc808008079cd002854808e08007c31378388036,
  0x8012b318b26c81241ef36c02a8a2effc01420802a1d0009a8813e16c8b403c609fea00054236178000863b618001808006f16759888004080202700ea3080420801697040e3c800e0800f0d006df0805a084be690001b4801e080020b3273e0800ca048a8003001a1e80036080058f19700c800a3636a8000608203810002c480681fd1f4002e0279f0000e4c351c002e085c58d000138806e080741b000a4c80b408007cd3feb7c80f002e13c028c02b764010408000e32d9b8c819008f295100003c82ee08004190e28d8803205f53c003a0804d290092a080200800c0b033860804e0803f3d047c548004080b0cb005bec8048c74e5c00ae08957d3000030801a0846fc900004c802476456c001c080813100087c801e0800dc9005220801a0803bb7002504800a080850d0001f8806e080005308002f9134c0d007c0800a490051fc804808195a300021c8080093bc6b00001c800c080022308004bd0078150048,
  0x800dd505da5c806e083a1cf0005f08052217e8400123f14e80018033d6800243eb2f0001e080016100b69480fe080819b0006c8801803305800061b0bb4003602e2100042080099b009ae483c61325e0001c081abe50019688608023428001c023460000c080096b3c055880143d38a000461b156c0044080319108591c80040800cbb0027fc805008282b30006c4804e0815be1001088807009c558000608031a900ec04800c0800d8507659c80020887787000080802e0800b5130986480a4151fac00ba0800745053908801608002ab37cb9c8056315850006408018130561d880c04c46b8001e08006df2a7a4c805008004a301cbc48016080020925fec08096080018d00d194805008003f50605fc80240801e3d00092c80161000007080010f848a0100301ad960000c080079d00b388806c0800a9f52041080140800277028478800a2569d4001e0803d0d037728802a0801a1101ea148050,
  0x538b400467758d800249e0b20003608000ef011784800c080020b524bbc8048080271701d814803208049df018fe8803c080026b2d24d080160b55fc00380802a6b09a5c4801e1092f8008402fe70023808000d39e886080502c7680006ccb1098007289197401ae0800685008c888026196c8400280800dcd00416480080804c01006f6480166a59f0007a081dcb70007848066072c50001808013190ddba080040824235000138800808002650067e8808e08047dd002dfc803808017c9046e2c810e29a620003644ae2c001c08001190397ec800c08008ef7a60f4813208027730318c0822208003f100d83c8164080096b001f0483f608005c90093288010042a68000c0c57f0000c08001010800337030889001e4764b4001e2cf4000006080017b00d5fc80321416d0000c0800b2d07bc68801e080009704abcc80101a9d5400f20801c99114f6880223f15cc0024,
  0x80b393000bc8806a0807a0500ba84805c046a3c001c0801ec7041a9c803257811000063eb56400184ef5b4002a0800a1f096aa0800a08002d71de1c480f018b85c015e0d8770025c080019100b08880684a4d8800060266bc001204d12800100803a03000468803e0885f4008e0800025080010106444100623c1c0c006407182c00fe0801d95000ec8821008002ef79a138801c0800fb30032a0803c48c58800320803c1101291c81b6c828380052080599f001464803003d974006808110c300077c802e081762f0001f8801e4d6ae4000c080042d05ccc4801409739c0004081a64b0000cc803008037a30295448032038c60000a080011501e96c80200e85a400400803a7904197c808408c0c4900003c81bc08007550162cc811c081afe7000c74813c080026b0601d4801e151fe0003209c47cb00001c80f44a73b4021803057400060b5a680012,
  0x8002417411808060b598c0001408002d7080042d00647900342749500012a32a14004e0a5c9002d6080b7d300138c801232fd60008a139df40066d40f4004bc064308025e0d005c00025e6da800240652400016034a1c004e5d4308003808b50df0000388012079394000c284504003a01f0f8000808007b505d1d88036059e1c000a85e798000e080286700058480060800e7d2a6220802e0806e950043bc80c808da54000c0802a1d0060d48016080021d098370804e447cfc0020844f4c00ba080016fdc3ca0819c0a696801a43f4f200354080066512ef288186b1dfbc00da080a8fd0036b880240800a3d002890807802600000660801541002c7480c6152ba800060801e710023bc8054b1feb400425681b00006080069d32e3e4802201d2200006080021d02376c801e5737f80020,
  0x808885003a7c80480803995000ac4801008005995d4ddc808a804138003808006fb058f58804607ca940036083192b00030080cc0801319012678801a458714006627a1c8003c2767d000640812fc1000168800c080156502e9b080742d9ae8003ca7335000f6087de3700002c817808013eb0203648066081e6d90000a8808c40b35000060668ec0034080239500198c80860801ab9000e30801208a268500001c80520800dd50500b88024046e60003e6ab68c043808008f900ead48240b3695c00a2080299b093ad080220800b930089ac80180808af1002334805423e37400020abbf0000a08004eb006ad480320833f41000068800a081ee4d0000fc800608008ad02d8e8800806797800480800293d3d2188052c313a4003e08486dd000088802e08002770070bc801e08085eb001c208014080011b024a18802804b348000c080077968e9b0802603c94c00160805551000648800c,
  0x8849d80228084409f0000988078743d28002a0667b400220802ab9026a60809808051c100433080042f449800620694b400d00801ae3003ad4800259cc00004605d894009c08de1c004a06ec78002e0cb544003e08f4d003d80800a1351a66080b2a70dcc001a40002800100836b65000048807e08000650a02e4800c081c7c900039c801a0896deb000020804c080037103187880180802b69001458802a080048b0afa64807a021730001c7eb50800ae0804cf1002e8c80083081a400780bac54f0000048016081b6790003308024080d4ab005988802076d9380076080279d001dc4802608000a71b7f7081427749e4000e081d7550000d080ee01c7f400380800ce30021dc81d206870000ec0800277012638821a080010d03423c827002e1f400f08cd834002008018df0028ac804222a470002a080125f00126480600ae91c0018,
  0x9ae180032080160f01b28c803a131dc0016808013073426f080a80800b29027d20809808005fbd4b1b0801202b97c000408001f705790c801408022390df15c803402199c00600803ff10006cc830e08005170b47d8801002eff8001e02eca4007a03b038004e0815fc500022c8106080025f01c7a08110080058f002cc080f008006df0121a081060248dc001e080040f00fa388036084e4c000e086e6b7000110800a0457ec0026081ba0f000cd08072150034004608002951158c0806e971ec4001e080033700f2d88006057274012a2336e8000608fa540102322d58003eddd5e4022036b5ec036004137c0030021b4c00140d28fc0018080206300073c80940801a0500e9f48044080133712d324800c93c24400660801999093d9080100804285000c30811c0801885001c7880a013330800320804297044b84801808019ed0a9d148066,
  0x800a8b09dc5c804a021fb000180803865003680804608cb740014080398300065c8046086a8fd0000c080bc080016708001f7018809004017a91800120801e7101680c80ba39fe70002a08004a302aabc80e405eeb400fc080f47f00012c81fe08007c9004920804e12d9a4002c489d6c0024078ecc0052078b40000e4488a40042080da15004a60822608e407100003c803e083c26300008880240800fb32b157080b80e622000fc08000c7080018d018e89010a080106903fb9c80160804ecd0011b8803c1304d000aa0802735003cf4806a086e680002b3c284003a08014b70319b0800208005d10f4c04802a06b6d800a2285be400b808002dd00ea3c800c080008b03e094801e080e1f70002d0801208001d307d9ac80a4080480b0026b480a20800d871531c0815a2645940170021b1400f608fddad000040809401cc3800ba080013904814481dc08cb94011408000530bed5c8016,
  0x8005c9019a648090ac086c00144569940072080120d01340080542fe7c8022e0837f8d00006480460393f00066080314301686c815048fc54008c08002ef062dbc828c050c94020c0800cfb00118c804008080d700f3e48014d5eeac0004063fb4005008373c100037c803a0958f80002080262701939c80160512b800380800aa9c2e59880840da270020408040df0263a8802411e700001e3001b40054080213500171480ea0806403000c6880124ae19c001c08003a92c24f48168b0e734001e080170f00d860801e08011a1353ab4801408008710da0e4805ed182c000a256a54c00900800d8703219c800c08057a9010a7c802c3ba904002208002a10800773005a1900780baa98000c896160002a073c2c000c080013300c71480f0080340108463c808a089040001e080199700243c807e024ac8001a0800445004c6c810e08002ef01c50884ba,
  0x802c0f0009e480aa080011b0551f0800608002a504a5c480123bef60003c111ab8000c080055700f190808e08001cd08004270143dd004802859c001208066eb0006c080200242800018080b5bb0008b080360800a9301717c80640885e40246080011903fbd0815c0808621000cd8814a7fa8a4000c0801a690060fc801a0800abd22913880120bc014300000480240800edb1f5344800604df8000180800f43005210803c29da58004c08000adb0cac08522032e5c005a080597b008478802608001eb0800209011b6d006002817400400811f8d002f64801e0346800078085808d000150801a380f9c002a0803ea10004d8804e0201c4000a083ebeb000048800e0b842b9000004813808000c508003a10316cd00420805b2b02b13880a89ffdd8001046675800e6080952d0048ac80b21ec318000c080276b02e6b080320803611009d3c80820800a610046f8802649bf7c00120806b870053488004080cf4d000ed08042,
  0x82a8c90004e0807802e4d0001a05e66400340862735000114801a095d20001e0854cc001e0800eb141f2e880281aeba8002a42e3ac001208007090028e0825ac5ef04029e078ff0009e08082f1006a1c804c7813d400060800dbd001b3080200808cad0010108030064cd00052120d8c00b00508e4015a6c6048006e0ba82bd00000480240f880400e80857c4009c0801795049d4c810a0807b77007568801808127df0000e880160fd3a400300801763008c948020080317306b1ac800a08000c70b3cb88002080010f04c7cc80583f710400260858f8000408033790019e080aa0802975064aa4801c021174020c08011fb00ff5c801c02ada402881d1ec40036027558000e02195c00060497e0014e080078b0b4bdc840810d5ec006e0800a49011788801e080061700592480040a110c001a16b160005e,
  0x8003b308004ff00fa1500200804a0f00704c8012080005908006110346e9002a08173210000c480840803acd00623c80f408018d1000b4c810a02af2000600800b1501aea080dc0801cb502d16880080801517009878806608036bb0006a480523b24b800b4080b96300054080660839b050002048014080094d18019c82c408063d900455c837206cb20002202f67c007e568c200006080240b00648c80480816121000f9c80560540e8001608000b31b8334805a08673610001688036081092b00045c80f808000e501e4dc81ce080106905908080603ae1c0008a06232400222025480078628b4800d2253f2c0002080fe9f004d90800408030bf0062b880c0080014b21b9e8802a08117a9001f14801a0804e1d022540808e0800223188f9480200801a23105d84800a080024b06c6f0801e0821c6100039c80062a8e08004208002f91470b482ba0801b7f0155b080ee0800b2d0594fc801e08001f7014d48803c080063d00258080300815691000a208060,
  0x15369400520801ca3001338804a80815c007c0800d3d0069fc800e0800115080017b01f3310046080051b01058480de12aed800c8080d2bf0001288024080033d199e7080481377e0000c57d4f800540806d93000a60804c077e0800b0399e78019008005db0127c8800c080e963002eb0806019be1000ce19bfbc000a02790003d445d70800ee613a7c00d808001cf244e0c800c0803e6501ed5c809e0b28380052591e4c004a738f400012b3635400581950b400080823b61000cd4809c0221240120080074f093524811a0802b3305e9d0806c08654fb00014880a623d48c005a08003c708a8888054068370001a080103d0087bc804608002690f0ed08240080064d0102308038170480003c5f804800820800e2703bde480f0080154908ad2c82a60d83780060029ad80038080009d208ac880a8080085f4ab498809a09e09400e4,
  0x805623014f1480403d30bc001e080300d04e3a880360800463312d8c806e080077336e4a080106ba78001200e34c00060080035500d08080e004b1c00010080040901bea08048080000b65be90c1b80dd4a001d808008cb00b8508098244040005804d3d000b601e40c01d430f22c00a2366d88000a03e67c00380696040018080a26b0007cc804c0aac1c006e08000e92dedd08072080429d0053b4801c0800de703227480c60ad2c80002021c1c00120801a890062c0800a0808ca7000d5c8032094688001c0800b65001650800608533cb0001bc804e08001b11c003880aa0859ac02044afb34024a1d4ac8036c0808e790001e080b6bbceec012a08002ef0eb32080780801a23000c308054156108001e03dddc000e19def000400797d0003c27343800147f51d00042080154101772c806008012530119248018,
  0x8051cb02e4fc801e02b97000843f6b9800d03b6aa80002062404016e08004250ab4288030083af8700038880645cf640002a0f387c00300801163019b9c8066876cc0014c06e1080118080313901b258800808062950070a88048491c38032a6a6c5401d809653400a8080167500a254807804fadc00bc32a9ec006408071fb01494c80300fa1c40002042e5000463b4bc4000e08004e101bce8801208006df003f2c8016081d13d0004c8803819e3f8000a169a7c003c080074b0034bc802c0801dc501a14c805402951c00042d0eac00380801b6500199c81060800d8b26347884e2084ae79000064804e02b32800101f5a3800b0027da8005a0808c3b013b148040080b07d000ad4801408170c00040801c4b0011f4803c70716c005003af3c004023217c00aa037c28000c1dc8300006,
  0x83232700005c80102800005b670248032080024b080028704fe21003a1f4694002a0800259080036d021d6900307a6088006e0800aa904763c80420847965000038801012d7e8000c080016f080075100d4a10048080132d428c7080080ea1c0004802a1f00028080009702d8a080da18c754028608000e308004d5013261012c198bb80266085365d00002c838208010790143e881f8169e48002408001c108001f700fb4100080827b21000310801e0bc614002422ff7c001e0f7e50002802a7200030080c293000240800208020b10015ac801c0871d43000114801a08023330006d0800c08179ed0021e8803019bf3800400800e27053cb880c808003d100d2f88028080029305da08800c081dfed0007e080360864597000024801a08003ad00ddc0801808013f30029b081a83f27c001e2080c4f1000c7c8042027f3800d00800665002778815ec01b1c00ac080059f0491c48090080ae6100023480800802309083cb4802a08139690008308012,
  0x1b53a000146fc7280054086ed0001209dba4000601b6e0004012546002be5543ac000e084d755000088803c0800565031a3080d20844a670003f4803c0800371041ad4802aaf5820002808001cd0314708008a48cc0010008306310000c080f6088fa4017c0800463093b5c81200800d2d003bfc807e08447bb0005208022080e32900069c802c0801a110085c481427e498001080802b5504d1908038080075500250080601511c0000a08001150800373016ced00140814e7500017c80460801ac903c34880e60800685023bcc80220801511121ff8803208001b134192c803a0804969003e10800875c880009a040fd4008c0800af3001bac807602d558008c12d97001240800f1706142884be0c05b4007c33528c008c081557d001a848028080c22f0009cc81a40800b9b0034a48006428328004a082035700007c8084089971300010c802e08000a7023dc0800805ce100006,
  0x5b314003805b144007c19a03400ea036a8000e008048470045408024480db8005e081520b0002f4803e0801d9907e4c0805e07dd2400a40800923006314825e45fe8004000800a5724fd8081520800fd9082d848004080236b002574801e12bb08001ebe3d4c000601a31000266fee7c00720800e9b043220803008000710800175149ec1000a259a04001220b038005a01f9ec0032604630003408000c70187688018be32a8006c075600003218fd34002e08001512b2e40810a080358f010f6c802e0801693002df08036172ca400060800b570060188008080d279005d288006080175d002ee4804004ba5c00b608c7d0034c0800119183c18809e08169ff000f4c801c0800dff05b98c802a6f33f000b00801bf7001570815a179b4400f608043af041550807a080b4770004b48030081a24500080c807c932a0c001e2c01180024,
  0xbee0f000300802e03009c90800808085a90082c080721d878c003008002a100bb1c80900800b23006764819604ecf001ca237dcc00ae98da4004ec2b0cb8004208057d302d3f4802e2cc77800380821da50006b8801801bfc8000608003970241e4801c04371c00600800a490a058480246fa734001e46cda000300800b1500d380802a08c9c4005a080074f003b88808ccc48e000480800259623b108168080014b04b8008010166860009c080013d04eca880541b66000042080881b0018548012080008357e8c88042a813a400480800c5b005ba484380801e2b015a2c801208ee5ad000030803203b354001608001bb08003fb01d6a1004ebb440c001e0804091005298811a080201b02a33c8086085648300021880462beeac00120800f6b0a3698801a04ad8c0126547c78000608007cdab1fac804208023c506675880182e8c38002a080009738b7248004,
  0x801ca5002ee080120800b297728e4801e0801675003d80800c08001df0090d8806c0405f00032748e7c0004080b69b001adc812cbc3304000604d340000e08002dd015d0c80467754b80032080bfad0008e480c069da5400122ce2700058080033515afe0802a08006650029ac806004986c001a07c1480082080143b001d34806e4881080028bfbe78001e01b87c003c0800bcf0476f480240823a830010a480200800529028f7c80ee08002390168f080fc0f1218054e2c0e3400527f381800121cf9bc003608000ad080013902c419001437aba00054080161b00ee78805208001b783c46c80084935c4002a086a5b50001908028081aef10005a0804e224d8400560ab773100000880a8080065b003028801608b1040036080187d00d2908014080474b00e788800a0801a17000e1c805a3579c000840807211009858800c08172e5001aa0806c080a56100ca08800c,
  0xf0b840022064890005618c6dc002208059f5003300801e08ef6c500002480620800833b0360082dc0823fb100023884065f27f400562655100042085927500005c8004080214f000a44808c17bd7400a2c0230800300800469930a78807e080d1870076c48180334414004c080028100cf248006080021d154de880120804417001944800e080189d00e348801e045154000a084899b000198800c08000bf3f090080140b2858006a0801655002814802a0a7790000647a17400180800083ab8d548048061e24006008216b300012c80120800133027000800c0800017080006b159259002c080015d08002570558d10028080078d040a40800e0801df50ccacc8028030fcc0038081193f0007dc825208040b1000740861808099530008b080420803121000fac804c6b2d94003008001cd1dd0fc80063f9d0800080808b91002ba88042080388f01849c802a0343a0005239a71c0032034628001c,
  0x82b7ad000604817ebe49b8000225d674002808003f50529bc805a08025d901881080680800cb30520c0802408016c3001738803a080b5a3007c2c808001ce1c000a171150002005be7000480a4c200082026c1c000e8ac9800028080819b000570801408011591746b880240800eb701c6c08024020a08001c0802135003240807846f4d00042c956f4021c072c0c018e0e93c8001208004c7089ef480e408001f700791c8016085554f0001e0800808032c90018508046080017f08001df04b505001a080012500ef30805404ee98051a9eab9400420802da10011d0801208008210193ec801a08000bf08006f70226e9001c0801cb700e820803c08027b9000c488012085d02b00003c805cb70194000a0320880014080e0450023b0801008e410005408127610000d88026080610f016ef48054037fac0006264968002a0800f6700136c800602edf8000c649f10004e,
  0x1283f400500b08e4007c0801f0f01f494800e080d117000f708048082a983000880806c071828003c0817f830000b080308db53000040800af1002e08c036a42e8400143d3cac001805281c001e0800b8d05d928803a08003550123cc810e07fb4803cc080303b02d7e084ce08001e701173c80443e46bc003a84f8580002080003507f904802a0800647002630801607c1c4004a0800577008650803408017c901c638800e080035f005a1c800a1fc5a800682a621800840800115037780802a082687f0006c4802408000b508000f102be7500720800cb507fc00809608340330003f480581024bc0020083607f00004c8034578d3c000e0802cef000b60807e0800a996bfbc4803c491354006c3ea7f400d8080092b0a037c805e0980e80020081c6930005a8811e0edf6c00f20ae51ff00000881ba41de340248023f4400ae0807e01000218816608011a500d6748104,
  0x80074f0262d4805003e794013e08016ed00cb48812c058660030a0801639023cf480c0081201d000a8c8054080b5ff001b9c8026080bc99000688802408016b52881d080040800137054888800c08005bf01017080746d2ce800369c998c00109b8c1400f2d75978030a0e9e44002a080013900b910801e080988100aa1c8050859c0400a20802a2501ee30805808078950003608110047c800042082f551000154802223c0e8003202dd1c0010082a5bd0001a480d4080100300178c8046d6b300000c777738002c350dd00060c8f9900118041760001a08015bb09c5a4805207126800d4074aa001004088a00246080052f017db4825a98e52001e6054164000a0800b7b06360080660805d65008fdc80260802c350015b880460800a8b009e34800c261d74001e08007610041e880201535c80042083e77300026c803608002bd020fd8800a,
  0x32050003a0801ddb045d7480ae0801aad01f26080c88f4bf0019848f9e001620800e17005fbc81320800e1d0138f8846e081619b00129480280802d1d01b8f48008080015d4bb2b4803a08013df00412880360641c40006086b50001e04bf3c00480804bad005ebc805c080c56b00667c801c0800935132f0c803808032ad0056148046080a2430001f8801878ae1800140800a1300f44080462a0aa4007419eb84006a080310300a2188006a01e14002a02e818009632be9c001239217801080800eef665da8827e14870c01a401fd440012142670000c0801c2b00096880ac0499200102125664002a0800de5001c6880964bbf6400262e6130015a14aedc006608141a3002670803c080d6430008e88020207728000608016d902d70c80100800dff004fa480420843def000348803608006fb694824813a1327d8007856abd80022,
  0x80099b00318880160800a1f00a73480d808001af03c48c807825b09c0020087604f00017c808e0804e5302ee3081680802d710b00a08452a903c40034080078d5af5dc801e0800f5b57efb880302b651800140800dab1261d08010083c067000090808002c99000420846cdb0000ec81060803029020760802619685c001008314db0001148044063b0c00a62878e000380800355011330805408046cf0086f880b41b1ea000e208016eb001d3480445c29b4003c0be9cc000a0801bd7001cc8804408001d3008480802a08008f900245c81d80815edd000b34855a0803821039808801c0807ed300cab0801e0801edd03773480e4080056501889480da08009072090f8805208003e503620480900d3adc0042037b900044080079f034598801e03223c0024082737f00019c802408003d7043bac801c04c9d400020800a310c440080e8081b100002080033b066a9c802808001eb05199c801a060c98003c,
  0x80669b0082bc80b417c5ec00500800a4900d61c80a6080425300078080f20800139080065b00c02d002e080269b003b40801e080b90300057c80200805df1000d848046080062f094818801e0800dab11126480d4098ddcf00001c80640202bc0240083655d00008480480800377030f0c80080880ac0034080815900efc4802c312a3c00540807079000fd4802801fd1c007e01a028000e080262700f544801608001bb00861082ac081da8f0001988186084e0ef0000fc802c0804325000ac480ba55f0c0003008692750001a081027f9aa4007c9c7af4005408041ab0013a4802006c99400300a840400aec4a0c0001c47731800080800b0319f8f880480800101080013306e669002a084722d0001348030080142f00a30c80181000047ab7cfc80e408029230077a480c003c2b40024112844001e029d8800a84104b8004603150c002a4c7d18003c063c90015e0800a7506aedc801e,
  0x7ccec00069bf928016e17d9cc00122376780050080187f010d68800a0802e190009b4810a08001cd1f4440801e083186b0001248072080439300056080840263c8009c08000b517dfe0861208010af0036948102a326f8000608005270267a48046033c60000c61d2080008080018d00ab98805e080035502aa2c80120801d89001248803603d3bc00120800455004f98806c02c79000262cd4fc003c6c5d34001e08029690088308064046608003643eb7c006c0805b67000b7c8026ba7fd801ec06f6800004060be800182b28880098a738e80054080014b0268d0801208011fb01555c803a6a8a38002a08029bf030a2c808a081d0bd0013b0803e080205100491c802e02fa780464080224f016570806c08008e91723e8802a07a024005a0836f00028020fa0001a142b640022511f68001e080087100222c800c,
  0xa84ec001a0806e9f00cb1880de0800bb9009614802a081dcb10000e882a60800ae72565348016080157f0fdaa080120800e216964148002079fa800240980b0007e0731d4006a080041900f5a0802c01fc7800a608018e50080ac800c0db41400a208a83d3000060804e108d2c00260800293c88958807008020ff014e0880140803d0300533081d4d4352801da042254005826e254003808008712438ec801e080139d02459880400c430800660947f4007e080003d08000bf08bdd1008a0802e3700066c80601979ac0006ab7110003c0807a4b00115880361628c4002c3f5bdc00160801d53007ff880d2082c2ab0001a48036080574d0002b8801208f85c00201129dc001c08021c7087dec80840a65b400724c587001280812275000340808265a9cc00860801ce10b765080340803661043b48805418642000120800d55824cdc803c0b50440078,
  0x28cb000083122200090080110b3b97408166080009da9ffa482301618b4000c081b0b3000434800a096768005008008590800949001c8900280801fb509484880a8c9f2b8004208017b3021dd480245a570c019e0802275002be084204c7220002c08024cd002458800a08012c10010ec805608005b30029d880100dcc08000808001af00aec88042080254b0d36cc803c089c74500001c8012080f8ab0012f88060080188f031cd88040080a7b10015d880740800925001ab08064080c307007cc8836208033fd00139480128583e0001c08019c7004f388036065cf4001208002d70138d8801adde0fc000c08007c900206c801e0f5d70004008014e30019b0805602e61c0022ac7ca0005a08002b308004c100942d00c80801e3d00310c8028099c9c004408109670036f480de0801ae300ba0883b208040bd00d494802ad18d70011a90372c000e0805c6f004f00809a0828bcd0008f480388dfd640040,
  0x8019930096e48048045a2c00b008fab2b00001480b40f65cc011202e7a0039208079c90002a480ac08025cf01a874804a02abf000300801549148bd0803c23bd9801c8080387102724880b808004194d8428800c08000831da4e08044084e9f500021880306652d80016080597b012b3480c60800043080006705f28100300816207000120801808012af0169508044370ac8000a07b08400a8080062b022f44804a1079f0006c4fe27800046c70b00054080016f080075700de79001801d5c8009208011050043f4807e0801fe100ede8814e080001d39348cc01808021e500306c821e631810000a0802d07041394801e0848ded0000c08006987f9c004808150b90002ac80c608033a10009d8801408061cd00c670809a2f2dac015c0800c6d250eb4825401b70c021408012b3024054800808043eb00196c80060807885006f0880100803173082a2880620803c97000e8c800c0803f3b001414800ca82ca4000a,
  0x2db8c00be08005bf029aa88446080010d0800223032fe501cc0800761003ce48002020240004c027678000c080c6a90037b08030080283f010ef08002034cac001e1d4b9000122d517c000a08005652467388014087a2f7000050800c08001d3024a8880d8080103d5327d88024081fdd500010080220802c41004b0c80020733e8002205ff04009c0800133080015d06a735005a0800359098f58805a090bdc0026080044f305d88801608003d17fcefc802a0802fdd06c6788056075e0c0082080f3d70061988336068f4c04ce08015f700d890802c613048007208020ff00248c802a0801fe701c0c0800c08002ab044c38804e080668b0015f4800a08027ef000ac8800e080004308000a71ceab50030080105100592c80060804a5d0150b0809a13fd7c000c4d3cf4005406204c005642ebd0005a01b37c001208007c97b5158808a0803f3700dd5480160807e2f00055880fc08041350447c0800e08003fd01f30c8004,
  0x80271708c72c854c65576c002a37d408002208046c70035f4800e081210f000b78802208008210020f4803c0806ebf00a23c80600800f2507bd8c801815e43c0048052bcc00140851ce50000a480100803373002184804412ca0400220801d410012d8801e080c719007824806e348f1000a808083d500ad20805e8cad8c00364629d800320800551060bec80600800185020b04800408006cd03894c801808011e70a983c807a01d55800240b5d60000a06acd40078083acf10000b4802c080010f014404802e9a111801b22b2d4c01d204c4a0009008005db24bf40824001b6c001205fda80018005c280013e0800cb9002f1c800e030268000a0808293013eb4801aa1e5a00078080b6b30023f08022136c8c005008003730052ac80060f53c00078080035500a2d0801c080ad3f001398801a04da3400b46354dc00a86121540024,
  0x4771c01e6080315d000688805408001bb024760806008a2f1d000020801c1156c8000608002090168248092322c78003a08001250800233069edd007e08183b9000c4880245e7880002408255f5000528806c5d07e0002c08002d70af92883e4b9b0c00100081177f0032408012084c2490000548006080038f90135080180800aed0fcea0803208001dfb4c61c802e080005308000b30fdce1001ecf8c7c002c0805003039254807870c41400ac9540540012035460010e17b4940014080f7ff001f1c8034649c8c008a08006830062a0813408003cb03464880300927f8000a08004ff008c0480c2083eb2d00010080120800cfb00dfac800c080062f0f8b7c806614f2b8006c08012fd0011e0808e080051501524c8038080006b08b7cc800408001cf5c44a4804e0612f00002080300d0007fc803a080064d0058688008089ed47000028806608011c3003cec801c080063d39a224823c536be4035a0835e0f0003e8802a,
  0x8012b90021108208080002f1a3f4080c81b39700118080051700408080020c553b9000004801e0800a9900bd40805a080019900a39c80040800773002c648038034d8400100809a5500c24c804e1eec88000c11db40005a084e8c500003c800c01ef24033e0f6118008e17fcf4000604605000206a7ef0003a08439570003fc80260822a1d00007080063e06e400a6080003d06f2e8822e080022308e01483ea49c2a800140da0200016081eb5f0010748056bf61280004082d20b000240800808021b30bb67080048072b8004a32b3040016080044f446ad8845608009eb00ca44800208003130151b8809c0800b5d19a480800a0800713132a44800c05463c000e0801b65093ab88012080242900083c803008b2c97000014803c037f3c008e080022d080024102082100420bf3dc009c081276d00024c80bc0800f4f002344800a0804121032cb88074080b4c1001df0805a51ffec00b4,
  0x63654000e1e00200054080673700d298811e8d5cc400f6519990000872da00001c080c6eb00070880cc080b839000150804403c7e8003c08002090eb2b0801e085b0400a20800c07356c5080a6080025728044c8134080f3c10001ac82460802d65004d3081660576e4003c08001f308005fb01233d002a5757d800800344d800600800dcd023a9880b20800133013494800208005cb015f5081fe03b9b400042fa984003c0865053000054808401da9c0126080217d00f060806e08a5371000044815a033450002a085fadf0000fc803808002c50056bc801e080113900877080540a6ad6f0000088012080149900e77c80a0760c14003208001eb008b60832408075eb012c8880720800df30137d480a6080bfad000198802401e1e0006608161e700126c801e172608003c66b220008c050c4800c608007f70026fc80460801145066b7080c01b4a70002608016d90034e4802a,
  0xbeea8c006005319c001e080299b0db3a8803c08000d313155080080afae00060080038b0c37a0803008d182500004081cc60cca8003e169a5c006a08018850dc758803c0800805003a20806850f71000400802113071a908050038cb0001008004c706e070812801a1800072080d1bd0017b481ae0800de70afec0800e041b9c0048080206306958c81dac3fb60027a0929c1700000c80144652b4001008012bf004e6c808a08ded000120801c271c94048012442ea80032080064121d7ec80180800a13006904801c02bb2401340bdafc001e038638001614885400320801ad500d31880220e5b0c0026085b08018c08113ad0002e080a088dca004ac080201b005d0881f00800305009d08803c080c2ff000690808c0801f3902b688805e03567c0006080091d5c733080200a058c5000010800a0289a4007e247f800038080b5a3007eb0800a,
  0xd947000a80809c65000a2081e808002a50171b0816c080047f015dc8806e0800295392e4c80120800be9101a9880700815b69003348804e080bd6b000e348012080ae4f001d88802008000ef080010d01d42901189d1da8025a08007d3adb19c8018d3715c005408001af1cf58c802a092a88000410000130800089134581009c08000b5877ed88014080e1b5000160803608003053e7fbc800408000fb0c2e2c821e0809eb3001d3080880800265a768e080ea177cfc00ce08038a70369708030081567f001e708034021d6800440800f4f36abe082a059f9200048c2edb000060bf0faf000004804608016971d218880c00806fcd0039a8808ad5e91c000c0800a21014ab4800201cb980006081aa8f0002d4802a03e0a80004080006753b0e081b2080a829007f648064082051f0005c4800c0653c40020080302304877c80060800f5900101080a008001250327f0800c03f13800080627f800b80804fb700337883de080050b446f7c800c,
  0x1df58001e087f26d00014480124cbd98000802eec800040818c650005408050040820001e4864fc003605a5a800106831180032072c1c011834ae140012080042d006420801e080cb2900383480a20810e89000660802408000d3480be8807208034c9000534803607b6a800680808281006418805a798f1401380814f3b003164822008012470e8e84823c0800b3f0046b484260ac6d0001c08006ad0081d8802c183b80001e0800bfb24def4801808244bd0002a480220821d4900009080960811e5d000324801e326148002a0fe3c4001e0802b8d037878801e85a844001a08f1c49000028804e08117f700444480460b7e40011008008ad72452080721ac464015a080001f080020b0b7f4900360803a3106b0ac80449176a400100800425004c8c80020800fa70243b0807008023c900c8d081dc235048005ecf5064002a08006d903f0d88080082b37b000aa880ac,
  0x17dd6800180801d95085788804a5efd2c005808021950049d4804a7caaa0000a08005cf1d27dc80120812c950031f8800c080564b005b50800808004ff0039408024ac3c48001608001df0788ac806eb17790002a0304cc004208008f50093b88016080a37300b964806e080ed5900343080f00800685731bd081ec0a19b0900000885ac0803d210248008028080010f0615908014083ee80010080032b00c0a8802c080118d0257f0801201db24000a083d9150000d88030026778001e047e14003008202810001d4802a0809103003d688062063dc4004c0801fd3002b2c800e08004fd0087d0800c080badd001dd8805e082582900027c80184c617c010a079208001008051f70332e8802a08043e1006abc805a080097762b4108066b81e2c0302080103d00d90080422aa01c01b60362b0007c3439080020603a7800940880581000030807e080fe95004764803e0833fad0001b88040,
  0x1744f8003814f3d8009c044890001c081d37d00040882e4080302901a050802a08e1d4003003f8fc004008320e9000114802a103b48000e12e10400540a08140030086e34002a08560110001708436021cb4002cdb904c00ba57e978000a08001850122dc802a52fb300048080007108000f1035d0100e4080b5870018a880c608509a500012c80184eef7c006208001750d5238802a45609400281f21d400260802f810348f880660801bef0a82848072080955d00d2f8809cb77ee000f4084411900004881560492b4001808125e7001f44803208000e534ad58800a08087bb00390c805408fd3c002408018e5003e7c80860802c09001288801ea9d53c002a080009505264880300800fef003dd880361f1dbc011e0c5cd004dc2d8b28003c085be0004e24f70c003a06e2b000c00a2f300050083d100004,
  0x2bb880054bacf400064080161300ab4880061e2f1c005408144c1000bac804e0801ac9032fb8803e0800209008d948054022acc0406441be8003e025ae40034188a24001a0804be30006208042154f1c00040801df902b16480480378fc0066080266900862880300807825015798820c3e8480021c0407a8003a085a6170000fc80de9f9af800360e2e54002cd56e140012087b69d000190800c080026901e87880840803455007b10804c08046010004388078080010d27f858802a0854a1b00006c80600800f1700363c80ae080017f0974b8807a0833e4d0001c48006075aa8004808021c70bc5b88208082dc8b0008b881c44daaf000420811a5500391c800c08086410009bc80420d67b000e8465000030c08000ef18b2f881101f3d6800ac727bf000326c1b1c001c0826cef0000e4800208000c50800191014831002e080919d0065f480200454f4002e,
  0xb660b300000883c60801c55003d9c817a08030370042588006083f649000044804001eccc00300800ceb03e45480845919e4001e08051e30017588014032ae00030080032962bc40800a080006508001070610bd000225a188000a1f632c00242d89ac00424014480038080422902dde8800a080352d0203dc8012080003b18cde0805a1bba3c003c0801b4f00117c803c08002650efe14804209f9565000018804e596b140078126edc00c617a2a0028a08016250021ac803c097234044a0800977001e40802e0e5b240014080598901481c80041b315c00180aad10f00000c801e0800a5702b3088012ca6764005c0812641000fac8136074d000020bf4f40004620fb8c0018080016f3b9a2480a40809d400160288f0001e0abc26b00000c80900800859028914800208000d3080010f017cf100520800ddb025fa48024080aac90039cc802408058c0080080143b01fb2c808a,
  0xa075540042080022d00f1b8800a089b23900003c800216be5000460fa284009c06573c00180801ae3006a8c8012080f01d0003488054080314307cc5080120803091004a6480060be020001e0803ea101faac802424e9dc007e080059505352080143462c8001216cb7400040800b9913299c8060080607900183c802a08238fd000168804830bec80062105fa4004608000591f1148800c07ce00014022648001920dba7c04f21d738800ae081526300029c800ac751f8003c3d1a900024080326b073398805012d65800ca22550400080800d213d0c0c8004ae759c00140800b8900b4d480dc08392e9000714801808cac730000248036068580001a080775d0039d4806a080224b0199088012080f2ed00081c80300801b9d07de748026073dd80070080546d0349688090080d42f006558802608121d50000d4802e080264b001b0080e0057ec003e4,
  0x80b80f0084cc8054081c96d00165c80840801bef0f783c8008080062f01876483f608017270013b88052058a6400240800ad900a17c806c01ee7c001a080560f00628080100802db3002760803e19c0b4004e0895580160021a68000c05a510000e08269d100021481d803ef940030080085309684c800ea71998003a080993100209480269965c8007e73411c00d20806efb0071f8802e84d26c004e108a50000208000ad128eb4813045a62c01d60800d0376a2408088080006d23c2b080120254ac00780800db7008a54801a08217210007b880180803b71034d488006086cc25000094800408005030067ec8032114940002e080139301e204810812687c0032080563f033a3083a842802001da0802719001954800a0a5b2800066ae144000801f4fc00940819ee50002948032282fd0006408079570034088036087103f0000fc802c086259f0000bc809c,
  0x80024b1967d480ca0800a31002298804e0800d2d0290f480182512d400b4080f82d000444817c0808b930001b486540800137021c4c81020803e81013bb08052083fed700009c80120b0d78003c11397000c60802f4d016fbc80023d9240001e080ed3d00013c80420800445004a8080401ea800000808071e1000230802813cfe0005a08000e50704f4801e084fd1b0000f08008080026b019a608022082db35000aec800c07df7c0078080031d87d86c803c080124104f4f480120793080020032ea800900804c7f003218803404ab50004e0f9d5c007e08002ab009a9880380fe7b8003608017bf002d5c82da0800c0709c40881200805cf90003a88278a00c18000408000ef018450800c49216800020269b4006407d4cc00f675fb40016a02031400668010e0009c8530d800781ea588001e49075c000a0800c5b3019c8800e39c4dc0034,
  0x800529011808800c16c3800096180dbc00b60802d43068618818401d2e002d0080002b107ac08200080416b0037c080162afda400aa08000e508001a5143cc100b84ca190006e3216ac000c08001190c623c80ca09762e7000018803e3a463c001c0816361000114801e0677b80096080bce100af448026080007f3ef620801808002cf0977b080780806b95003c4080040800b99272c2880029fbf140034080170f0b2434803808896050000348022080531d01e04886ea054624003c0cf30c008402bbfc000e62d1b80036055f3400063c4850007078285000a80993000066037104002a080562f00cf60802606c55c0048080044301030c806a76d61000427dd48c001a021b3800043d5b10002c260b1800163549cc0068080051b0800665006c4d00881a82cc000c080006b02b35c802002923c003608000e30655e88066,
  0x93af5c000667b8d0001e01ea8c002c080efe900012480580800aab09af5c80120800eb90d8d38805008001fd04242883d203b6e400de08005570509d8801c0800757005670802a0800f6760f39c80320806df70002f880343ae5700024080058f9ceda88018080008305e188804809026f5000048819e08031a9010494800c080015d0113dc80180e8be4006801a10400360803b9f003dd8803037fbb80066b45554002e020f40000e08016330033c4809c01ae8401a801ce0c036801abfc00ee08009f536255080ba080475d046a9481880853f5d00026c802a08072cb001da8802a1f9274003a120e700050080548f00e7b0806a080061f03bae4803e08211570000a080340810fa300094880080806e9501367880220800683ca188c8008c766c400120a64f000b80801a89009900802c08a69b1000038800a023964004a0803cf102d80080ac0804eaf0007c8801a0f00dc00ee,
  0x6c8038001e0804d8101295c80be086cdeb00003082f41bac98003808008e1030638804e2836f40106080103f0096f0800259684c00283fb0dc001a0ad918008e0204cc003e0806f1f00a8b0800c08016f7008d088088080810d0003488050747e08008e08001f700e8748116080011b014aa0803c21bd580046080f88100120c803e1d37e000822f076c006c080275f00369c800e1ce45801da08c3f5900007c80ea08000e508001cf00fb21042c080013702b4a881260800fe900387480d0080856300e8148024080e96900108c8024084646b0000cc800801b3f40028080210d035c1c80201096b4001045dbfc008a08003c74adc788048b1064800868c624c008208000c11a06e880180802419000768800608014bd02124c804e086aef100018080424d5d7c0018080007f02c1e48024281dcc0066080003d08001f30b92f90018047898002408184f300294080140813a2d002288805e,
  0x35a4d402ca080a9070019388044407180001c244d8800740804d270013a0800a0804c1b003a7480500522ac0006232b2000780313d000849126280010080d31500064880060b4e04002c0800107141a6c801e080391d00fa58802a080031d07b7b48018081dc35000ac480e40de44c0082080337f0060a8800804bcf800a00800a21028ed8804a3763cc013623851801280800a3100b01880700831c5d000738818c023100022a024fdc005226dee80026080e83100179c800608971e30001108006080023b153a548040080b16500195c800c08000c50120fc814a027ee80036551afc005663ede0006c,
]

theorem S0 : RSFrame.seg 52999858000000 52999858998226 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410410010004414504514104514554154555414555544104515514115514541555554545154545554501155555555155555545554504155515555555145555545555154141555555555555555555555555555555555555555555555555555155555155555555545555555555555555555145555555555555555555555545555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999857991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52999858000000 52999859000000 52999858998226 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410410010004414504514104514554154555414555544104515514115514541555554545154545554501155555555155555545554504155515555555145555545555154141555555555555555555555555555555555555555555555555555155555155555555545555555555555555555145555555555555555555555545555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999858 * 1000000 ≤ n → n < 52999859 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999858000000 52999857991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999858 <= b) (hhi : b < 52999859) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999858 52999859 RSData.cov b hb hlo hhi
