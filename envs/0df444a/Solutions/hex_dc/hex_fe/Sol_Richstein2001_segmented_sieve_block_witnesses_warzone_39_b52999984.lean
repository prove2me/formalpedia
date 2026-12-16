-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999984
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:11.175726+00:00
-- url     : https://prove2.me/submissions/024973bf-b3d7-4cdc-9419-80a6d8d4e1dc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999984. Every even n in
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
  0x80377f00960c80c627a380000208000970a80c480ca0800443189f78806c298710000cd35738001801e588002c080138b04a99080583663c0006e08142c90002bc803a03b0700038080315d023c00801017e2600084080035b08f928800601a544000208003f5003ae8802256193c00800b063c004eac6b3800126abefc007008001bb05e4ac84b8080cbc0408214d8c00b2098100000c080018d0f44e8800c0850cbf000090801a09532c300001c80ae0800cb90e9ec080169daba4001a2d0320000407ad1800241e9330005008001254a4610800c080035557396880b409ccaa7000010800c3d09180022d81764000e027548001638147400186fc95400020806fb50016a880400848fb90002e880788d7488004208000c11f13dc801208003f1048d80802c08065e3005df8802408205450003a0805e42fa741616,
  0x80207d0b6adc8076807ea0002408004a30656b880ce080db910019cc81200a2f74010c08006cd00ff3c80da080010f18aaf0820405e04800cc279850005a0802cad0012dc800c20a404000aa90470007222037400300806dc100c12c8032080098f0c1fd8802e0375e4000c0312540018080058f002874801a08005d50165d080580802a73014ac08038088e7cf000070801e03f074001ca6635c01be1b6a60007c0808ee70024d882cc080156702bff08340080051b01f77080184b07e0007208005ad417024806022f9bc0062847c28001e06f8cc00481bbd740004080e90b000114805408000ad02418c80428bed3800aed06494005a0804b3b003e88802a1b74640032045fd00030080096b56d1d0803a02a6fc00325bb9b8005a0821d79000334801802556400540be8ec067c01b54c00380830ea500005c801c,
  0x8413870003d8801e42420c0120080b6e100021c807808000d306ea3c802c080fad9000314800a08007eb14f5e080120800a6f046a9480a2080028166b1a8806808517a900006880e813bac8006c027e4000141b7c48006a0803085000b34800818f08c00761f55b80018080076d09cbb8801a187f04001837627c00c4c3a1040104080913d0001cc80340800e873c0bac801e0828b53000180806208004093a9d3c85220802fed002e2880d6080004305b17c813a01f078009434ac1000260d4194001e08021e50022e88004080a5e300bca080501be8000052080065509ff0c806e0800175080022d00aa81004c0800e9515a428801e080089b00963c806e0255d0001c52e0a8015e0801b73023864801e0800265024ee0801608013ed0ddff4800c0800db70171fc804408007cfa36cf48082080004f08000a70f9c91003c02a28800360acf24b00000c814a04801801fa0e50c400a8088d05b00004c8024,
  0x804bb303f44c80060800bb90a2ca080420849eaf0000648016081fae90003f080560729f400a6184b480006bb0b0c0050029cfc007808463f300049c8018505f040078a900b400040e4204008c04bf4c00dc04b48c04dc725b1c00c60b28e000189466700006135e0c00040828d1d0005f480443f5054001cd027bc004e2cb20000020a8674000a0800b3f038b08804a080539f000b0c80b2626e50005001cf90001c080029500c37880680805afb0141888010498888010e08002bd01c7dc801e0800067d8b6708020080d65d000170801036cb100020115fd001240677b80042020c9400b02ee00400601ab15c00040809665000264804408004e100a46c80280808495006f84802099c47c00b208167690000c0802008225d700008083a6080890b00e5448146080906d00032880540319000004,
  0x819201000b548174022234003008174d10001548348080e0b9003b74816c0807d03000ef480b013ec6400520803095030b58805c443870007608134b700051c8008080004f03037c801e0700a800300804b0b000d88800a04a8ec0020080191504ef5c805208023c5003780800c414f78001e080075700d6a480bc0802d3b0006ec80100801a51000dec800208000e90243b0803a100a94000c080033700e754800e08005d5018598801e0800cb3700744801007be94000e08004b108007e10033d10028022020008c0fa778000a0801247004c8c8008d84fc4044e0805f7b0182e883d401a1a00010080035f00528080020805a17001de4801c04c02c0018020ebc0024548ea4004a080106900948880420840229000244802a81d7e000246432f8001008014b701c1e880440389b0004c0800685003558803e2682ac007c0e3d240030192084001a08002ef282fb080d2,
  0x800151452d9080021a48840046083b5850001e0802605809c00100ae75c00c20b16d0000608034bb0068848064080f4df0051fc801808200c3000f2480aa6877a80016080013900c2c480f20226a80058080478901fab88036030eac0068080c9d90002ec80666257f000720496fc001c0803a2b0072b480603000003561e9c807a080011b1f5040818008051cb001ac0801e08001370ab85c81ae0a17a8046e08000b3136b6c8014080127d0118848036038318000a0815bab00251480aa0800c77075f7080821a544c00120819f75000168802a02c7e4003802e48400160d0db80002d54d6c00060211b80040080489700c6188096626b5c024050d834002c147d7c000c0ce27c003008f155f0000348016313c800036597bf4006e1cd698001e84af540042080078d010708801c080059f01df40800614eddc005c,
  0x47948001203d964007c0800f59009fcc801a128608003a1fe6b4000608069df00046880421adaec00fc080460300150c8062266d0801620bb406700000480ae0801147005188821c1f8050004c0800a61471708801e0800e212a7674809029289c0050083365f000674838408017ff02159c808e24ca98003c028500000e070a1400040801c81049af4800c080b65700a62c80120f666000780800827112770800e0801fd303e26c806408086f5000d2c800202d4b80010080017509fee8c0660e3a0c004e080075701be40806801e1f0007c05ba280084234ab00048080051b00ab6081101ed040000a08095bd0010bc801a569ac80022080220302e6d480140800329004c6c801814a12404968ebdb0044c08098c3010d6880167c002c00080f4874001c08003d1080043f00af8d00141c68bc0082a5df98007a2716b4006a,
  0x800bfb5ee6b4801e0857a1300003080320800fbb00226c802e04bb70005604582c001c084ea5b00006c832c08120df00022480782d7d84007610000250800097300079000c0800ffd054a80807408009fd3f0598800a0bf07c002c938f8400283ea5c4005a08009770086e880d20809df100048c80260b66f800120800463080069d004205001808023c910424c807c35559c019408006b9069c7480b404645400a808004ff1a69548156058060002430e188002e080030137a4e480180800cf1001c148018081725b00036c806c08010031725b4809e189d58045a0800059080083303a6d5001a1bf5e0001008003ad0453c080120808ef70002c48006081b9c1000630805c51957800164ec084001a07e4180006080df370004ac801c080815f00075c82540e06a40016080015117eda080260800bb79958fc80048aed84006008157c100221480f608006b981af2081980a9c5000320423d4005a,
  0x80b687005838808a0800209c9147c802608018850066988052080a22300774c8062080667d003b90815029fa7000a6080201b000bf480200800ab500755c800610000df07746880900802a5f006f9880e8141228013408018c102f960800c06d138000a080b79500108c801e08135fd0005e880120801e3d00096c801a04b52000240835ea900006880580806b8010e080138b020a8481140802fd100a50c82303a01bc007c08000c101488c83c8da8c0c000a08000a308000fb030409007247f09400d809fc54000214a4f000281797c000b6080013908003b3017f75001c0800e4b0035c4805608079070133f080245e83b8004c0807133004a10802608074410021dc801026265c0018080019109b43c801a0801843004fc0803c080f547003d28800a2eb5c40032361c10000a09ed24007e02454000c80800209031b5082260800a6f00891c80a45e53ac005a0ce5e801cc737af00012,
  0x80050909fc58800c0356b00016083dc2b00006c801208051df0005a080a80802831000f90800cba9bb8000e08010030035ec802e0800059030fc0803e22b5ec00060805c8900384880340805d65002a30800808003c736db408054a2e5a800880800493047f888200080448300039880ca01ca7c002621f72800360840f4300020c800a9a31b802c40c7fe0008018fa60000a126204002004473400162f3ca000e0080267b080d208234048958012483b5f0003c0807991000858801e0813553001104800e08001852675e0803401d538000228cf3c02860800c6d511ba88104b2406000160c95f40020024a6c002e08040bd00ac98800c08003734b7080804a046d8c000a0803b7b0012d8806e0d5184002408085a50125d4800a7f9c20009020fb8000380801aa7056db08124031608021e0805ae500070482a408002abc9de848066,
  0xf83b80048080238301438880145eab6000240d95e80004824f700008080013708002cf01a90100220945e4002443524c012e0800a39004f48801602ef14003077b89c0020080a8fd00064480062137c00040080002b10fbc0806202fdec0012080044f4c9e38802204bbdc0062080094302f1b0800a0c1a040134695f3c009ab5b1e001dc0803b9b033c98805e0800d85004e9c8062080d855000128810c08000fb03345081760800d3f00721c80760f5f58006e114934015c0800f290409fc807c2c382c00180dead400240800557004734801a0804633000dc080467b5ebc002a0801c19000ea0816e0806c83004a7c8020a53fac00c60287c800240fe530001e01da44006c71457401660805293005910864409160c300003880b2080904f00108c801e080009508005b3020e9900080801ecb041bb880160800959089ff4801408000831114ac807e,
  0x8007cd0dd388807a0ed70400a8080fc59002bfc80d00802719032394804208008c3002190801401b6680088080031308004490150190020037cd800520800b230661bc813e11b698010abd9de403c0550fac0018080436900190c80520803e2902b5908006080055d119f04807208a7e0000e0378640016080b107005f28800e3b8ec400120ccb48006a081636d00131480780802d9d00138c802008013f32f09cc832232991000c608000530b67248002094780001e0fcf7400b40900ac0010116f040042081c1b70012a88026625d6c001004cadc000c0aebdc004a48baa000580804d410141f0803008003f1462030801e0800b890973ec817002af4c02ac08049df000f0480bea8c6600008080431f0007d080280774c0006c0808c170039d8803663966c015208000894616088046281bbc030025878c00722f83c800a8,
  0x8016bd09f4008186080085f061b74807808041cb0292648420225a3c000408015f7004a64805608039a100b510800a08005bf0aeb4c8006084bdc90000308032080033b0a808c802e0800d8d8540d0802c0484a8002e4cb9cc0054a191fc008c13c78c01b608030df04d4d0801c082a2800140db6500016376d1c00300e766c006e08029d50010188040575a78005a082e56700006c800608004b101e07880300aa6280020036f38001641654401a0080820900068c8022aab3c8002a174b1c001a08013df000f508034282168018c6f4290005608019310e4a3c816e08003a900863880e838de8801700800a819fad088058080085302362880f2080848300044c80460801d530054d8801210e7a400428082f000da08004fd20afdc801c11a33c007a15e770000619bee4002808020ab000804803e081bc91001dd880e40806db7006eb0819c,
  0x7c008017408074390022b0807243e8dc00da0801c4b067078806008015d71b2938802a0321f400220759c000620a7cbc011e080146b05bec0803c08001199dc9f8806601a16c008cd0e47c00340804c8d01b66c80440801bf70c538c800a27bbe0002a0aa5bc003e02f290021c080c3470028e880060459ac000a0800a8b00c558808c35d22000f0080100304754084922997bc008405fe94000c10f21c000a05ec380024349fe0005a082fbb70000b4804809bb74003e263f6000400779a0000c080745d00c288804e08012af00110480364fbe4000420800287016014810813683c000c080166f0029c48024084da7d0000b4801e08006b9bc007081ac02d6e800042a00900038080d141000a4080a618461400440824b0f0007fc803a08001d347e93880660823fb100020480da080003d44798880de081ea57000194801e,
  0x80ae6b003e64814a0800aab5b7ec8833c080044302922083ce08cc0e300001c800a1f7df0003c2dff18001403041000123f0544001602e74000381deb10007001d550000808010f10a88e0800405a6d8000e08473cf000074806050e56400120800da323a308809c08006fd3ed7608034040128015c27168000e01a2240003008021a1004420800c07ad3800340801f490b0b2080d2bbc6a4001e080003b08003c706600100ce02876c0012080401b0582408034bb23a800860820207000454801c080098528b714806603af3800cc0d425000d4031cb8003c080009701a9f0804e08aece300002c82ca080a0b5002de08198081ac3300037080ac080220302f3b880a21076ac00180800ae5013f448050080384b00362c804008107ab002d0c802a080b381001fb0802403fa98000808030a30007188090063ce80010080b3e3005388816a0369ac0076,
  0x802c23004fe0801a0800dc9057e548058ab43bc001808007791c4f048030a4fc7c00480800d3d001b0c80060687f0002c080b885000178800608006cd012adc80a6080968f000720804250b194006202d098004c86064000c20805afd00318481600803cdf017cdc8030402f9c002a08006a10135d8800e080052915257c80464afbe000aa95ea6c01e0a2f7fc01e00800b9300218c846e11c690001608006117b4bfc80200829b07000724801e082b0db000068801c0800049945ed080300355b0000c080944b002d78805408004550066f080380800269080044900fa01000a08004bd006d74800c0803b9b00324c800c0801aad1f821c804a0870feb0000b8802202924400780837ea30002c48006079de8003c062730000c080062300bb0880660804f6d00048c802602a1c0012c080d9b5001ec8803606164c00180800b0337f5d4800408025070063fc803e6c1828004696d29c00a8,
  0x80804100cc7c804c04554c004813ae8c00120839a870004b0802001ea70001c08007130ae1c880360800b890016ec804e08006115919908024188ce8002a022f7400de0805db9006d6880560d312c002e08ee30000e08055fd00421c804803253c001c0a6cf6500000c8098080044500463c80ea08000e308001df10541900ee08005092709b481c40800cc7004b4c8006ba5068006408011810260708048664b00001214c36400ae0800fbb009480800e7fd1dc006607cc1801028bfa0c032a0801edd0697c080540800a31003998803017469800040802ccf000e70801497a7b8004c02c3d00036080016700defc80960800f31001a2880963b850c001e081e4f3000ab0801801ddc000fe5c5eac041a08013570127908028080003d08002810cdbc1001e0800259133be4801e0800233080044900b809001e062334002a08000e5080038b012a090068080018d09f1a8808e08013492e1f948036,
  0x733fd0010008000bf1810b08006080071fc197c4807808020c3000dd4801808013f3003984801408ac55b00003480240801f4b00283c809030380c00b2b44890012e06435400603ac334005808160b100026480485b99ec00c20980fa700001080361ac66c00362b18780070021a08039c234cc001a401a7a801321f050c001408053b90140a4802808000b504aff4804a0a5bfb30000088060080060d01b48880b21412f4003803c3c40016029fb8001408080bd00f6e0802a88ef7c002408937a900004480048442cc009e0804e5f00a640807608026ad004f8c80680812eb1003e14800c52663c002e080001d080010f0a05f1003e02c66c008a080023b00848080d20800be9002bfc853a0800a8b016988800c08017e1006c70828c0404b8000808172810011a8802802b188000805f3d80018086b8b100003880280802bf9005e6880740800f43169b208042,
  0x80114702a34c80364312580022080cb03001d6480060808f59005568808c08005cb075610805a216f2c00161554f0000808000ef14f060807e1828dc00180800ab547cbac80360801877002488806c080329f03f430810208010f12b75fc800a08311470000d8802c1325c00082081883b00054c8096080063d161a3081700800515080074f0047910244026b3801ee0616b4036005450c00ae08051070038f0802e0800cfb001e6c800e13637800160805cdd002514800608002ab1e1680801408004433fd3d8802208025f900dd948056080a65d001e288082080020b032e7480180ccf3c0008080017b2467f480580807b1700030c800c08005150ad9348012080b8cd004d588030d3b228000c2621400090afd2e00036052c1400862738a8040802025800a84f1ab8000a0a9764004e472ae800120804faf0003248072538b900006080215f005c64802424c27c0086,
  0x1381a800780665d8009008068bd00026882d64ccae4002408171310001f4813e0800c733d3648800424d800006601ac0400320803ee700ee1080400812cdf001a70802a0808f2300bc34801e0806b95004ec08036081d2c0080080025904505c81720316b00038110f00000a08ba09700009c802a080013d08001850334c9008a083648b00024c800c0292d4004e088e68500003080b008022030097d082ec08069970002e8800607cd04006608001510425408002085611f000184803408215f300024c80801700b4010c0803ebd0007448186080ac630011d0812619539c002c080f99d005fa4802a08000c730fef880180800c5b010d4880d008005d508005fb0034390038081cf9100012880160394a40020842534004801e7cc006a18bb6800300845887000048802a080016f06b1fc802003e77c006a21d560050c26c398002227e3dc003c080392f018324800873de34000c,
  0x3aff80024083e77d0000c0822a16adec00bed63770003c0807b19002dd8801e2b494c003c01a7b400020806fa3001f40801e0806e3b0060f4805e08b3c800a4080202900950080060830a6300007480b2080024b1930508030080008908000a748ce71000e0835599000434803c08b61c00f6303ef0018008002ef087d90804e1249b400a8aa3b9c0216082661b000148804e08000b51ae2348030080085d150374809413961400564cfd48001008005f307a238807808007510514c8800c13ff20006608007c900a1c480360e860800cc080257300411082f40c5c280108081169f0010f88044144d30000c0800b9b028eb8803a27ca2c003604213800720800c5b041e2c816e0800853007998801a020774002a01c270001e080307900efbc803a0800aab133da080682196d0001008012d1003b10815203b44c020a080015d08002410594e9000a0808d850048e4800e,
  0x5955a8001a41d3d400120c0d10006401fa280042089aee500005480423fae6000ea080041b06000c802408006fd089424801a01f8b0002805c580003c08023d502e248801e2ee99c021e06e35000600d067000ba08003050c398c82a4080010112e36480320804061001270821c58de2800a8053c680006140fa40010080413f00954c808a09f3d8007808023c511e4e8801807b078008a08010f101b9548036ce5998001e2f31e400260dc840001604cbb400f8080cb35000754802e81fb88002c0800ab50fc050803c0801f97000c9880880eec98000ed5da44001c636bf4003081fabc002a080f0710001e0802aac8d8c00320801837001808802ac4169c01ea3aa58002d00800a9922d46081fa2153cc001805507c001c079f8c002408008230b840480145e38ac0046,
  0x808c9f003864807a080153702cba0803408026530b9178801a08001a50b85bc800a062eb0005608016db0011cc804e5f4d18002e274bcc008c0517cc002e08006b9183e2880620822091000d0480b20494d003aa2fd2d4001e090cae100002082d008d8b51000040815608008ef004de4805e0f28f80012081c9c0002080254f004f70803008001158bf6708016080010d0347f4801e08000c708001330190f9001e0808b5700066c80b4080276d04406480902e4f34000e2e5218003a0806dcd0044ac800c8cf31c0008080031d0201ac802208023b105c4a880627f6024001e0803fbf01e928801621efc400127216980060258df800c208449e7000134800a14148001e208005cf00322c8018080078b048ee48006080664d00298082860802ce10202ec80bc3f9874004634f29000380800859198400804e0af184014899fc3c0072395af0000e34cd540046,
  0x8006530054b080780800c91097d6080361ef40400220836f3700057080200805435000af0806c08009591515988024da707000b808008e93344a0806602aef4000208013eb031810802a08006ad0265cc8028c26de4018e0800d8b001a3081ae4b27fc000208010fd01b89080b808030d100360080026c424c00ae2683a0000408002a1b231e882c608031910007f48286082e5d900060080060a6fa4004401f9c4003608000590e7700800a1c4394001202bae8001219fd1c002a0804561005af0801e03780c00208642d4001608045d90062b8804419fee00028080025708005b300e071010a0800107d3a2cc81b00800125293f7482d067b8440046083a4510000f08008081d00f0007608010080013751f300805648969400be06c22800da2a1f0400700893a5700003c80e0080061104339c80ee03d1b8011435da80007e0815b47000e1c80140806df70038b48004,
  0x8002330cb818800a080ecd7000d5c804808240190004a480140c197e90000048046084ab81000120802a0800083078e1c805a0800f5903e2088008131ee8004c0800dcd58173080024ec53c00be3b367000a82995e0005406cd98005a073f2c008008000ad01930c843201d66000f401a8f80146080233300083c804e0881665000070834e0875fb30000ac802a927020000a087702d00003c800c08000bf84eed4803e0800f4f3801c880120ecec4000a080006507d940802a08018a700282c8044083019f00020c802408201790007b48010080002905d7448012080ffc7003e28806208070c700d0ac801c641d5400020637b800220801fff011de4809c08cc94008097e57400040a832400a808006f7021ad48068081b14f00153480e20d40d0039c080001714e51880120806f9d01709483660901ac50000188008964d0800649f957000440802821004ef8800a0801b730021b48002,
  0xcd90000dc02827800540800c83028da0800c0803f37052e78802c0803d330011f080700800083022dd08036813ec400360c12d802b2081307f00024c803615640800b408000670c45c0804e02e02c026a0801e2503dbf0808662bd540006080044501200880180820bcd000098806c91b59001120a0edc300000c804a1bdcb800161b27cc02e80988740006081241b0000f08044038ca800240821b7500016080763c8ab4006c08003e50042cc803e080115f01a8a080120800bcf044d7c800c0858feb0000c4804802a2a4001e08001df00e8e880240856af700005080220800b2d0a910480784284540078071d84002441e34400b60816997000428801208c81a1000014806c36161c007c0802a5f01c61480200800089080504844808001f70322bc800e0824463000338801c6db36000f808021f5018f10806c2410480294510e3000ea01d4440012,
  0x28c0d0003606c074001c0cd0440132083e4cd000378812e035a5c03e81acdcc001e08002f93152408014080016108001b101c0490004080012544d330800808003130d370080160f3e04003c08028df000e7c80440800a97002c14802a04478000362ac7ac004c0806697001a64800e080a6910003e0820e081014b00348c809e0f743800f60800e2f00cbec807e0803aa90013a08004080775f0005e8801e0ebe5400a208468df000078801843ba38007e33a0a400500804e370382fc803608001d308004b10121a100e41de07804180800313049f98806c5cb1d0000e08003cb00b42c8010080109d211e6c80360800061080006b085c99003807a7b8004c08023590b562080360800f4700b49c80f2055af0005a198e6c03ca08041330007f8800807c2c8007e08d4c6b00005c800608002e704ebb0804e214e340066923998000a080110b04d4cc8008dd49dc009608000c101a908803c,
  0x80c6eb000c308036082112b00108c80300480fc008c080b91b0089d4805208007c30059e8800618072c000c0800607a669d480141c402400460808af5001d70804204215c000c080b32d000c6c801402f0bc005e080002f08001f3055771008668be7c0022080116f0dbc00806208096c1000794812a081b3ef000468802408007451b90608072080023b012474806603cc30011c0993f80378080109d06a5f880be080047f0dd4cc806608388000f808049e10456d0823208016f900539480500847be500019c806a080063d00eda88020030f0800100805671000408803e08002d73e43ec8040080701900bbd4800e0800d81030bc0805408119050034d8808203a7f400261b08c8005408a74f5000020804c081855f0007f88030080015b03bd188020aecec8009a0801933001404805408073210012b4809625e7e00066080014b053fac802a58344000069193ec02305c7f7c0082081b5bd0000908110,
  0xb2126800c208016bd1682fc82f2094f123000030800e0805bfd000fac800a0800107054180c03008000711def20800c080463902a4c88002888f8c0010046a64000231996000960800ffd01c47480d20802cff09a45080be080254302dda4802a080263f09444080e40a7028035a080002f080006510e30d009e06d738002a05a1cc0018087b1e10000c480b20e8f2000080800eef00a370802a035ddc000a08009ad0494b8801a08113650022fc801008040eb002eec801a08022bd00082080220800b4701d5448044082b10500082481906c99fc018e0801fa5034b9881380a665190000088088080206500364880540813a99003030801a091534000a12cc18005a039a7401b2339e30003abc68440018080567500c144800e088330001e03355c002a080044300e240801c080009d0a71a8804a08001cf01369484fe08000e9048238801677c37c001a1ac918001e67b35c0016,
  0x80028701fee4803008000c503bb1480780800e7108b8e4805a08629090000788078080006b023118801208011a5057b4c800c0dec9c00360876f00068080095f01ba0080a2517b74008405a9340034374d0c012091860c00260802c69013c4080540844ce900012880300805cd701ef588016123f0c004208125ad002e68804a0800bf5027eb4808203aef00054080cf4d000558802a08002d717b254801803be4400240803611000834802608001014d347080ac08009e30c7218817608002590086b48600080534700035c8016080008b080041902afc1003c080052f008e98800608007ed006a148014081599700023c801808086ef007934801c083d7d500030c804412547c0016051f1800300803b9b00ed18804a9390ec002e1064e8005627a19c00ee122ca000120801ec517eddc8096295770002009f6507000010801c0802b3f05abb8802c06e6800064111738005608fe6c00fa,
  0x8004c10086c0800608002410082fc8052048d50002c0800b9900b73880400800a75442ba880144def3000340901c80054180000b3a3800809c0801871000bb880e00801c81006ea88190084a5b1000378801e0809b770008dc800e105a70001e090224006608038cf03f09881bc09d60390000108450135b900034080015d50485880787fc8a8005a03a05c004808b43fd000084804815e364001808676c002408001df053d24800e0612d0000a080058f1443fc80b61e90b0000c080387d00ef7880e20801ef7001404811c08015bb05052480280955c6f00000c80445a5a14008a01d870020a08018ad01c4e48046080009d0800175247c5100809824f00048080891b00050080c00800dfd146380801694b93c003006b6c40012570d50001213236c00900e6bbc00c0080fe1d00363c80120801a170076c8816a0800a9300410c805a080058f002a2083f0080092b0df280800a,
  0x8011d700ca7480605f8e6c0404a5abec000a08001c1040068803c08006fbb13ab080c2123634001208007518992e8801c0800119045570800c0800fa1007a5880d208004d5070bfc813a080254302462080300803565006d4080160315540006083a38700007880180805f11013ff880560801efd000c94806c08011150627ec801635c2080026036bfc00100800e3500afbc821808008f902379480a80800955003a7c80520800b7b06b5f880480800dd300b6e8800c04aa3000144221c80004076740006698db04001e7f5cd801204a1a380002080810d0170fc801e01bf0800f40802d710bce5081d6080146b11dbd48198044aec01380802b6d0185848114b2d5f400160800b47008c70802a1287b4002c05d89c001008061090006b482b8050e7401020f65d0001408092e7005cd8802408004c73e8d00808808000590ef970801290141c0084080107b1092e48002,
  0xc9338400388886dc00180802e25034a5c800a08055270256b0807e08030710035ac835408003fd00d4ac817408001a30088ec80720606c0001a0da414003608086630061608024080195b05fa38804e26218c004208004bd08e25880485218b8002a020b0400526aca10001a080075501f414801206b9080018080661d008c48802e7c48bc0054081b17900114c80080800529126254803a0217e0002006892000783362b0006414c148003e08035ef02bc0c8042080166f001f48801008017b900550880600800c6d07a6e88110080041900405880e8697d58024e080015d00d894805e080004308001a307500101c407802801120317ac003892974400e4080405d00e834823e1f58a0003c0800fb500d6f8805c08016cf0a067080300800b8900b3508028081875d0008408002b0ebd40024085360300033480040800fa3002f7c801a9118d8003c0802911001540805e,
  0x80898100073880260803d9d015f64804c0804a5700845480380801529006c04807c8f664c012608001af0418b080c80e512000300800097131f00803a082557f0000cc800c08059ed005c1c8018139194003c0800e17014ea4801409cebc0036215df8005e0d2a5c00b639d7f0044897f6800020026ec00318080ff8b001bb0800608000e90163b4801608008bf001a588012080040f0da91c800e080534b01bda88012074044022e0800463319e5880300b6fd8001008000b308000c70a7839006208001a314cdac802a183280002203cad40018080004f080009708de4d000601dd00001408004c100846880900fcc68001609b416900000c806c8eba8c000605bf0800020800cb9008a5c801c080c4f10023c4800c08016971091f48072080003d081090800604437c0084080051103495c816e080018505358080060800223015294800e106bc800160415140036088290f0000c082ee,
  0x346bb40012080020b0095108012080288100969c80020800647c514a88082093e64900003c803c080022d0ee6ec8050b8ad4400300801b7f0023bc8016728b20002a09d5e1700000c8330086c94004a0802a01000a488006080a907000dc480180800cb5002a74804605c31001325d21e400380999e8300001c85220806557004798806a0a2c0c0006080008908000ad083fb9000e0a3394002e08037a900816080360805b97015b7c80681a897c00183ec324001e08055850016d880280803d75001908801203375c005c13925c0232080144d0019f8807e0800d1f01845c80fe09dbf8500001080e2080006b1486748008019ea4000c3a7b04003a086d603000150803c0801bd709c2b88002080836f00afb48082080001d080038b0e23b100260867ff900009482c80800f2900657c8126c78a9801b202aacc01500800511020c5c803a381270002608294670008d4800c0824cc008407d16400be,
  0x80160f01ee10814c0270c802d6080157d00b1ec8232021c78017c3e3b9000300811e1b00259080040810549004bd8804204af340036043ed8000c08004cd0165c0800eae217c002e0808cab009a98803208001fd3c02ec80060820c1b00110880040800bcf8e42b080302d0d500038080336b070880800a7aee540014b2e5a40010a115dc002406183c00180801ce10fc3fc80060800755004ce0803211fd6400482cf26c00100800067080013906ab3d002a0804efb00034880620fde4c001003f57c00120390f0004208007bb0e65bc802a345af80018d70388006005a25802600803aeb0043e885e81c12b800d008013ed0a24c88006080a2f700672c804a04d66800340803cf7003ed08018080037303120080740b6a580004269910001e0800293028e548008031f1c004c0952bc001a0805f6301c988802408000c50cf710808e,
  0x80201115399880cc080ab01000e9080ee02e80c0528080059310164c816e082a9e9000978800c0800463c83bb08002a12384002e026370006801c0a000460807033000e6480a2041f100032041ac40012154e58000c0805f5700175080948bf8d800f206b00c000608000e9080032904edb9002202151c0092080011504ec50804008001eb01d310805608079070003d48030986cd40036080042586c668800c0201e000ea08142bb002f3c820e080013d42c81082c618f6ec000a0800f4f003d50802408004c705ea8880980cbd380088081528025a3cadfc000a0802c390016808012080285b0014ac8048a3929c002a080017f18a5a880c80800e4b07a7f8801c08001b101e690801808001bb0800359019681000e08190cf000ddc804806697c004e08018ad008438806408002090107d0801a044e4c00d808005d503ce9c812609e14000b80801d5d0015f0805008025d90017b08070,
  0x14e230001284a0440002085ec800281113780006082b073000864802a0801a030d58b8810e0ec69403e6081a42b001610804c08019511779a8805422f0500186089cac006602050800620cd96400cc141854003a080005308000ad04d509010e4eb754000208006fd0032a8802808050d5000d68800208003d703a8748004042f24000e030f5000060801a2d01355c80cc080082700837480a80802291009fc4801c027774000203160001b60894ec700005c839a033ae0002608097cd0001e4818c1856fc0046080002508007bb06039100301dcfd0006caa39580002080025100721c82b801e4dc000a079410003c08335210000a8803c265a4000560800f25001fac801c0d595400060838d07000450804a75b744000a68e068007e0802acd06120c805607a480005a0e70940004a87cec00060324780038,
  0x8015650034cc80700e1f3c000e39b7f8003c080006108001e7200781009606df7c00540803437000f2c8028041a0c00388172a400300809ce300352c805208000a7026ad8827c0c9bd0003cb67768000e02210c000602b75000480800d210092c08060047000000a01e81c000601a8e000800801085065f60815013ce40028e0804c07003a7c804808ce755000034802202901000481a2d400008d13cf000fa080555b0012e480780bafe400b0222e0c042c0b71fc00240800de5001a448010080011508003f1034d1d003016a34c005a08000a7080013d035aa90030080040f083838800801acd8002807bf78005c0800067080023b03142100040830e2d0007388042022a4c002a0802ce9002340803c0800097080013359b18900128e77cc001e08005930035e8803208000950608ec80221329c000600800049071700802c08000c108001eb038bd900041f87200018,
  0x8014e703611480080804fb7000b44804687b49000981a266000480801db30ace50803a08030c70048e480020f28180046026de400060800581019080802c08039a10109a88076080205f14e07480c63a6b30003208040a90015c480fa27dcc800b61c0f0c02940856f2900008c80b81b693c00080808c1d0051d4801e081d15b00068880100815d490000a8800e080a03f00d67c8186364cc0025e08021fb10243480280800fa3204bc4803e081636d00066880700d1928002076bec8006c084949f000040803c42dd780076081c0e1001644802a2696b8002a08001c94938548008034f84004601c1e8005c080009502d0e0807c1851a8010e802e0c01c808369b300039c813a9d0898003c080052701805080341896d80170081d0750017a8805e28d5ec006ccb037c00a4047c2c002e02e77001ce022dac015c08002c5010b6c8044,
  0xaeec30006a08b5fc000e08000b3014fc080a25007bc01c208001b7080030101119902c408074b101bdd0802255b3fc0014081bc370000ec802e08003b96aa7a880180801d7d009c78808008014e3002648833c22730000240bcde8000a0cc7d400240801e8f001be4800c080189d001344801208001a507b66080480802fe700099080240537a80006325a7c002408042c50016bc8084b5356c00c00800185028d4c80060802903001fe0803c0800ae7002e6880f20807b350016dc80e4080028300e61481c008006ad206094801808005ab021dbc803e13bc500028085c899000240802c0803091002128806a269acc009006c5940036779718004e0b985c003008b0e8d0000848020d492840016080010d87cae08050b041000024080c10100027880ca08005110ee7dc804e082db8027c080326b00057080ce08000c704847c8360093964018a0800c6106b1608038027d1000e2,
  0x80008b19cd28800ebc0144001e36c9b0001e0800185080032b0508050024080050901deac802a0c88280052d265c4001e08001cd080036d018af90074309490003a0807d1b004134802a0800455003b888050036128008e082a0bb00045c81140804357019b8480603c7df40008117fdc00300800517005b7c80481e6614001608028ed0581e8801a06550400300800241080033b017ec5007e08002a521c748801e0800d3f01078c8072049288005a024c7c00ae09b0a8003a16f9a403060843ed9000048809c61a940005c080d535000188800603d19c00b4036dac001608000bf030228811c0969ff70000108292080eccf002d84804808094630010ec8036038610002002a0d0002a080119b41eebc803c0802a2f0238e480660847111000038801808005290a3298804208031ed0450ac80240800407171b8c803a080056500fcd8800c08000610a6ef0805a080004f0800125038acd001410ea640012,
  0xa500800c408013bb0039008072080a5df001d6483fe4daee00118034cb00020281330004808022850504e0804c028a28000c3800003783c308002080db6700304c800a16b468002c08184c700020080c00809085000280804e03e65400043dbdec009e0802d490abfe0807208002410322648042080008b08000a7077949023e0f3f9c001208e1580032355b8c0006080132d1f34388078080032b13a6f88070086d7390001688144a4e95001200800755004f508096027564008a0800d2b31c1d081c4080013900baf880765c2bb400da08001cf05e618814e02436c005008072c7004f6c80160516c0001a08006b956881c80180804ffd030bbc80460801c331528b08092080103900314c804e08009230101b0800408024f7001548804e08012d130e1fc80440802a9d014c248024468af400963ef0b0007e055b04001e081f18d0002088184080252704c65084503056d000e4,
  0x801c9900840080784edf5000060800409009eac801402dc94005a0231b8004008028d90d32d88038032ac801d40800cb5003b9080ca05d5ac00660800b9908c6d0804408053950005c880780801c13044ea8800c080132730f760807634fa940036080016f19339880380e693800d008046cf01045880540802065003bd0801a080659302390c8016286590000c5787d8001e034e0c00560805ba30072d0804c0800049080010f04258900da11162c05d008004c102c86c8034086703700006c80421964b800560802ba50099a48054080b2630031b480220d5e4000201431800004a979e80024080011b23b9b0801e7c4c9400ae0801ab901af588036825894007802de340048080094d00303c820c0801933000a8480160800f430f8c288020076448006a08013490025d4800e0800e270031e8801c3e7600001e080440b007134800e1c71f800600aa3980030,
  0x2643c002c09b452500001c802a080222b00fbc880220800283129dd480320748a0000a081ac1500009c802403d65c003208020ef008ae0864e08012310803ec80400804e7900048c807e080090500cb288048080114700c558803c080015b080018501ef01000808002f908004c700e891001e3ac73c00462e3758001e032cc400900800b93005544804819e17400420801ff300bfb8806e29b90400123d93180034080161905f91080200812947002590801e5114e4000608016a9003b98801608000c701926c809808026f500179c8198080074f00ac948340080015b012684842e08347630001a08030080005302e4008040084c45100018080180800115010a7080140b5b88000cd05f70003001e9700070083cbad0000f0807a08109570007f480580800de7004f74803c080009d08000bf016a95001e08012cd0b227880545bdaf0000801dbc000580800097043ad0802a08044fb00135c805a081c83d0001088008080080fdd6968807c,
  0x800ae73cad108038089cfdf000020803c963f28001e1f207c00300830cfb000074802408019db001ab480900ac0f4000a08069bb00891080326e7c3400600fa36400720801cf302bc58808a42e3fc00960800083080028d051f6900f0080025908e5f880de0e182c007608021e901af4080200800f4312c380800a08213830001bc803c2b518c009208008ef004df080109c033000060805045000e4c8018477d8c008a0801ec108b7a0817a080671f0043bc806e0801fb501a81080127bcd3c00540821c850000ac84120800259008a6081860800c1101b234812008005111ba0d480448b9b4c005840b114000e67c10000162a8784000e622e28014408065000c00800bcb5b68d0802e75d44c00023e257000420802f75011854800a080035b0099188006080041b0043a48036080004f16d3408090390ba0002a03e12400540a5a5c006e0806139007ad8800a,
  0xc92640002647cd800c60c802e300000480060800119131800803c18041800362b658c0010829824002608135d7000c50801e0808cab00269c80420800e7d00be10802a2f533c001e080016f0ae920804008004d5007e60802480e78800360802c3900075c803601ee4000a4020998036402b4d0017add1a2c003897bcbc0018452c14000489a7d400b60d3eb8003c08087f7008330807208010c10467cc802e08049b5005d908018080064d014f40802ab33f1c03ba082027f000498801a0360ec002a08091c10001d080768dee7400ea584a900038a82140000c081868000c080a6cf0068f0801c0800bdd0022f88006080008b080013d3e889d001a0830581000818800627e05c010e0800af30212f0801c0801ee3003078808c080629b0004a083d6277284013816512c001a0800959295790803c2bf23800420800e710028948022,
  0x183d50000c119b6800120800851005ba4810e080363b000528806c080136912e40080320800257011cb48084130c04001608017bf0d6cc88026080089f0ee4bc800402e53c00140800283b1c854800608077b900a460803c12036800280800115013128800c789300003808018f50194308070080009d08000e30f591101340801525063aa880820800151013884805c0800eb901fbbc8334080491f02a7ec800e02b348006c0846cf7000070800a09c9fc013418d8640082080010d08caf0802cd1d4d8003c08001fd08006ad00a6610042080021d11a09480ac04a60401143fb274004205c3580008031d1800345acba0008a86f34c00020208b800420ecdec000c0801c4b016b2c803cabf40c002e08020110042a88036080019908001fd01fb85002408060df00a7348002080079f023aa080e41858e800e87baf9805becba08400180e9d2403240806d7b0026c4803c,
  0x80661d01a7f0803608029d50039548002028f600046080c1db00044480440846b6b00019c8046069d80000c080416b0008b8805408237290009c08018547dd00050674e10008e08079ab0004d48060cfdadc0044d614a4057408002d7012dec800e0802dd3086578802e2417ac010a843ed80018080008b080025f038cf9026a3e6d34001c080024b2724b480080800c255d6adc805e08001c907e1b080080800cb900820080228079e40024080007f0236f4801475b14c0082080476f002238800e1282b400d00815c7d001074801a096a480070ad09580032080006757cf74803a027d20001a01a0fc005e2d6f300036a03dac0030080001f08000ad71820d0002094c60003a01af7c002a6a33c8008008003ad2860b881b60bd6ec500000483c4080689f000f2480847109f40056170c50003c0be5280028080015b012a98801e825dd4001e,
  0x8014e7000ef4809808005d500376480040237fc0012222fa80042191e4400902c628c0056080a021005ff880160800509018b6480fc0802c7700488482fa0805c470014d081683795000086721624004208002d70436d0834e4596ec0094080082965394c80240906fc000e08000bf0deb38800a08022250011c480062c686800080e3b580034d82d30001a171e84008e0800557033960809e5f963c000a080077936e610800e4a0494001801ba0c00900859a4d000194800c032e7c00400802659050ea4800c409a340020082017700028480661d1e18002408072e3000e6082ce52023c02704328f4046a6f0c10007608025cf04734c800213b9a000304484000018085d5a5000110800a135b34001a0459e8000404f680005a95e4dc00f81e2464001601f7d0003808289810006408058,
  0x1db7c003a08013f30ae9c0800e17beec001809c17c00821fb570001405f2d8009008001a30274188012114e14002868928c00620805bfd0061f0800c15f9c8004e0801b410cff2c803c0800eb100349c81080749ec006a0332a0013a03dba401ba04780801800848007000048800241ce7c001e14e768000a06c87c00080800eb70cae8c80961b2ba800ac126330016201df940008080071f8e6fb48094080059905643c8066465f4802b2bc94fc003e028ec8003a10be4c0014081fb5f001834804e04ac90003a080069d003e3480861a3b10004e01f874001e08008ad03edc880160800ae50051b48044080010f5729fc80cc0800ce300156480182ae7f4009011f98c00de080055d303d00816e080263f000eec804e08011fb15c9e8809c1d3b9000100800d1f016ad0800e0984440040,
  0x800185080035f014af1000c29cf280038478af80168031e2800220800d0f017fdc8134080030100c1fc81e42a0bf4003c080160f01de2c80300802b3d000c9c8024041754004a0801da700f49082fa08a77a700007481d40800ce5001afc802808002b37a6a6c80d407b2ec00100802e3f001f2c800c080235906d4048006080ee73001de8803605e44c000c04c05c008008007453617ec801c081402f0000b4801e080d5910079e08030080f03500300080a2080002b09ad94805008001eb00c10c8046080229101833080180d10a00030080157f014700805c07fc78003c08016c3006eb0802e08310430005648026345b0800041648e0001aaa5c54000a080023319be88800c0800133080016f00fb4100540801b4f00c708800808006850169788304036c00015ca3fde800420801ecb0452c482be0cd84800c0080064700883882280802e9d0b3a18800e08006a3024cdc800c0801345001874804008006077c82348008,
  0x809feb00026c82f80831f0d0000b4801e084c3a90000788008022f28003665cca4000a1d26380074080008b01d050811208000b508002a1139ced025e0800119080059f01a43103c20802cb300323c8012082b64f000238800a2d8b14002c7dee64000c08003475ca49c80120802c4100acc080480801357004db0806a0a7904001e721320000e17631400125de4a0000c091fd8000a0806ddb000cb480300802f0b000e048038080801d001204802a01ba30004e0ea4b40028080036d02f7b48078080bb4f000f5481ce14b7e8042e08036530763f48082120228028e7b1284002c0800dcd01d28480060edb78008a0c5e323000004802e770868005a0805f7700237c801a080690b013760804e080c811000614801e08003a10ebbc8800601fd6c000c052c4c008208002dd080065b005be1009809fb4fd00001080ac080891b0006a8801808000e9080010d035029002c080038f08004a9005ef10060080136d0010f08070,
  0x254684022008049e701256482781d072c002208075fb0040988044080018504dab080240f4f1800b867cab800e40800cc70040b0800209d754003a0a9998000e080001f48b9ec805408b125300001c80220a75b000621683ac0156080048b3e6c8080ac0800fbb01ab688044b8a0e00082081423d00020480560806f8f0002b0803634d64400dc602ed400e4080010f12fbc48026354748000c5bc8e00036088c58b000034809c0801517059704801cb5475402d608002dd009fa88074032ff0001e0963d4007801d86c0118080065501647c818e08002f500d2b880280824d91000f18809008003df01f6c88008086a81d0000c88004332550006c03ba4800f6080100f00162c80c208003f5008a58804c082db1b000390800e482e9c00340801ae300b04c806806790c00a20800551037028804e5dd73c005e08004250e0be080029ad45c0024,
  0x81792d000160800a0c4b24001a08145df0000b88088082880d000348804a04e914000a268b60003808095b900fb9080ae08437630000bc8090080883d00397c80100800f0d003144805608008f5580d1880a808019ed023ab8800615effc006a0804043021d6880549de7b0000608004d5004e0c803c081b3d900012c801408079f7000ba4800c09804db00001c80fc15326c024a08001af01ba8084d08024e00028dde4d0002a0800b5d0a9aac807408000a71a543c801c0800d8d023754800c080b0410048e480b40802d3b000b04804a06ff58000404aa00001808001fd012f30803e0490dc000a0977400008164c900016080637d00420c809277d3a0006c0800161222bc8808408014990ece00801206f314009a0efb38002a111f24007209020cb000030807a08016eb03cbcc81fc08006c500507c80180801bd700708c80b60270f800a008013ed0031f8807e036aec00e0,
  0x80025f023418801808011e70016c88054334c50008c0961d8001608016af0025ec815e082e41b00011082e0080004924879082a60802bfd003924800e080011500ff888030092eef1000028805208007ed02a5048008041f8c005a08003a900488080780801b4f0027b0800c087b08000c08001073f93e0809a0e652c00140a48b400520d8ae0004e09aeb9d00000c802c08004d50a3f24817808012411a865c802a08036590070f8805a0800191989acc800c01eaa40080db112c007008001cf34fca4813e0800d213273008090080760300396080504a734000360802db308df8c80240805eb70007b4802808002a521fc6c801a0800d03004bc8806c084880b0001d080480805f5d000460801c0882c750000a8800608000df02553c800e08016f725874080660220c40336357c8800340802ba9001560836601be1c00260805f350052e8801c080580f003b10806880d8800024974ac8001cb37c000050,
  0x8002230a1e508008050180005216b1ec002008e9e4003a08004b1a9ada880020a3774001c0803167000a14808a080023b0d7ef8803808042b5007958800a08050d5001614800ea738580010080064700e3b881680800f4d044d788596019ffc027a0d7b98004818b8980014080095f00e5108012080002f0ed64480480800761003764807810ab940076080013d0d2ae080742d2d9800060858f4001c0868eff0001d4801a08008db05c38080102a04e0000c122b08004208020270859d480a208001a501068080440806c0500acb8804008000ad3b09888008080029500b01882da415dac00360800959017418800608099bf00029480200800509024d3c80100801c4b003fb4802408001e7037fec82c01cae340240163624004c11d744002a096754b000018802601f9dc008424b884007e08001f3009e088004080eb39000210801408016e517a008804e020c240022,
  0x80015d018f248048081d0f900008480240ad5ec007e08005ab011ac0824e0809f23001e4c821008005cf018e54824c02cb3c001e180a10001208003d701ddd480281d35a40020084594f0001cc801c1d6a6c0078081cde9001b9c81c4325dd4003608002b3852760803a0a0c2a300000c805008143c90022fc803a0800067080006b06a06900720801edd01281c8056080d0810017988016080bc230007d4807e23d7e000b639df3c00fa0800a3901644080a40800ad9001ee880300805461004d1881020804a57000d348018080080f03139c80b2080338301bd80801208269330004ec800c4272e4000c196494001201a4a8001e2369f40296290620021c080667d000ce8804c1f7f70004e39d4ac00720806b87000330807408005ab0cd2b8804608123dd00033c815e080017b00bda081c60808b0d004464805a0800167283c208024176508000208291650002bc80460beed8002c2e12f00010,
  0x802b5500a9bc8002ad1cb0002208006790022bc8006089ee79000060801a08008a50d63e480360805a770245008012209ca40070080281b00084c804437834c003a0357000026080013d66e014802208009eb1aea1082c67f0964011a080009508001f3145991001008006239c0450802608009ef00727c808e080cfc50004388098cf1438002e0800e350066cc80180802a8b0380dc80f2080ca7f001058802208c34c011008f744b00001482d46f7a040116080fd9f000290801627060c000eb40958002e41b2540074080003d08000530a832d00b40bd77c008e0800b93036cc0801e08058970065ac802621d29802b0080017b08eb1880e07efd180034340c500018080128f02d900800c080374f04837880680800151080028109bc99007e080cf6d000c44800a15871800080754a800060819a1b0000d480540315ac00220800c5f0bca0080300800b57096d2080360809a130003cc805007cbf40100,
  0xb459d8000c102f5000760534e400020801bf7074500801e080215f00084480060c49e8000408004070241b080120e6d8400145b5fa40022200000308000b5d8be2100440f06280078091aa800940803eff00078080b408000f1a12bd884a054780802c40800d4f04cc3080167faf4c0038080025907cf4c802a0c41e0004608892030000cc808c0a36dc001e0800871028e80800a07ea5c003c07548c000608038ff04c218802008018ad000ed8810608005d100afbc80240265ec00200800aed003b24800a08000e5341700800e08007b509d624800a023c10000608003b927900c805c0cddb40042080c6eb005b5880781896f8008e0805f33015b1c80501f787c0414809a4c005e08425c300037880540803bad00cc30805c02e5f8001201d404001c0807d75003cb4805a23b9c800a2081fb6500116484e0080576d009ccc802008035170517948028,
  0xdcb0e4003c0802c2f022734804208001b1369eb8808c48000028763bcc02e0497dc002628c4c8000a62856c003e0cccb8003424852000020807bfd0039dc80c6dda470005255fcec00540816a8900285c801a08dfc15000010804c0326b8005a324b64015837f7740024084b3a100015482a03eb864007802bd3c014a3219f800fc02b730002e9f9264001e08040b7001ba8804e08e05af0000548006080080f117bd0806808001f308004430079c10108cae1f0000a0816ff90001d4800642819000600800185dad3908062102fc4001c0801d950c527480184d1774009608029ab0083288012076b3c002a0804e17006a80819408077c50007d8811208005cb5c97b481e80d7a8c010e3e433802ac0828ea9000130812c0269d800a008005030bde588018083a295000408800c080005312cc30805a0800971a1e9ec805408006fb648e7c8056,
  0x8d1d9c00280805a290005ac801e0800b3f03522080200803775000a6080b40c4dc8002808000c108003cb0278e90030080098f03e118800801fc48001c036b400074080732b002d98806a080588d000564817c0ee19c00ca093f70500001882723ce474020a158b0001c20961d5f0000148156026c90001608297d70000cc80242d300c001e102de0000808022bd044b30804602a144005408494c500009c803008029a10774fc8018084c7f3000084804a186098000c080138100532080b2080e329002ff4801e083aa8f000600802003c8c0000a0be974009e0e7e90024a0800d870038c4802c090554002a08006df057710805e0800a7f00213c80240759540012083cd13000378802c081289b001790800c08025f704d1588010081eb2300052880b4080052f0179d0800208005c9016d7480de08005bf04ae908198158720009c0800089094bc8818a01e78c0048080c487000fe48018,
  0x8016af2d575c800a0805fd50050e8807e080c2ff0004d48060080782b013c2c805a06be680026079b2c004601d7c00002080014b00ad5c800c8304ac0012076480000a080009d08000c70276b5002a5c29f80048021c18010a080acf10003d4808e080063d010e4880ba08292030001748248080bc7700448c812a080001d0ff000811002a1a00376080045d0135e48066080f7cf001338800e119c6c003c0800e5741c03c8006134e5800340806a6701d3a0805c034dd80046080221b0c951c802609de80d000010801c039af8000e0800c9178e384803608020890026f0802a041cbc001c080052f06c57c800e0800101080015d021e49000a5205840002080138703ce90803c08078bf003668805e0844119000264802008003c7995354800a080017b33f4c8803e080ea6d00149c81a208000a308000a7015e2906740801bd90096208178080006503bf708054080025701a2088026080adf30009ec800a08059db01231880200e81d8001e,
  0x7888ac000c0806c770003ac800a79ac70000c08001010193f88024063ed00036b3502c008a1918b0000e08005cb028d14881c08002690ee6c4806c5335c4000a08003a900bb50801e09d05c001a404f0000a0082faa90006c080360800851002664801e0524e800660800599013b3c8018599ab4009e0bfd2000060802531012a5480040804d8300080480123d5d38001408017d5032780800c0803bc3009748804cb212b00060080082103eeb08030080015d080067900aa71002613621c0094080119b04ee0480720800ab50463f8801202bd7c003c01ded40030083e6a1000084801e120960002a35e74c00260801e0b007e80803408033f10108d886ba0b1624000610cab8001e73fefc002a081066d001068805a0804c67002a6c80f20802cb3002690800a6ae624003808a5be3000034801804fce40058ab0f5400f223b1480006,
  0x8085510011788024081da05000490803c4a50e8004608003df0acb24804208240d900007880120ab4d40060080a07900018c801408493a50000448030081caf9000094810ca54d1c01a408219230000b485a091b9b40072020ce8006809dafd9000008802a080972b00107c803608004cf004688805e08003b3360c2480380800aab001e7480941602b4003c08032cf0079d4804e081352b0003c08002080022d14456c80061656d0003c0802441063e188028080178d002028802a08001af0b5cd48044080a2c500d7ec80160221a0006ec895c4001c081a7af0001bc801e08041b7003030803e0803865000a3c87140839d400c008043bd0009bc809c0800f4f0058ac80340800509002c34800208004bd0046a8801009f498008c0807edf011d508162080174100c44c802808004cd2a1a0480060bd330004e3408fc000608174ef000108801205892c005a080169f04f170800c081c289001008800808125cb000e088006,
  0x6c068000a080024100cffc805408000f10800593016345003c080079fb58684805608027c1009b38800608001af0bf2fc805e0d4b5000561c3b94002abe7630002a21f794001e0b10e000784a58b000100800b990262508030080190005408004eb2aa99880141deea0002a25fe8c003a080246b006468801ebc8d9400240801ae3080c1c80c0038f04007a91282000de08009258aeee4805a077d10026833afe00018ddf2b00128b842a000700800aed663900800608015c100219c800e080655f002f388078080366d000638826a6ddd1402f8080556700e04c802a08000e9068f7080020800e5d001f1c803a3c5e08000225285c00469e09b800a4735e8000364fe94c00460801391109ff8801e0804fb7006264801e20000077654508062027f4c01600b7aec002408000890a03bc8078cf0294006808001af00b9cc8006,
  0x80147518ac988014080125300de10804c080004f080015b0a435900205e13a800120a9a740094447c54023626bbe00078d803d00010080047f003cf080780800af119afa080720805b870006b480560800d3d01bcb080161a1f5400080801459064064800a044ac0008a080030100771c86900801a5100767481fa87d9e800280803be3009258806e080062b1ff5ac80120800a4901d698800a4b5bd400302641d400180800509034a4c800608ae580068080438b001bb8806408007e103f000801a080017b04d4f4808408013271182c480e8102e04002c080300100086c800a04933800146aa8a0009c0800fa103006880646057600012080007f0800277051d150012080013d027fd8804a741244006c01fe740048084c4cf00004c800a02ad980092080056502e7fc808e090a39b000018801408001eb0684e080d80287b0045a08011a1000edc849a1000043080008b0676d900040802f4b0006008014,
  0xd14ec00821ab8d8001408001eb08001fd01ca910042080006b080016f0a3e4d00360800eb100c040804c0864a750000488044080041b059a20801e0809025000c2c801208004d5014b408016024b04004408eca8f0000148004061ca4002627e7b8007077bc98004463d4500070080006502adb0803208002dd051b84818608001f30800355029d81013e081fef700020c83ae2db498014e2100e400681a4fec001c0800061080017b20538d003c3712d400960805d67001c208068021d70013613b0fc0062088cdb50000e0801e1d7814001c0801d9901f2fc8018082257700096c80803b927c004684621000260801ce10045c4803c3d44ec0004080265906e5bc803002025c002608000a7081a888082170afc00a202781001e21c3a0c006c3b0b7c00b210000b516a850805422cae800e427cf0001a404fed800b0080031d0083088054030dd000ac,
  0x236f0003c0becd8002832aa980038082c4bf0000b8805e27a3ec010a080016f4c1d9880de080014b0f3584c0fc0804eb500d9dc8378080133702388482b0070b6c00c83557fc00160801471000f7880ea08003fd0a64c4800e0947a37000038800c08002a1d45d008004080013d00cb2880540800a7f039bd0804808002ab3f2dc0807a0835cc9000284801e606310001008002ef05e110800cb12da80018947e68004a01a79400167b94680002088dd3100007c800c08072190016cc80242dfadc0016074358002a519aa4004e03e29800320800ddb0133ac810004a334000c0810cff00012c81e809148c00ae035cc000240801b4f02970880ac080d7b100582083ea0802c6906200481d468a81c0014032cbc00120933b8004c1dd84000ba0a8714003e1223b000160dc0a4005008093b3000454800a263f10004a,
  0x8001cf07a17c80241f26dc006c0862ac700010c806c20aae40018081d7890008cc804e080056501fca88012033eb4000c0326e4008e71acc0008094b44000580801a69060090801408bfe2b0000288016080005303c1d4818208005d102063880220803ae100fc2480a808002d7006234800e080708d00140880180800e27031ac880401718b8028802ce98006e080015d0168dc82ec13254c000208d94510000508028080524b006540803e0802c4003ada29b0006e0803565004dbc80404a65a4004408041b701cf1c805808011c5019e24800ebb97e0003008004eb4415c0802ed034ac005c6b25ec02320808edb00d6688164081221100080080780b831000640801e890e5278842603adf400680805f11000ecc802825d964002408004eb00477c802a08000a30248408030884fa0002a3acddc0012023028012e0414dc000c0c598c0012,
  0xc781ac00fc0800665194dd4817208141b900013883c08aa24800e4080007f046b9080181693e0000e4de10c006408002e701a64c80060809b1d003ab0800e080586f00031c800608000a302aef880060e405c000c080277301c1cc8058080005303366c801222ad90019207b78c015e0801acf05393080180800eef003e0080040213a8000e0804f9100ad8c80600800cf7005edc800a08000ef080015101d3e90236027acc0100080004996245483c802017c004008004d5006594803e952fd00004080060d0a9f6880ba03f81c000e4252180046566b8c001a1ca578007606519c0038064984002a2e88f80004100006d1872008080080ffa9000d00803a080007f08002510e36ad00960800295035520802c871718000414a3000054080021d080022d05623901865575d4042008002cf1c32b4827c081510f00225c807e08007e10bb008802c6a9c400046056d6c002c,
  0x651ed403f0db26d400ee080010d08002f5043da10014080129700c7d88036080a3b700031c804208048cd0003e8803c0801e4f1125b080043ca8d800060801f5105661c800e09f8e00004133038005a01b4d4004808008e903519c81260801237074988808c0848719000110801c165c1800600800af10791b8800208032770019dc8054b65f8400060800445058480812c4e3e7800180801da50e7c5881a20800b931cf1f480bc09c7e3700001480360561b0001c08084e3000dc8808467155002ae080024b01642c818408003b974a35480b0236fbc006c083997100012480120800c5b1892f08018194c200006080098f7cc8ec80541d5f3c0004081702d0003b4801a08b3a9d00007080dc0800f0701b5e880301430280096080f7690002648020084486900025c813c080013700bf7c8002080b07d008cb08010251fd000480801b55001e0081347ff8f8000408074a70007b0812c55a7780062,
  0x3bf35c0012cd3598001c040c500020080011b0ebeb0807608014590d2414800201b9e0001c235f98002a081d07100083480de0800301049cf88062080501b00148c810e0800a3d069de882ee08001f700a58c84c80464d4009610ce20001c1c88580006080392f00093c800e02a7c00028cf74d0001a585b14002e080015bbcbc2080183d2e1000060800af319e84c803c0808819006dbc804270c218006cbb197000420801541002acc80321710f800407e7038003e0821b4b0000dc802a0a4438000a790ee4006ca05834000c222c6c001e080a13500193880300427980018d850580006743cf40036382b3000628a025c00e80800c5b004134815cba9804002a031d10002c080032b4330588006080094d011f9c80b2441a98007a0c9f7400a80fefa4009408008a500ba5481d0,
  0xad958002a6ab35400123e9e50008601c2ec00060800029080003b076b3940160327fc003ea783d0006c33c2d8001c080529d0014a080540800e71001878806c080004919fc2080a203d9ec000801affc024c1b66ec02b00abd44020c6b987c007e0808423004fc080100805789007b60807e0800fd90160bc8026080c15b0053388064080240b04983080240800d21001cf8814008003cb013228801c0808eff0002708014080a7290010e8803c01b0b0000648b9140090080b7d100185c800a080ea35002bb08012a17f840086080078b21ec808076161de40236060e9802fe0805d170003b4803008055b100c414802605cf800076083f4ed00006c80de0803ebf008778814c0c2cc00034081ed8d0001388032080417b02257c803a0dce00003201a53401ae0681c0000687d89c0032083d2230000b0801e0800e4b00268c802e0800133016ab88026,
  0x800ceb121024803002208400be080658d00042080140814a170002788054083835f0002b080460807ed300117c806e080004908da88801c06bc1000180465c0000e026ecc000c3d8164001e083b07700005080360812fd70000ec80100804289023eec804a080055d05def0806a125cdc003208143e100197880d23fda2c020a66acc0018c01ad280178b6af780230083b91500021881720804fa500171c80322c90900010b4b130000c080011901e5e8803008002cf988b188048052cc800f21f94cc0040080051b06263480aa08e390001ea29b24001808012d10017248058c62d0c0030037ac400c20803e050269b080c40631f8005c08026dd04ca908154080003b080010f06b239007a74c70401320486b003940800ad900166880180801d9900a7e8801e804084020c526a14009408009fd85fc8c801496521c00307e614c0016,
  0x38931c00020804de100bab8801e1d5204000a0802719003e5880020808e730001ac800c06f3dc002e08032cf029e50806c080058f002e988150080657d00d93881ca0800a3100ae1c842a08520450001b08066096b7c00a20a5ea00042048114005009542c002e0d0aa0001a088caa1000064802a082646d0001488010498fa800140a72f0002e100013727b8a4801ad30f4000ae0801f4900160c805e02fb08002c10427000a81d3800002a080016108001cd01726d00d039419400020801c730008a8803408090c1003c60801e13a3ac002635ca98000c080135d00f100812a080026501077c801208085e10062e8802c0809ce3004cf0806a080043f75fd8c8068082de030000ec800608008f500758084f080376003ba0ab83400c0029874003e281650008a08001b70098bc80304566d400342b2e4c006e6a2b3800160be0740008,
  0x3ced5400380c268c000408013ed016674800e08016e50025e8810608000597d265c809e25dad000480802da1084bc080520803481037ca480380801a1701b6f4803408072b3000f3c81860800b6f004f38806c080007113b2a082780802e2d00163080be086f4c016808057230047048026217ce8005e093f36900000c8012086488300007880020ffd54002a080023908004d500d1e1009a080007f1f85f48038cb88f400180802ce9006104801e41d190000c08000536a9e88800a0266c4002a081089d0001b08050080032b45faf0806006f01000a00260d0002c085f580030269dc8004e0bff6c01a80973dad00000c81f4cb5bac04b6080052f010648809c09130f9000040801e0804e67005ad4801c085adc00320eb9e8005208044fb00fccc807808008f536ba24806e08006470e9248800a39a98c0054098c1c002a058548001e080033d0e388c803c08013f9004434806c,
  0x8029750005b0803a0800c413fc1a4831e080137b0c3d8080020b741c00220803a31012bb8804a295fc4007c061a4c001a080b00500522881e008010c9010a38804c08120d7000ba0815e0805455005c8c80426d376000526258b400440800abd009efc80160810345000b5880202575a8001008000c58766a88020080390101bc088060085221300026880ae01aadc0172870df8003008033c101501883185b78080008080181307406880ea081c8af00019c8004daba94002a08045f500c918806c0800a49027cc081321c269c00d20ca1580012025e2400240267fc008c082b5d70001ac802a1ad2e000ae0804fb70101fc81300800617008f64801a080ee21001d908012179264001608000a3035ee080380800e3552283080480805eb7007820801e593e2400100ce6640038ce0a94005408002f5080035f02316500a20800821002198801c080742d012090803c270a080006,
  0x8259550002b4802401f52c003a082e2370000908068080337300106080600d7020000c0800e17011fa880820db81c00180800607002afc801a081ca4700032080120dfe74003c0806cf5007bdc821c0caf3c0154280d1c000c0800aa902682c801e0802bf9028b9080500800d13200d50800a08038210012848030054edc02a20f4fb801f2464d94007690c228005408018b3060480806c081808b002418805a079e3c00300800595389e5c805c080011503f28c80520a5048004202a39c001410f33400220808bfd003c488030080de77000708801403aac000be080018509a68c804408290570006dc80604c852c02800801ca50016d480e0080043f03f6bc80040805bf30145d48026080051501f7988040080c7f9000cd8809c526110003c080187d0205088008037a080022080221b001df4801e51faf800740800ceb0019c0800408009490616c880da080454900094c802a,
  0x80406d00173480086da87c00240802353005aec800a0801fb5036ca8810895b6f80408098238001e080072700576c80780800527008c6480180801dd713f91480c2080102b047df8805a08061b5018dac800c55ac44000a080635f000348806808008f5037138803008158c500134880ee0800871017214804e081a8ff0008a08236c9aa3c00220801723102db080020801d9f1229ec8066560b60001213d4a4000a0803c4f037b18801472b3c000180acf90009006d850001e441b6c012c03cfac002e1fb480000e081565b000d3c827c0cef9c00281d56ec001e085997d000060804a0bd63b700000480dc0803dab00096c82ae088238001c09b100003208000e3080010f0189a5001c080022301188c800c08001af0d170c801e26b950003c080153700355880441162f001661fcadc000ed229d801420fc18c01aa080025f04e750819e01e87c0014,
  0x808c7b0033d4807002e74c001e08009fd0047708120a8ed90006c0800e2f0206e8824c08024bb0f1c8083608e464000321b69d4000a0800d130ede288012080650b0004ec803e0800a57002408802408104b30000e08048080003d08001390d47b100dc08002ef01e9d8800e58e4940030081852700019c80462967300110045530001001a3100002080888500985c803007b32c005a1ba7380036130604004e080130d001190801e1a12a400660800b6f1fc19880ae080259300095c803c0802add00a46c805e08000b30400f882a80800dc7001dc883220812275000ccc80680802737023a948034080060d008304801815324c0006688ad0003008030b901e9f0803c51cc4800ec0803e8700052080540290c802da59145c00540804ed70082448048189384003205fd68000a080502903632480080802f11041f24801e08002d70474088012027f74000c0bad94001c,
  0x800869007d588002080315d002a44803401f134000c094cd3b00000c800e0800af300251880962fe714008801e1ec00e485fc5c01d408004cd009d448002080033b552248801c080010d0800281041a01000e0568cc000408076c0078677f4c002036220c0034081450700015c80665e4b080012080262700f4a48030d4088c0002082a18700007080a80809cf1001ea0805e0805efd0018cc803808008e13d9a8c801e05ba180016080491f0005ac80da5f9678003601cb040024082b6b10000dc809a0801145068490813e03c48c025aa22e4001f203a6f4004eb8b640004008075890002408044080015d00d20880a808001bb03171881447acea0001c08002f9008268801a080108513bdf4800401ad84003008000711babfc804e01eed00006080451300eba4801a03a930012c080ed6b0002f880a00524b8007a0805827000c0480520800bf5030f0080da,
  0xae7400124133cf8000c0803cf101ea20801e0800ec30015e4801245ac80004458a40802140800db704fd10818c02fb6800604a1468002c0875ba50001a080100800de508e3808008086198d0000708060080b7d3001370801008034a5007230801408c363700006880360800b99001844801008a42c00141b97dc002e0a58e8002c08002b39d5100800a03c26400380803a1301142c80640803161002454804a0800527048c208234024f3801b408054a9007fb081da3502a40006455df0000e63a21c012612ab58005210b7bc00140a94b4004cb08ca4006e30482800ea080078b008d948096080134500da6880101f72c8001408038e300ad2082100801bc500a18080040990c5700001880060d07c4001a080788b00a6788028024d98002401a220002615f95c00280800049080006d4e6475005a080448f0037b0810a178154045a,
  0x121b780008080094f00d258804c0804d6b02f250801a083a1b90000dc803c4c39ac004e46b328000c6ee970001c82c758006036d7580026080047f007ba481ce08f5ae5000010818c0800107080015b018539002a04e9dc001e09dcb1900000886ba080009d04a65c800608001c108002f500a6b90016205d9400063239100024080b82b00067880362588c40032080138b0522f88022941ebc00121646d0004a7732e4002802766c0036080006b2fbe00801840ac70002a19e3b4004a080026b00b94880ac080273701cc50806e029f5400b499901c001c08089cf005994803c8c142c001a1b56c80096081fcff0001e48010080003b62affc8048080ed5500018c804808059990009fc800e080015d135820801e0297bc013c08001df080074f00aa4d0042080064903400880aa81d814002859bcbc00127651e0004228713c001269d7e8047c,
  0x8000a708000e3024901000c06a2d8001e1ad774003c08002e309f2ac80b059510c00f60801f8501ca18806a01c85400500800c0b164b9481ba080025900a200805c080236b0019d8816608064670144b4833c080123700d3a48198081ec730008f4800c0800737040b3c800c08006070e6e1480120df9800012080033b049a94806e11ee800006082e115000074801219a590000a080063d0693b48032080006b08003a9048c5900d00807baf00214880f20f8194000a080007108001850615c1000203a57c0006c99b90005a2f989c004e08028d50006a08100080011901f56081b60822f370000e4832c080d4dd001604802401fc34000c560c1400340801d5d01eabc80d80417e4000e30c548002403cdc000220837c1f00006c801a08006110206488160080046301a6b882c4080038f25a580800c01d83800020800e7d00551c802209b7600002080677900808480340818b35000b64804208051a30012f0800c,
  0x8469bd0002ec80300db2cc003008bc0c002a1b6278003a3b018400205b309c001e0801d210009888048080599f011ae880280938e80006043e0c005c09644c002241f1c0001e18309c01a40800119568eb4822e0800c0703f360807407b4e8000c08065ff004f608066080107306badc80160802f050046988008081f1f9000868800a080015b780354800c0a4aa3300000c807e16521000300801f970094b0801ebbd2ec0038039b4400120800257056f00851608033830053ec8024ac696c0018080004f08988483ba080229f000a18809c080555b01085080220b367c003c025c1400480800347080050900fa15002a3c897000480802173000d808024b2a1d8001415c9d0001c084636d0001088056147934002e0803db5005cd08012db8cdc003608014451bf540804e295d4c001808097eb000234804a0800923001a6080280820cc50000908048,
  0x5c4980004634ebc4004206c750000e0836a250000ec80220800d130b83b08032763fb400180a0de40028bf4f9c002608175910000a0805e080189d0597e48008080010127c8e4801c15453c0018084e9c700009c8062047a28010c080011b010b30833c080005368d018828e08013d9001b9c8198a097040228941bec010a0805fc50076788006b885d4004c31c3ec006208002f91c84c08066044cb40018021e24000a0801a6b03189080600863d0002c0ca74800220b8e6c00062fe48800260235c4003c0a34ec00300c0364000c3989a400060801e2f004a808060070cc000420800683957a7c805a08008dd0069c882620821d67000ec480e008000c5043ff480220800d3f039b4080200809a75004d80806c083938002e0811a3d00147c80f60f8ca0000e06556c051408009c714448c808a08018df26a8e8806e,
  0x80006b1600a8809608046010186dc80180816c6700011c803611c4e0007208074b701c34c803c0828e0d000b3c80c64a0f380576084445900010c80480a97a400cc083449300020c8006080377502a008800a0c356400360861a510000488060080160f002c88815e0799b40046080033d21c0f0804861998000d20800cbb001c2c8084226aac0032080ca5b0005308058080065b0800773002dc1004208001070136a4801e7284000048734b500002235d9c000c4c49b4002401e244002208023f9016c98803c01ec90005a8bb06c0014080163d0135d480642f1ec4000e02a0b00078581e6000de08001bb08002d7009d6d004808009c7025d9c80b20800fb3002a3080da0246c405e67a6df000ec5551880030082563f00006880e8081ffab0000a8806c080041908004a30036f10020080232f0154d080306453d0001608000a7d6907480ce08016a90816c88034ad16c00020,
  0x8047ed02e2188012335c7c001e240c1800660801c5500534c803627fed0002a01a25c0050083ddf90001cc801c26d5c400201757b4000430bab40030081d7410001ec8078080136939b40c8498088160d00009c83540800a9f2efdc48008088217100007c800408005bf01b4bc803e083d381000220800608000c508003b9038e3d002a08001fd04eb80803a0800b15019884801e036c900050693610000c080bfe10027e8800a24e22c000c080022300e79c800e0801aff0305308034080470f00ef88803e08002690ad7448078291f0400a8080c1730003d4801c080241907215c800e08095bd00026880340ff930001e11f9640014080374f005e34800624b08000ac1f3b18002608005cb285e7480220800dc907b8e880740264d0002a45f5fc00064fe1f000900a025000160c9b4c001208007bb007b60802a08068450099e4800e06d67000660805bb1001054801e,
  0x80ff2b001f688062080401b03ccec80842080dc003641b4200004083f695000138800608001f3080055d00d555002416989c00260800985043478807c08004cd6cc180801a08081c7000acc80540800d6904562c831e080143b00bb588216087b5bf0000a480305a23fc00640801ddb0049bc82180bc771d000004805a0807a050006d0801e0800bb93525a48088376c74001e0800a217b7e7880240fb5e0001e08007730041dc805449428c00323cb7c80012080040f08004d500b90d0100213c9c0036080011505e008800c07b810004e028b0c003016b624000e08022730030088010080b07b000528801486bcd0011a20c26c04ce9aabc001ec08035d5000e188162080045502fcb4805e3654a8002a08008bf06888c801a10000252094a0804e092dc6900002c80100802c6900342c80186fb6dc003e081de87000208801808005ab00b308806408000ada4cd0080300800529004320804e3c6a2c00ae,
  0x803541005da880de08001cf0233ac801808000e908004b101038d008012ad44012408007570190a481340272d405ee080074b02d55081380802ddf0005e080c60803ffd024ff480580930b4001850a3e4001a136040001e0805aef001274801619dc28000c030cc0002a0c01bc0056080030102ddc0802206ddac000613227000080800dc90b25e0806401eb88002a0806f4d00bcac804858029c004e0801da5001518802c2c8f400006035bc402a0027e8c05aa0816b83002fa0800c080102b014478803c081aa5500111080060814491000384800c0a3f8c00380892aaf00002c806a080045d049c088006080d46900021c800c0801b3b0542dc807e0800a671ec528806072feb8000608056b10069b480200bd0dc0006b6c9f0003608b1c9100001c80065d75e800660800b510ca9f4806c22c27c0016080001d080061f14719900a4466e20004608009f7141924807e,
  0x28110002a0800653005e5c80081ecfd40064080a9bb007f8c802004f96400580800b51a9226480aa080c55f001e2080dc0802e330ae4f881160802719033644812c0313e400a8085367700002c802a0820d5900028080340808eaf007b788110080010103a858845a08212db001074803805c08c00280627cc000608005291191a8802608025bd01ca14804c080009dcb7d8c805008039010022ac802212c5d0006803c3e00028052b3000206c91f0000a0a7c9400060800905001ef080363a520400a80825753000594801e3aa8c8006e13a80400340800f29027e04806c08026d5000bac807802b4ac009c080020900c3fc816e1490e8001a117ed40004080748d010df4801a08003e5022678801e08001f30a963c80902f69d4004ed18ab0000a03021c00500a888c00128733b800cada1d8c0042080019100ffc0800203785c003a,
  0x30c05400b012ad54006408005cb00623480080800b0300515c803c08006b930ebc48034080359b055794800e01d24801c01dfbf801d6080cd490004e481a20807db700cbe8802a02640c00780801b4701b18c803e080629f0009b88012080a4b900064480340a3ca40152039de80222096994007008008ef0300fc801e18a3f8004e729414006810e0d400fc020294004246db60007808175e50005f080a202233c0024080c4c90001948004080218506c72c80200822a2f00083c801848ee9c000a1ab39800060800ddb00ef7c8086080014b186ec0835e080017f4e0f0c805a080ebb10004b080b60809d2700037c8016080531d007338818c080006d135f6082a6080016f0617dc81c40cdc6c000422bccc001208060d90002a08060843c60000e08012b3007acc804808001a3080028d01d66d003c04fc9c001e0800ab500388080220806df701fdac8002b03c180034,
  0x320dcc00062406c00054a37178000608001df0db66c807a08000ad08000ef0179090078080178d0b6468802a0774bc00be08000b303f348830e16b374055001d82c008c080afb7002894800408103a30008f4804808407f300003c805029237c00360801e4d000ee0800aa20324000e08007e13474d0802203047400246e6ed40020080044307ae04801808000950795ac8012084b76300007080060801e8f03a1bc80280800e1717391c80380800fa300743c801c7a57ac0048080ff85001e6c801a080899b00e3a8804e0801e4f0038bc802aad987800b80801147013668826608002a50198648366082750f000070803467f278009008001010c2898800e09133c00520803ebd040038800c645f900026792b240012080e9170061008016169eb4030e0804a8f009e08804e04e64c0018080151101c48c800aae2538001e03ee8c0032082be65000098807c08534d30000c08042,
  0x800029080009759902101260f29e4045a08000e5080020b01eae100960d386c00020806f1f003bb0801654705c001a0c7ed000722234b40078080004315f4ac802a08438f10003b88058080044f0562688044c0b890000c10f82800700800d010043988012080297507386c8044275e8400040810f75004c8c801408082810007ac802208fb8e10000188014571a300004080100f295de880620859aad00008c800492a0b4002c9653e40060031d54004047355c00140802cb3005e3c800c01bd6400340800ce3024aec8020af217c04de06306003140804fcf008c6880be01c3d40060047d3c004a08077b30005d880b40810a83003640803c05a068000a046674000c01fc5c005c5a7d5400160815d130000a8800e271274000c080038b009fc480901fc924001e0288f80022496b240072080042707d88080320902840028,
  0x8001cd080023905591100160800115129f5480bc066404003c08001bb5bec4480400988b1f00000c8018aa057400060462780036080a82900203480500831aa700028480420804b3b0005f880ba169964008e08040a900c108803c08002c50712e08134603ad800126a278400540bad94d0000048064080135d0ae42c817a0807ead00087081340809b9500915880b8080011908002f9040ae900383513380018080a0ab0001d8831e08006650cf38c8004083ae8b00005480a801fd94009e0b43e80016028074000201f28800a6080009550f49c801401cd2c00180807c1b00112c807e08004bda93c8881240804997003e10807e0800d2b00f0cc8006080051b00460880da08002e7380ecc803a08055d9005be080022eb62c001c0820659000384803608008e92771b8809c09768001620800dfd0bbe8480e032f054006a024a08000608020c3029f7c8086080041b005710803c08004eb007bc8803689a20c0066,
  0x192e10005401c698001e08015050afc5c803c0a569e500000c80860804ad50004e881383b7db80046080109d03a59c801208000b51c01e8801448f8800010080043f19bf60804810ee10000808001b71cf1c0801e2deb7c0016080065b330a68806e09f1dc01ae08000c7085b60835a0834cff0002ac806e32aa30000a080024100dd94805604145001440803a3100152882704a0ea800960800c890c19548046ca2db00006210edc005a3f4a70000608010c10097bc803c08b83c001e08b80c300009080080800c2f09a760804e0800ae7002a9480180802327000d0480a63a7208002a0803437001fbc815e04d018004e0be1a400780804c1b02650c8028080011b00d5fc80b608035ef00dfd0802a0800e575645ec8022080143b002e38800e081341d000274802a081f9210001d88046080095525271480fe05dee0014e0800d4f03fb34817408026dd00315c831408021c100637c8012,
  0x1bd7a8007c0801127049cb080780327000050aaaca000060814c590000dc803a081517f0002a080020649c4000412d62c0006047b08003e086232d00002c809c08024f5001fb48034bd6a8c002a08076630004f8801208009fd525a448062080085f89f4708112080ba0700429c82a01b0fb40042080468d01411880262cc614002a08003550afc588040080003b102af880420882b350000b480200800dbd793f3480060800e35003cb880c40e3d9002e40800d81001b9881800530f8005425ae60004808187c90000b0805401e688000c08001250257b0801c3bdf4800066ec484007e080819b010ef0805c08085cd000bf8801e022744001c0808e5100099c80120800b030195c0800207a6fc00a235b6e8001c08001610bc34080660801ff304ea2c806e1ef7b8038e0805a0100039c81640ba384f000004811444ef34009c08008dd1adc2c80a001ad240072,
  0x8164c30005d8801c08004bd08004cd004ce1002601d03c004820a92c001849057c00124b7cd00006080047f0481f4801635aa9800200a0ce80078393568008e0dd0dc003008024df0fbc9480200bd706500000481485a62f4006202d4d801fc12c24001ce080c00500021c80904b5c7c01aa08085b700447084385ed1c0002a0f4dac006008002b308002dd0069cd000208001f700bab88036081d95d00154c80785406ec00063d2340002a659bb4002e0800c610019b08014083cc2f000388805408d57f7000040800611b22c000a080025901d0a0803e90b5b4001808003df03c91c80180cc25ff000004802208001b107b3008078080dcd5000330810413d2a8000608000f107afcc806a080501d0007c880c80801c0901be3881de01f044052ab660f800301044f8003c080348100deb0802e08003b90281ac8002ceb990007808054550015e0803c,
  0x66b34008a04dcb800540933fed000030802002cc300060688490010c0800f0700a8a88018080089f00e59880a2080464500042c8056092d3800840801df9055bb082d608010fd0363c481724823a0000e08078ad009a64801c021e1c000c08005090e166c808a095e20000e080020900bdac801e3ef9a8000a1bc3b400140802ce1006944803c0e000c00880a2954004a0803a1500f35080220803b9b0018b480ec095adc0112080003b08000ef08adb10284080dc9f0019588016082b44700009c8056a58a7000120803e810007848016d7b2c0000208cb71300001c800a08009a93260588030080a8e5000438801808b81cb000018804e080dbaf0021b4804e080068501b1208030082c83d000300851e0801ddb05697480102f24f4004208016d3027060800e080044f00ded48054080080f00259c80160d9ad0001808000975f850080120d914c0008080e9b900238c800a02e5180110,
  0x51b68008208001e70093fc80060800233d4d2588020080cec90007d8800a36d5cc002008003ad0111f4804608021fb0036488008080035b0298488052080bacb000804803c1144ec001a07e7e8008e080334700147c828208010e70066d884920805d1901dc64801e0800ec3509e6880120838a9b00060c8030257934000e0800bcf001e3880ba5e4ee400481230bc001e080214f00140880302ad258004009055cf00001880241338f00080519a30005417eef80028c7fa280008587f7800be04e0840054080141b000e1c8006267348002008128050001a880240343700048080065513790080cc080454100225881c20800a6102dae48162081a1cd0001a081180863f9b00009080ae9b71740260080a3f100e9d480a2059d7000586b03a0002c0803079007358805e084aa4f0002f480de5d9f30002c82d88800580803e0f047f5880323aa554001c,
  0xc0a8a000d20833521000064803408208d90008f480320415d000420809f73000d6c80820801c8b005a18802a08b0b5500003c800c08000d302e0ec8002080775f003f2880180810c1f0004a88064023100006809cde6d000010803473582800f80521f800280800bb925a11880022f8eac007c08030e50045e48002080091d002af880540ad1a00024080195100f0c880821800005080004f54d255401208054b3002250802c08006f1004378800c080015d01de00804e080214113e6ac804609ed96f000018801e7c8edc008a0bb878002a080969d0004a4808a11ac60009e0805243016b0482e608002cf81b988816a05480c034604fa88000e080057701f78c804e08001c10a01008016080af7f002c6481043893e4003c0811fa500442c80d6080af750033d880020be21c0016ab36a800120800409016a9480142ad834003608019fd000f40807c0803bc30164288042067d1c004e7897980020,
  0x80b4b5000fdc803402d51c0042080175d022cc8801a0807d030022fc801e0800af3c36818806c1d5bb0000a1bf3fc004808006d91c812c802602ccc0009c0edc98009c02b2d000fa0801d7b003ec4819e0808f690016e0820a08047c302b9bc8158ab59e400a8234404004608008530423008006080529700060c802a1327200032089928100006480180802a9d03e6ec80a02b034400b010f7d4020802f6ac00800802eb10a501c8046c9ed30000624c33c00180b7e64002015fd9c00480e0474002424b8fc005e4eb7c000560800fd1001afc809c455834004e08765230001c080340804c1b002c5880420803fd300ff3c805c0800265073ffc80c40804f0700e16c8276060588006e3ec87c004c0a883f100000c80141f7b1c00b8094a0400e63da5d003e208001b700d374806c080a49b00120c800209576a900001080a8,
  0x8001850263048018080266909696c8056080032903a390802813e4800002081151900084480820cca6800c80d2e68000a03f6cc007808000d310b7148002080146b1185e0805804fb30004405ceb8005a08ec8eb000014806c10306c00361259500028080035b0b86e080800231e000220805dd70002ac80266eaef003b4069d4803900f4748001c0802089006db0809608000ef08001250132cd00300cab3c006e080b6b10078688054080010d08004c701a201000a38517c001208002a5006018800c08002dd0108f0801a31ae3c0046044d300048080775d0001e080a40805363015b7880280806e7b0003788006080033b659ab48018596f1c00560803cc700f0a0802a066ff4022e080017b94dbd080401bd53000240803bb70093a8802a0851935000054800c080dbc70001448008cefeac02262ab5e00006082feb500048c801e0a25e80072080e575000f848008,
  0x80011b07a3cc800c0802d9d0005fc80901ad62c008802d264001424da44000a0efeb00036080109d407db480ae08059990004f8801e08003a100435c8192080ef9f001c38842cbe065000a217103c0072080085f6536b88020039878001ca903b0002409f38af000018807254c72c001e031ae80074d7d580002233d5fc001408163810000a480a00398340056080006d074ac881dac073b4005a08038ff000bc0800c0802ec10014c8801c08481670003f0800e2c404c000a0800abd1be640807a9fde7404145a3554019205ff0000160809caf0013bc803015aa7c002008004ff0517dc80584e10ec0032082d47b0006e0801c08007d3044988805a03459c0024079d9400120800427148488801e0851da900014480241f57ec00920d3de0018a0800ceb0e709c814a2833f800420ffbc4001e0567a80006,
  0x8009a900506880304d2c8800a809494b9000028801c080312d0008a0803646c1f4005a080013d0471c0804408026ad004718800c6f2f60000c01aed8000408000e308002f905c881002a080298f007e54801e0800a7b0e8e90809854c5c00012080202d00107c802a0800b2d3695c880100801ab1001038805c01b350001c08005cb00439880145e48f0002a09d51c003c03f3a400041697dc001a0800047051c9880b40803191017de08144b0f9380028080d7a7000af8807211cd9c0002080010d090a60803a08199030004bc807201e4080006a4f7b4000e080178d0096e0802a080310305fa04833057529c02da080013300bec880200cba0800c4080032b00df5080140842ff70000888004080044f0cbd00800c100000708000b5654289400e0c118400722fc558000c14ae30019808003df08f5a0801674bb2400300800cb51088dc800c08011c30010bc800e080092f01eca08036,
  0x80003508000490b2229000c6f4610004808044510038c08010082adb70001e080c2067f24003a3572e80024a71d20002c03deb8000608018e501209480041d0214003e27dd98000a080473500042c811c2fed2c0100080044324f21c8030080b8bd00a734802009b984002e02805000980801ea10365808102080ca7f0004248034080076100b10c805c5ca80c009c08001c92af56c80823742e00032080181300759484ba07e4c8006c080164f0d2d50802a27f36c000814c794002408093970003f48096088298b000038805a03214c0042083b1c70000a0800a03f9e4000c0800469065b7480d85657dc00240800fa30bc76c80aa0809f89002078806408016070abc6080aa5a7f9c00be0802239001290810e08000c7040c8c8044080553d000574802e06b4f0000e041e54001208008f90ada70813e080044300838481f60800fa152fe188374c35740003c,
  0x50350c001c080337300090c800c07b62400360800ae70bf0d080600802a01045e70801e0350340012069210001806636000742f87c8003606b2dc016008008bd1083cc81e608008836ea3c080e40805989002268800c08000610410a08002706114004c0800eef075cb4812c080024108002a101c77d037a084370f000068802e080d1e30045e4803c1a65a4003808f4879000014800c080039774806c8070080008b01ac6481e6026bb0002c08000970379a88012080010f011104806a1231200006245fc4006e0805701015e1880240203f0001808014a11337c0810e0801da5006cc480643a07c4003202df58004218cb6c0012518690000408b4047000018804e094aac003e6a2eb0003c080a5d300065880d02fb0980012080099b00483c80560800f47002ac8805a0dc414001e08047a50013b8802401e730035e080832100078c82100801625001fa480e6,
  0x8c82000a80bf550000c08013bb000e88802c17cea0000408019b1000af88014333c100016134a84001209fa20001e0800841008f4c802c0801f0d0007dc8034085822b000054801e023b380036a8fc54000617f790010e2f160c00261de5b80102080f4750007e4804645b2f8000809b218000c08017770056908022153ec4003cbffcdc006e16ec28002e08008ad03260481400801dc5012034803a080582d006c7885a2cc16f4001608022e10016c8802a080462703c1d4805a26ca90003202968c008208006171d20f880300432a8005a080e39f000264802a0244e000a8080007102e9b0803201e8bc002a3393c8001809513800f62a30ec0030080064701c114801e19d6e000a02b72e00030081b671000780802a08055f3000804801208020b10106f88014080043f080099b003b6100360b7c5c0024,
  0xc580400043396b40030080082317ac3c8032081138100023080360809c97000d9c80040800aed01704c806e268700002a374ac400f031ae0c00fc082855300007c80de080007f3734c880060828d5d000b5480220800d8700cdf880720800481003abc8060b5149c003040ab2c008a108c90000c03de48007a639e9c030c0800a810027f4813e02ce90005808010e74d99a0802004f7200010080139f00570080240800a6f53e2188030080064d0076f880c608039bb0053ac801802e404004a021208000a026e8c00020806a4b0009b0803a562b84001e02e8c000b4080be25006078802a080725500fe4c805a0807f87000ff0800808003d1017140805e031c14003e02e508002e0a6c5c003c0800565004a4c800807793c003408000c10800347096a15004a04a0a8000a020f4c00ba49b420014c199fa80606d11d1c002e,
  0x80003d080061f087d8100563a471c00040b0d3c009e080090713d21080540c4168003a0811cdb00023480b0030f2c002eca38d8002c028660007c08000e901ec1880080802ce1052378821008f79d500003880c008007cd88a6a881ec019e20006482c5480012326a5400300a25dc00380b9e7c004c0804a87011ae480fe0806ff50002f081f007e9f0000808005bf0525e0805e080170f0045e480b608002d70aae28801c05844000de08078bf002034811c0828aa70000ec801e04f9f000fc263c9800401dd318001e01a99402ba038ac8004c47fd90005c2a906800540802abb09121080b40800313149758801209b380500001c804c061a040024080091d1c27ec80120804813013f20802a08029ab00408c80365b88a0005401e198006e834214015a08005fb01e1c883ce981e3c001e037d900024028c180096,
  0x82c5d90007ec808608031450323b080b808007cd0b8fe080440800a8100de08800a0a8084004a0899233000070800a20c6ac0006080021d065310800e081a62f0000a48012080774b0004f0803c080b5730008d8801008004554b48788038082868700006880be1588ec00ec9ad134058c0801e17000924804a263b88008a080644901358c80840e933c00ea0f6538009c0801ba700e4a0800a90c72c0072080010799edd880180935b800240834c070000908092081f23500028c8030484e74001c33390c001808385cd0001bc8054084214300009c801a08442e5000068808808017e10489188032081082f00143c804808038d5021814803c08004cd04508c8024080a699008cfc80f4080123713218c807816bfe400840800a7f058f4480b40e9cc400cc080057700f4bc84a0080ae13000c6480161097e8001a0802bbd01f25c8070048654001a08259df000b30801601a784013e08002a100e5088054,
  0x80305b00625880140803fbf026ba08006080152506d6cc8010d6106400360804a8100a7b880381381e800940844b0002a46d6c40048039c6c0074080d709000bd4809c8446340058091d94003807dd2c00460800bfb356d0080021bf74c02560822031000150820a080036d00b004818e1401200250080132d03e580804837e870001e080060da9fa7c8014130c1c005a1ae3b800a20804333024ea4800a2980800008b9fa10008408d7c330000588006080253d029b948036080079f02c5f08082080214902856c801270b19800f001d1d8000c0801bef056d30802c0812815002ac880067ab3fc001c080058f00345c801a8cd80000100801a7d003ba08056080148d002d64805a08005290b60808094080587302c2c8848058072802d20c6634300000481de08013ff00b478803e3a199c000a0800b9b020358802002c6680022555a440024,
  0x80199300f75c803808186250008fc807c08003010cbe5c80560800c9d74c9f880700800b1100472880840a03b0000608083d7000564807a68e630007608000894d5b84835c0800c0706782c804e0801b3100151084e6049fc400fc09e884003a0806caf001008804808031910029e8801403eb00002e081eac0012080001d104e80800608030910013d480269e8e580012cd6f7c002213d64000082b5fb0006c08a7de900002880040804e35001c5080240809c230091c8804e4ce0e40024080006b08000d303789d005439b6ac00320802f81059278808e02b23c00900821bb30000cc80180702fc00b00800f07552934804e3c32b001ea02d41401c80d8b34000c7efe64005cb760ac00460850eed000090804208000e323190c80362d7380003c0253f80074095fc9100002080900800869086e00824c493dd801f20ab584009c08019990a498c8022,
  0x1a79c00020a73c8008205ace4000e0804b43002ea88040080138b005c888050182fd800d808137e7000218808a08001fd00e83480e401c99400cc03d12c00248295c400220800653009048803208004bd00590c8004088087b00006c809004262400d20800c07011838806c08001fd08003010188d100da08063ef0006c480280800089087a4480201f412c000ab391d80012081b29f0003248060294b4c01020806a2b0026d0806c08004e13d5a688120080094305de2880ba03a7c403ec03ca7c002a0800df3065a68802231296c000608006a30412f88002080227308126c80825d918000020800f0d04251480cc97fbdc01e03728fc00ae0801f4b0013b880480801ab1002ba8807608062510268748032056f4800461c6a64008c0800455097ffc801216daa00066aaf89c00f6080035b320338802808000c50290888036080100f00bc648012080023b28fa2880ae,
  0x8002e701d670800c07fc38005406efd0001e080ac9300020480900800c0b003c2480a41bb57c00de080040f016ff080d6080c3650015848018057ffc000208002590112f080585efe60000c499f68005608086b701052c846e0800a57044a40820407bfe8008a081a99f0001ac800c08003f17d0294801c3d34f400020801e2f002cb08016080016f339ffc806c03fcb4002a0800115457968802a080478700054c804e080044f015738802a08030b90014ac80180fd98c001805300400920420b000160800b2d00d0d480122f6e2000180800d8d20f790815c080259d001c9880b4028d70004467b4280006243fa400466ced30021008005cf00a3b080480386400018080014b00eaf0801e08004cf4375bc806e01ad680064080719501aa3081b01a2c50002c08003d7014a08805435b8b0023ad29d5401e405f0ac001a0802cdb00d760800a,
  0x21848c00be080013912bad8802c080024b00d900812c9932f801e4080012502a2a080a41344b8001c0804645001860801208005fb012b94800608001af02e650800e04afe40052080002b08002bd384e11002608016af00613c81ec08011e701113481ce59f09001fc08020b90340088084081005d0005d080242261e8002408010c100126080060800e7d271d34801408223250004c4800c0b8422d000004804808080e700313c80220807033000c00824e0805e85002b1c8172080a603000480800201eba4005408019cf024f6480dc0800e4b269dcc800608001b10555f080c208dee0f00001c811408050ed0003ac801c0800655037bb480240800827023c7c8042080028d96c8a0802c1d5c4800581c63c800260800b9937670c802808006530025bc803c080015d08004bd00bc3503a48aa8dc00600800f4d01a24c8034080146f032fdc8026135ef800240806f83001940801e1c936c00d808379090004c481801cf06c00060803a03004178801c,
  0x800199080051501929101ac080504701d42884bc0800a930434c0802413c0b8000408279f50001b080180dc440009010000651d6ee0803e0800a4903f88c8004cc7e9c00180801dc5119d3c804e34d37000200800e71004bb0807e0dde3400702dd764004824cb1c006208007610b6da080580805a85000510804a17b1ec00161a217000c6b9ab4c000c080293f006d8c813a08009ef002de880340800d213e9a90807a0cd144002a0807967001d9881a808000d35dd27882721594e40004086001f00006c803e0e3cb00028c6516000680e4cd0002808002b300738080e4080019908002e70141490024080043f0079b0806808d327700002080be08007d3003ccc80800800b510820dc8018202304001257b95000301333f000541ba80800401f627803568b622c001c0801d7b0c8424800c0deb64001a31b748005e4319f40030081435d0003848014,
  0x800b5109c30c82060801d231695e0817208089450071ac801e08032c90205808012080015b3b265c802c080395b00703c804c217c2c001408389ef000404802ea55568005008007ed0bec188040080671f00262880200804e2b0012988048bfdfb8000a082801500032480560879fd500003880468db28c00f0d4ab0401880800ce50798c4810608009e3130230801a08002f9080033d00d24d001e40ab4001421d62bc012e08b1055000020803419ab9800440802aeb0012d0806c01eb6800ac0800071725f4080c82e53d0003a16d76c022a0801511160808807292b004000c08008dd1f610c80460803533002760808c372ff8003008116fb00423880660800529212b7c80460c8eb000120801a03014fac801e0806bbd000570809608ae5ef0000248048080003b27bd84c0200801fe700133c80c0b265a400100801271024d7481d001d10400460209280018080d099000498802c08013eb03ba2080e8,
  0x80747b0004e080181cc710003e08090af0009c480c03dd57c01ec0c35dbd0000048042080008b08000ad0461190066c15974017a08176270018888120046628039c0804b770291e0802e944694004847db64002a080003b118c20800202374c004208004ff04ac6880400800cfb001188807e031d1c001826f90400360800035080037704ae810018080006508001910279f1000c08003a100f798803604179c007a0804ec1002968800c0ed140021a08157c70003848200062f540184080060700dd7c800e08c85390000388010027ee8000e080883d00b834804669a7a0006c08008e1002e08801a25325c001e4e8f4801e008030b9000fb880100805e5700283880084cdfc8015408022a30011408044080006514f078801c24d50000540800161080018d0161b900420804f2d0070ec80200801ecb005fb4810e080bf0b0002a8826ece03ac003c519c0c000c0800175190b9c800808030d70006448028,
  0x8026b30e5c38801e04c0ec016a420d78018405d270001403d528003c092e6f30000108088ba94e000060800ae7001d04801408c5dc50000748046080115908f0a080080800049034eb0801e3ac714006a08146f50039c080ae08000470736ec803202d8000084694738001208145d9000a24801e08003cb5fcae8804808c80bd000038801e091f36500002c80280800d212868cc800e0801e3d002ae080363778ac0064080628d01bf3c815210eb18021001ec2800a00805fbd000fa8843e08001330914348092081af9b000c5880a039feb8000805feb80018080275501cb28803445dce000308cafc00032502fdc0010080ba290002dc800e080026909b4a08010080032b11ec80803c0dae980060080243d0e8b78804408003fb6a97c0801067e2a0006e08135d7000c5c800a08053f302c730809208004432af53c808a080002f0800119acbba90010080214915f3a88060080146b004788803c,
  0x24e0c00f6108eb001c608023dd0030b4805c080038f006f8c8030142a1400100801b7f05cacc8042036af800540802519026a0080180810bbf00051080140803517000fe8801c0800017119a9080360803d91003dd48090080127d0027b48020080061f27ce1480720802479078ec0809408082fd0005e8802a08014e300429c804a0828d9500013080880971a000c616af640222b2419000de080100f0b14a4800c117ffc003e08021f5000f80802440cb58016003d12800bc080018504510082200800a9977fac080f007596000140a91d8001c08000e927138080380808a8500fd10809cb890780006080b15b002d8c801808003352c3c0c806c08003710899e4804c086eed90000cc80420800685542178800e0803ffd02fd4c8046d59c00006e0808413000584805a08030e50169f0805208003b983070c801e0801997003750817c0801ea100101881ae08024f704824c832a08010790edaf880680a9a1370000088058,
  0xad5e800b8080d2b3008a1880964116fc0056080191b000b90808a0800a570e392480ba080c23f000ef8802212cffc001a0801843001010804c080a28b007c3880f00806bbf00043880020809c49000cd4804e08001bb017b88802808024c502e608804808000951e2a18806e805fc404ea080016f06a338804e94e8c400863e35c000300801e89000e60803408023ad007818804408077590019f0801e080424300977c800a37a820003e08001cf08001f7030f9500960624c8000c080443b0074208076022b9c001a0803383000c40800c08087bb002fa880485f15d801480804bbb03f228804e2134bc00680801a6b00167c800a080a7ed0008288026080f0bb000d84804603921000a808022f7027a2081aa093a5c001a267c080036ce2acc00060800a7b02cce080a8080cdbb008e9080400800af30038708084041f88007e080164f01890c801408036b9004984810e080fcb50002f8828e0800c9100287c80a8,
  0x100e20000602dc1c00040804789000e7c800608001fdd791008048080064d0329d080e67016d400e401efdc039c08b165f00002c81e008028130365a48072100700004611c1fc002408043e7001344809208191d70004d8801601a63400300800ed103dbe480360800025090f3080121d2b5400f6a0a400000c1d4a98001e200000db2a55c803c080be75002094806c09ab71700000c806e12428000184e97d0007601c8cc000e08153e50001288072080fa430001dc804c5a3f3c0078085b30d0000548096080028d042c9080300800a21006b10813870bea0001402d5f800ae0800c1110d0b4804803d964000c0755cc0034180000b145a4c802c0803095002e94802a08000470efba0801c08030670105a880726febd4012c080015d010fbc810e080390105fe50808c34d7b8019c0803df304f2c083560833d030000bc80064971880022080151f34788c80b6,
  0x248574000c2f997c028a157a38031e0801f750158ec804011f46c001808003b90091d4802418b2a400060856380008714e7800666cc3ac0064080353b001b6c8068080092f1c472c80102bb9fc000e0802285001a788004081dff3000570802a01a52c003002bd1c002001ce1c005e0800d1300bdc080120ad3ac010e08007b500408080b008038d503916080a6080dcb500225c80380800119115544817208000655f1180804a6d8adc004e0800515041a70801c080041900e8f880180822c5b000df8806cb5bdb003263f38fc00e24bd50000080ce1b0004218b4140004d74624001223c940002601b9dc00ba080080f011480801c3c65e8003809ea2801ae0619d40188add28400663768a0001c08001df0de828801e04dbd4000e0804e0b000c5080040338580006080055715339c806e,
  0xa0820500000c80b44e19bc020608040eb000bf881de0b618402d805e3fc006a0803551005c8880ea0800ac104ccec80c8083bd8b0001dc80360803ec3000568803a73599c00800809c230005a4806637c198001c084cb970000308036021d5c002662c438001c0802be7010e60805a08010f1099294805a08005110063788038080010f0108f8800402de40007414c34800189111c800dc3ea6f000200801c1901595080040d525800600c2ad804b2080e275001c0481cc0820eb700024c8002080aef5000aa8804203fc1400400823773000864803664876800d80810237004ab88032cd46840064080010f02e80c80300800e2f0ba92480480801591000d74801401daf4013008001bb00af2c80020818d310000a0805408363a100014880240805d1700b810812008002e70a25b081ce08001b101525c80047a379c0006080035968ed4080080a44fc9000010800a1227240084,
  0x14384402b808019450009e48344080280301eb2c800c08032b30022e4809c6b6dd400280800bfb7942ec80a408063050033ec806c65011c0036097a0800400800c6d004ea88020082301b000668803c0835b07000050804608006472046e480ea0807aed0003308008080a459001a20802e0803c9702ee6c802c07df5c013211f188003411b7a00008080fb2f000130801602f9f400302f087400360809d01000678816e080007f0b9d9c80780866b9500002480740800b47a5502c808a083cbb10004d0811eb192040138080118d010e3c831a080dc6f000110800a08074ab014a5480240805437000384808004331c000643f86800a6752c7c00180228cc0060080097700693c804a022b68001837ee78001006ead80012080eb0700032480d2080014b080037700b161003223c81c006c080141b004c54806c2dfd5400c069b39c00220801acf0261188008080555b0042388016,
  0x8003ad023d0c8008b547a40046080010f27ecb88024b8287001040804645000ff8806c6f55100096080077907d8f4802808002410b45f4801a0eb900002e0803ff10109bc806e0804549015fc8806a080708700030c80806ef1bc000a08003e57213e0801405261800720800b89008dec8244080157f0f8acc803e092530008838964000900418e0000e475f8404087bf8540064080004f080008b02ea7d0012080455502a76880720a50b5300000c800601d568000c080025708004fd00bb8100a8080108500ba30805408018fd001d58804809dd88005a0fd95c001e01ffc8003208089630007c4801809925c00e8080058100d8cc8008059f14000ca2f45400402538e40014081b18100133c80c6705cc80016856314004e09258000f249c66c013608002bd03f030803211b42c003603d52000040afa58001e080079d003f6c80d8,
  0x81e2570000788020028f4800fc5bef8000182b26d0001608019ab001f2c800e0800463038b2880b206411c00500800bb70920d480ca0828cf7000090801e082c8e70000548018099924002008001252e8434801c1143840018d77324004e080030121b4c08030c98d6000a201e83400b4080765500030c8248b973d401c06eb88401be080149f000fb8800408001b79c5ca0808012bba0000a080259300e7cc80a8080263f001584812e087c9ff0000a080220425ac00063556b0005c0847b1300015880e8080002f678e58804410f60000300808c81000aa080401eeee0001808139bd000150801402274800040df8c000020f326c0060085291500006480181ba7d4001c3d47b4007ebe501800de0617c401b008043070004d4849409fab4007817d31c004203a16000281860f0000e08d58c0100,
  0x6220000186a4b3000220800665ac0b2480660558c0001e08003b90215ac804a947510008a02618c001c080015108001f3016a95008a083e78f0001b080cc081ede1000c4881ac028be00514080c09b00052881d40859591000030800208000b511b3cc801208000c11bf4a880400ec328000808013f3009b7880128aea04001805d3d4003c085025500007480480818c71000194801808004c706f7cc800a15a188002c1000107038da080781aa4d0008a1f859c00460802a8900159080540436c80008b91628003a0838b730004ec8084080f763000c0c803008017d5044f348002083064f000188808e0955dbb000024803c0801c3d001a3480e402d60c003208001bb01ce888048046048007808002bd2b4548817a0800a75095c1484180c0bac00e63300b800300807e9d004a1880480e16b8003a0831327000054801e16036800b4080f21d000fc080420f20040042,
  0xa2eae4007e251c2800300acc9800541d8380001ea71b9401fa080bf3900463081d8aa2da0000c08007c300853880aa08136c9000a34806c03a96c00400823ec30008c480140810a8f00452c8028743124002c080036d0851e48046039d80013208040910180cc84b80758ec000669c5e00036081708d0000ac80880b0cc40006080144d013de880300282480092085614300019c805e08000c70800295013669008c0805ba3002840803a021ad4001e4f74f000140800f95006bf8801e1b7e5c002808019ed0e9dcc8090080002936cda4802c0802b6900212c80540800dbd0014548064080219700273c818e19368803a008003cb7910b8813ada644c00ee2171b8004a08003470079e4807207969000a608028610bde7c801eaa46480086080f521000c2c8024026abc0028545afc001e08005154d47f88018080015d0bbbd88002080ae61000514805a,
  0x800b3f001c0c8028080098f34d514804a102dc000760ab4ec007408025f9001e7c8010051a74004e08210c70002108060080029338c8b082b2d8593401100800de700268480400809881000ad4802608068e1000220802404bcb8002207f9bc002a0800ce5009e40805a0560640038081070b001964801608011630198908138080051b050b8080a408002e3596ea8818a08021350051fc80d408014a1015604818c080285d065edc805a080040912fc50809008c5b8d00007080100800025254310803c7556e800440800e350e3a10806a080a8c700ccfc800e0dca80002a08018df000f148028080017f1a50a4814a08003290061f881f408003d7696d6080760808df50003e4800e08029d5095458802e04668c005a198528000208151b50000dc80340cf45c03aa082452d000c08807293cddc00180800eef149dec808202b35000180801145000e40808c0800167077c48801e080c4eb00832480060803c5b02e160802e,
  0xbf78230000048004080025102948480a4587674003a08d0180002080079d097814801008001af0c996c800c9867b4003c080cd3f00012c800c0803aa900060c80660800493391ef08060080a1290002d0805ad04274003e0802a9d038f60833436de780032047fb400108b449c00a208022db005550824c0800d5503b1a882f408001a5085f5081801b177000064ca9c400120806d2b0006c080120350ac0008c6ea7c00061be2000036025bc40070080102b02f6ac80023881b0004c08551d5000138801421e590000602159c0018080275f000eb480243b8b44003c0804c1b025cfc8030089da510000a4805822ef0c0264087a2bd00002480bc0c75c400c6080487901d2588072045df40012081a6bf00019081200800c5f001cf0831806f5e0001c08001910caf6880a20802d490668dc80cc080021d00d104800604a88000261cc1840048,
  0x800f2509d288805204f374009e2299a8003608019c7008b04805a1de7d8004008008f50042488018080c0d70010f8820a0800e170060248092080042d005f008030a0bda0003cb75798000c08000890b10d0806408001eb08003b3012049004e08014b103372c8002080007108001c11b3939015c09df13b000010808208000431142dc802a08002e78ccc8880300817281002a78807808017e1164238801a0801cf9000f048022261a50002a0841ba500003c800c07062c0048080169f007764810408008f900598c814a164258023405063003cc0801cc900d408805801c51800180800cbb0021a8802a4e95dc0038080214101598c802a0beac0007e080c9e3000764802e080035f080038b00e959004208018fd0010a480d2082a7df000b408012261564001a4d5d18000a11f7fc001208001e70e2830808c052f1800c408001a3296d908006084b94f00006c80126b73600002085ae8f00003480180380bc0060,
  0x801a7d00158c801c08012530fd5fc80c80809cd9000c4481023f2c9002e0799ef001ac3a9678026eb550b4002408008cb05d174802c0d105c0022080246b028db880b403f4b0000201a2ac003013651c00280ce22c003e08008e106b4e080120407fc000a1cd9b800720800f29000f0c808a080089b0465f0804e0943bdf00002480201e3d04001c9ef85c0216080153d0054f08020080c64f002150803c08005571eb2b880cc0800b47001d20824a1964ac001a080047f01542880ac08003f10800551004141003e5221340082080119b2b16408012cc2a6c00300801de100f4ec80b63c6170002e15d83c002c0803bc3002c548012053048007c12db0002300816ed9000560820e080009d0e0ed4805a0800b89414e7080020802b99000694804e0805e570250d0801e0800eb70970cc80c00800469005b9c80522844f0003808032a70966e0803003fa00000c,
  0x1bed0004a080012508003b301ae6d003a081e431000258804804d9e8007e22221c00201bcde400180872283000034805405bc7c000c0802ecd00170c801e084a26f0000508070080005908005cb03f991008a9684e4003e0857d670001008016081efdf0003b484e0082cff5000084800608022a300bd488002080045d51f3c4803c09f106f00001480ea262b580018078b08000619e5d4001e0804255033dc0813c08041150014288044278ec000841bb6d802020825cd90009b4801a0800107080010d2e900100120238dc00460801eef01d730802a2e889400020277d8001e0800ab50396c480780802fe700ba14803a2decb80080080ea4d000238808259cf4c000604e738002c08090b90044b0801808004cf00f4c0802e08000ad19e864801a0800d4f002810803a08024b5009e7c80c608005fb004bf08002080101f017684800a080051105362880e64aa35c000c6d3b04000a080187101faa08062,
  0x800241011fa4801208030fb081808802a080247d067c2480240828d0900088c8084080016f08001cd13a165001289d830004608006df01fddc803821ef0c00180804a39001804803c3a82bc002808004270085148036d488900044080a5530040888058074aa8002a0695dc004e0459d800720637bc003e084c66100009882ee6290ec015c081534d00038c801001bb4c003808204eb000d3c80120807c07005060806a08030910018fc804a08006118fb688801e3dbcf4000aa488180030064398002021c8f8001608010c107da0c80420801b5500313880200802803009d88800a02e494023c0cd7f6b0000048028086200900009c8006114f900012223d7c00c2132688032808003471d0178800c08003c7016b60800819a41000b208002c500608480d40804ccd020e048184080062f07f9ec800c08002f900666c80120817b31000cc0802c0803bcb020c78807e04142c00be,
  0x87cc000067779fc000807955c013c0801f010d322480a2293268006e0811c3f001e6482d408009f7004fbc80c20800313043060803c0800b235d6ab8802e27bdb400060c9180001208049450054cc805008106c700020c8064080130707e8dc808c081f6b500016c8018080f1b700181c800634d9e0005e6f353400562c2f580010561408005044e61800c458485000aa0826c4700008c80b8080035f39837c84ce08012bf0035d080620f6c8c00101496c4009c0258840042080092b32451080480241e00050069d400060080018d03ec00804c080b0fb00a03882220806b41000ce4802c96c5cc00360f45e0004608047c30009b4803c0e163c004a03d4980006082c0f90002ec803c53806c007e08069d3007a988060434e280106080380b0010bc800612b73000600f53d00026264934006c0800fa13781c48048,
  0x7d4534057c080033b03c9b480200db3440016155418000804d008001c028bc0000211641c0162048bd8003a08010bb53ca2480300800db702252480de08068b10058f880a8049db8003006da5800320802fdb00340c80162b75c8006852950800181bf2780018218488003c0b3c000016b14164006227d69000100800f310058b0836808006493a0ca0801c0816ec500022880068310fc01b2ab9aa800360803a1303504483ae08001e700bc9080180802f0501078080660804c2100094c8022152130006e080e76700010c803a07eba0005a2b056c001a080d7db00254880240801181019d30807208010c9001124808808017b300fcb4809c08e9e6300003c80b41000047933fb4800c0802e1900acec806628195800d80802903001248800808001f70833f8801603b22c00321000061055b68809a18c5c4018e0a5a147000008804c,
  0x800fa70041508384522c6800280516a8002a08051d30016a4801e08003b93789d8802a8938440036081189d0005e880d20803b59027654801a65d610003a1ec2ac0006080014b00e0d08024080b993005748806212004c002e080049300a5488024080205f0151e0809e086f41500002c8048024dac0120080ff0700054480d006561c0090081057f002e4480960864e1100019880fe083bcc000c91fb2c000a4cef0005d68420dc001e05c5c8000e0800a7f002ec480360801529090f5080120f6a7c001615ec40003e024d5400301d8bc4000c0803379004234804c08004cd3baeac806e6835a80106080134500ab6c801e25a6d0011a02f25c00800979e400de080405d002920801e01a7a40154081c4ab0003e4800e085220000c080002905f7588030029c0800061857c40078080078d038e94802e0802c81003b108072,
  0x8036ad07d344804c8aac5c0096085c57f0000a880181702080038039cf8000608026d500080c801e0800b6f0d11a080340800ce307ccf8803008005290ea49880200815c190005f88048080061f00297880046ee9800072085dfad0002348134080d1e3000154803008010f300368c8016080027741584880020882c7f00007480164d7738006c08038ff048a208092080c1490003ec802a2499380016080d235002874804e080160f00d02080a440f52800540802fd100a0908064080655300fb8882cc024a3003e808007c921c9c08092080dfb50003ac805e90c960003c4263d80024080254b02dd20809e080006727c09480700801e13006aa4802a080030508007ed005d3100021d78fc007207d37800780b42680070080011500eda8801208050e3000c84803c0801b2501dbec803608099cd00ac50803208002330119bc804e080010108001f301d331004e08003fb0d11ac8034080074b14ef74806c0fc714001a08006fb33ece081c8,
  0x801b910010048018a4d664003c080004903e17c8022183cc0002c080085f0135f8801c080007f1167f0800257c8240048a2b07400460800bdd00aa1080aa45229c001803f07c000a0808eff0004f88098080026527dcd8819e2ea5fc00ae09dc33f00001085c40e6be8000419362000188d4590000208466e100028c80640808ba300a2fc80080833ff500016c802e023358003208016b519fb74802208006f70068d0801e24090c00c809033610000448010080433701556480a208007cd017520803cd2d4580030093e58000e04a74c00c608016a90028a080300506000070080001308000a73283e1003c08042b500dbd8800c0800a93215fd0803c48142800de080033d0518f48012080975b00d9c8801e08009eb126a8c801412955c009408000c101719c80440800dab00136c847806630c03cc0b35bc00380803a7905218480042a6c8400180c49d40014,
  0xb8a210004c03b568001808015c103a338816e14523c0054080630d018c2480200806be100dcb480d00800cf700948c803e080429d015bf8808e080490d00186c80022cf668003cbb5610006a08a26df0000b4802025b4b4002e0ea540001813ce90005c1b77f8002e06ea3c004809a0fc900000c83ae08021b30fb3708132084d87b0003fc80fc1d2cec006e03c8f800a237f3e400b2080240b002f10803e0e18bc005a08016f7043b8081c64957ec004204bf9000440809ebd001d68805a6b43d4003408005650519cc8026667280001001c8600002041564000c080ada100479c802aa440b00024323cc801cc140af000f008005b300b8b082e88998e00026030c74019685099800a2081b69700029480481781f4006202e8b0006664a06c003aca6c5000080801cf306d400802a,
  0x196fec002404c284005c28e3c4001e2ed770001e08b45dd00002c80c4080125300117c801e080232700099080e0060970000c056fd800425d99f4003c0813fff0008d4805202962800ec080470501a2a0805204ab8c003e10000531b4dc0803a0800fb3497ab48018080134905540480360800e875be39083547488a801ce084b9e3000204805c05947c005a04b68000c601dbcc035e08001a370f7b880080804ce10163e8801c1b32d0000e909c7c00180806427000544800603ef9800a60801b9d0f83f480180814ec002c0b4d6c00160802b31053c28804e0803ee1005e2c80380800cb512fc4c800608278001122d4ee4004493f59c001e040f48003a080397d00099c800e08057890005a8802804e4c80030024fd803c20c847c010e080568f02ceb8813e0801ea10019fc8198099487300001480280995ac0026,
  0x804d9b021a0880181af2f8001408005cb004a0080a80800a57003c50802a1c5a540132080c2cf0005f8800a08155c300305480060802f5700b68880240267f0001e06d68c003008000e501adcc806e0814bb7000928819201f004005e08e4280042080062f3a4184813808005650800727002b2d0048aed014001203f0900074051998010808022090049d88262080189b08b1f4805c08010af000f7c802e14ab400018080006b0c75f080688ad9c00160396c000048025470012e0a8b54001011a9cc002a080031d7043a0802008013430099e08046281b2c002c910cc4020e0828af3000060801408010fd4c41f880300801981003ed880240801247001d908036080a3a500272c810c08083690044ac806e8656f002100800f5300ab7083720391ac00700800a9910413c8060d047e4003c43c6ec00180f480c00300803f8b0202ec80120800e3b3a1ee080ba,
  0x800095026598802a77151c00480d87bc03ec0861c4026808001f300a02c800612c1e000a20801357025254801a0803a51012998801e096f7cb00002c8028c70b6c000e1ecdc000460804a8700036c801208001a3010d1080263e3d040084153e84008a08066f500c278800c4d9270003a0801237002afc80200a328c00161301d0000c0e23f80026080085305ba8c803c68dcf4000609ded21000008802808005030087d88014080333500c3b080d203d90c0078081315300091480340848c07000474807a08013190093208168080013711f47086241fd2a80004570b40001808031c701f890800c080074b16c518801805c688002a08000470800101121435003c0800059080031d02a1d500263cc890000c1f95280160165b2800060800db70366cc801408179db000194809a03315000e4080010f08001330384790026080f0a90002d4802e07dd00002c4c8d880028,
  0x80d4e3000130804808003050479608004080a4c5000558809208004fd00da24805a0801741078b8080280800bfb003870804408224830009c880281ab368001e080151709a02c8078080d70900870c8006022aa00006082da09000084808a8e470000200800517185840800a080223900bb8c802624a660004c5f1d98000e2943440052030498001a1499840090080958f00019c806a0868f710001e0840a08006d9003acc8324080557900039480de6b8208000408003ad00f9c0809608000c50800527019fbd004208001df007e9080782173200018080e70d0003f0803808003b903c28080282cee30003048d2f000060f294c0054088b2b900006c805c0809eb30041b4801806b8cc001e1e23a8001c08004931e84c080480d1730004203c30c0020080044904510c80340803437041c4c80bc03782c022811bbdc001008002bd05bfa4802a737388006c05c850003c,
  0x801a210062d88046061014004e1000013be00508018080040f019020801a19a99c00fc08519970000c4806008003e526818c8138087282d000064802890720c003c8146ec000205da28000ad81fec0024914cdc003237e7e8000a08012df00453c80740bb1a40094080050904ebdc83d4115e1c00120d3838003a08146690007d4802c30ed94011e08004d5390180805c08003c701556883b82ca408000c0aefc00050177520003c081c0490007e8801008010c9000d9880fc08005110098108030080118d00e3d0800e01d1f4008a081173b001480801237e61400040800ab50ec28c800e12a1a800dc0809bb7000a808002177d0c001c0800f0b1e24fc801a3e96900004080079fc4df288018081f8910018488030058db8006211884400c40d31c400c808b46d3000074821008af66100003483961f92d001aea5b07c0002,
  0x52b078001e08001f7346d9480320803c71069ea8801202bf34002208077350006308050bb5d9002ce0839c400203f52cc004c1ce1d4004e0d25400060082c34700048080c603cd8c00a85423c403f6dc6bd800ce03d784000c027fbc00062917180046080078d41c6dc80065ccfa0002c1a9a580022083c0b5000084803208015970014208034080e1e500046880920801537052c9c80129ba67000420800035380e94802e08001b101077080443fcce80024080079f003b008108072590020eb3aef4003804aac400a808192e50003448010080112d128754800e955f5800160cd974003c0800cf10c38348428083b7410004ac804e08005d50a481880100b125800ae08005ab0c638480240805f6501aa3c800c084935500003c809e08036f70726d080f6a031b400220800b6f21d200804a13af84002808095bd0007148032,
  0x30cbbc004c08007f700519c808608012c10056c880160801c1902276480740817ca100053c82bc0806ee300030c806c081002b00291c829a024e70005a075084005408000a305b2b4820c115324001e080144514f020806a080060d01ad8480f2080003d0800481053ae90034080002f0fef4080120800e5900a10480320801723003e08801210ed9c00ea080135d002fc0805a50a25c005208003292754a8803619db44002003613c00160856f6500003080020800ffb2db8fc811401c64c0004080026b08002d701cdad003008596110000cc803008514c011c082234f00079c83a094b3fc01d60800907172f58800c08003df004b20805848bd30021207b0dc00d8080085137394c808431e944003a080289700afe0801e080254b02f07c803c08001cd01b71480380805df1000554802e080006d1b44a0804e08001913d350c802c0800a3109ffa48058115bfc001e3d3b00005c5c28b800160898bc0012,
  0xdb1200014080649300eaf880246cdbd000360803aa5001d84804c0800e7d5b0f2c80b608001250fdc40801601c38c021208069c5000e50801806c940018a080009708003350aaafd00b40ab3fc100000c80bc08015c5003d048046081538b000b4080180818f9b001e308014087d689000068808a367564007608003a101ba08800e0805cbd007ffc8012280a6800120800aab076bec8072080004f080035b14146100d608045c7004cd4807208007dbc7b990842c0800abd0018d88194182b90002808220c30006c0800802d650000a08116ad00045c808a080078d20d9d8801420a260003608037ab000404804c1c7ab4005c0801391000b84800a3c5c1000383378a0018c084564700047880b203f39c0092080068304b80080240c0ad8005a08997400120800355ca5820803a080bf5f0003848030125b5c001408003ad254e94802e25a7a800380800d7900750880364626c4002e7828500002,
  0xa9687c00780800c250041bc8018073c840054057ab4002e1254d8006e082e9310005fc80541ce6f400c67a18180102972254012408033fd000744807a0733d80010020c2800180800f5b025ba880240803be30092a0801a0801c3d0019248054a6f36c024408128a500033c80a41697cc01a208329e10000f080180800083080017b4749010012081bacf00143480060800a990fbd308056080069d171d24836a0805a2f007bf080aa084290b0000a480160801ebb1288b0801205817c003604d34000560807907001c2480180800283006254806603339800280800b7b033a988054080011b1669e0814408008bd0086e8805c08025f7001ee08012080079d0eaff4806004c3dc00180a2adc0030addaf4007c023de400600f0ec4004e0801795003f7882460800d8701bfe4802c080285100353c81b40366b400f8080006d6efa7c80d80826239000dcc80040803bd70426848042,
  0x3ac3400961db7b000420800dfd008ad4852019e38400120ddbf800080f5518000c081d891000140801c7bdf0800de080018d0a3584808419751400200423a4001208005950e54e080469b1cb4029608001250261288178059da8004e0802a7303468c80561a30500010080023959f3d080500808ba30032f0803c0801073001b588048156f38003413b0c000442489d800060813b6100061c802e08001390212708038024860005808008510a1430806649d5a400a4080062300352c80b208048470320e88426080011b12e3348008080027701fdd4802a0d3058002402e540003c081413d0005c880120ad294000c0800bdd25303c800432073c0060080002b08000430ac92d000e261428001836515800900404c8001e082caa90000f4803a0563880018080166900a218805008057a9008668800407857000685d3280002a,
  0x801381001a90808209095cb00003c8072080178d032418800e0800e2700128c80280803dbb00bae4802c5ec58c017208000c108000d3a62f01006c09c888007829632802dc080201105b08084169b08cc00220802b7b000f90801a08008530a2ac4802802fd24005c0246bc0030080138b0c06dc800a15426000140a9592100000880360f04940048080b7950007f4800a08092210001f880422d78b400020801c27000d60801c080023345ba78808601b19c02440800cb504c9d4819877f634006c08005d100a2e4802c0295b40028094d84d00000c8068081dc8900074c8070a6a3c40008081f2c100007c8048086364f0002448004080adcb001c4480600eed0402780815703002944811484dbdc00f60488f8002e0af7940012084193f0001f88002080238f0019648072080010701ace0804208292e500008c800417fb5c0030088220100002480060803dab001d58801808d7ad3000018803e,
  0x33f22404cc0800fa10124a4805a080006b1e8490804208000bf0275f4802c0800dab001c1c805a08005ad003c808100080076d1df280807a083440f000154803c3a834c00300802e2d0010dc803402ad8c003c01c1c4000c081e0290000fc80a808011c5014334802033f37c002a03c9c80024,
]

theorem S0 : RSFrame.seg 52999984000000 52999984997810 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404055050000011454111500515455014055541401451450454411555551450551550514451555511451514555414550155515511014515554551445554150555015454154555555511555551551455554454450455551555451555515555415554555555555515555555555515555555555555555555555555555555555555555555455555455555555555455555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555551555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999983991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52999984000000 52999985000000 52999984997810 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404055050000011454111500515455014055541401451450454411555551450551550514451555511451514555414550155515511014515554551445554150555015454154555555511555551551455554454450455551555451555515555415554555555555515555555555515555555555555555555555555555555555555555555455555455555555555455555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555551555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999984 * 1000000 ≤ n → n < 52999985 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999984000000 52999983991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999984 <= b) (hhi : b < 52999985) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999984 52999985 RSData.cov b hb hlo hhi
