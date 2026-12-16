-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999889
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:21.803302+00:00
-- url     : https://prove2.me/submissions/d4b9e587-b939-40e8-9030-0c7775a956fa

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999889. Every even n in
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
  0x80169700f06c800c05334c000e0d27c000040800c77200bc8803808015432eabe8803408000170c53a0803e0803e09000dc4801e069b38001031bb58001a340ab4005e0800593b7e958800c08000a70dc50080aa088624900008c803023bfc4009608ed4fd000020801e08017e901799c800a0800a7f846210801a080848b0001c480360803b4500083085b01127d003440801951004c18803407d6a0003c10000351b47b88024080015d025e60802c081d9dd000478801e08001f316477c807005475c0030083715300006c80086b30b4000a0800bcb007ff8806c4d151000506a1230004c627a38005402c190000e08011d1004624805a08002a500b4208028098c7000020801e490021ec80540801021205aec8040080060d3816548078109e84000870cdbc002808007cd00daac803608345a10004c8800ea7723c000a080055dcadce8801a0800067049ae480422055801604,
  0x8040a90307788018080038b0109d8800a0800047080006b29bcd50032080010d316c108042080064700cf1c8348153a9c01ea579018002008018f513d5d880520804115000aec803006cc5400ce23c7b8002a0824ec50003d480040804b0b004d04804e080c5fb000390800c08ac9c3000018806805d7b802b60a4658d00000c805c23e084006c21925c000601b6a0002a080009502e7fc80d00828cbb00033c802a0859f8006c080060d00e1c080ae0809fe500d8fc80380c5504002208002d7080038b00747100c876bb200160080148d37d3a0813413209801ec080065b2cf6e0802e08009f5cf4be4802a080276d0065d08080080085d00d9d0801e0806857000fdc8036081b1b5001e088004080094d05dcc0805c2e56f8006404a4c000b60aae64002a17d9800118080a03300057080ec3ad798016c08005950034e080cc08004490faf0881da7af7b4042208012df0154f0803a0e3b140054,
  0x11ef440042060eb8002a01e74400180c5c940092047ef000b202f9dc005a080254b0009a8807e5684f400ec08213c50005b4802acf81d0001e7cfe94006a081732d000cc080fe0802027000d3c809c081888d0010c48060095e7c0168080028300a91c82680800bdd37ddcc800e08002a502af7080107ee910003c08086c5010ba880088be398000a21281400420a7910001a97c5d40030251b64001802020c000a2ca228009c06b4c000aa3ea8e403b20c85f8019e0803b2d001c44801e0806cb3000810803208e1cc00062582e000222de784006008000bf937f148008080041900aafc825608000c70682e0809e08000bf1979fc80420806a930144a0811e0801b0507f92c80360809d3d006198804208009770025bc800e08086a70002d880541b4c30007c080069d25bf7880566957d4001808055970006448012,
  0x8006f1d0e7d48038080c90500027480249f6adc003008009c7055ccc805204bca80012022b6c003208c2a0004808018d70241d080be08002b308004250078b5068a1bc78001c801f7700068080101f018da0801e09505400768db988000c08000c5080082701dca1006c055b4800200800427d888288006080ff49001b94802a0800445098d3880100808e1f000318801a082d65f000184800a08000491074008038082f665000050800c23cb18002a03373c001204750000301581a000162dde9c003c6fbc0400084ecc44001e080503f0073f0803c080036d0cf878801e246a1c0108080141b20968c80b403952402588f39e401da4d0c2000ae08064a301bac4822c080704f00101481ee325390001c26f86800141a329000940809dc30007c8800608004070067a4803008005ab081a44804e08030ef008700801e08055d90008ac804a097e70003a,
  0x1b5a8019c08012fd00e430808c095d98009c08001152cca80802808005cf051870806e0ce6140010080008303468c80f6080fa070019c8812632e8b4001e0801b9d1299c080f80341f0004208020a10042dc800608007b50da5408064080043f1a0448800e039e84001e080047f0108e08048080061f009830806c0a0c4800e2032dcc015808117f700046c80040821c6d00044480bc2a36f400040806713000d14805407631400500229cc000c02c2f40028131334007a08114610003088024081fcaf0002f0800c2dfcf800de4ba5ec0150080013769412c81060915f0004e0a0aac0018080018d8148b482720801073047da0825ea8322c015a842b5000140805b19005ca88046200ae400140801d690067fc80120211d00022080017bd015d4804228105800a2129e7c00aa0354d0001c18dd88000c0801ef7000780804e,
  0x83332500032c804208005d10026a8803c1c2ca000a6172f44010a748240004e056bb40046878148000c08006fb00a5008122087a42900008c8354c74dac006a08904000420801421005acc8038c366bc000419a3dc000e08099bf004a7880162d0564002609f04c900001080e208001a50656dc8014081ad11000a24809c18f8440190080030501953c809e08020ff0394308150bc1590004008dcf0003c06ce2800020801d2100510480221f5d5000505ba3f0000a0800065082ecc804e214b00009e71d89c004608003473b134880660803d7900051c80b008172450006bc83100800d2100167480842c858400a4516a9c00041005fc001a1b0aa00060080025101466082680821acd00069080d404c588004608221ef0001d4802a08016cf00d8a880440844b550001c080a60a7a18f00000c803e08008bf013ee8801c080026b0093c0805c,
  0xcfb47c001008696b5000054801e0892321000090809808003971da6a08030dbec80006a11721c002608001154dcfe08076080005308000ad2100fd007808405b900003c80ae080546d00112880ec08008ad0e173083400801a69012a50800c081680d0008b88126111a8c001403f7f4002e0411780054080050b0174c0802c026468001e04141c00161b8b800068080092f0024708006269e24012a0773100132892bcc000243fcd8004809e6263000008804e49ba2400120808a8500600880063f2a7c00ba08005a70756e88004080085d004ad080422568cc019208036e301c758852a08002f508004070051dd00040aa9dc00380801d090993bc80640800f5900f6fc804411e11400b4285b74000a021330002a095ddbd000024806806ae7400360804109000c408012080366d004934801e03ade000041d61a80012080037102b89c8042161970004a,
  0x1525c000ac080006b05cda8826c20cbd000d0080076d016e90820c08000c508003d103495900122745dc000a0424e0000208109e700547c801008013ff1b5bd4802a0c1248001a10243402760800a3d05a1d882ee0803fd301720c800a08279ef000b88800c080002f265980803c08003d709bd488008080109302bcb880482388b8001c0800119010fb08002080023901e4c4800408001e72fccdc807808007d300bc0480500acf04003a04f9e0001e0800151080025901077d017a0802969094110806e04b94c0112030030000803cc20030c974c3800100b9e08001a694ba4001008001af041d84808a08004691e72c0801e08000612d177c80201ddf4400645d0cb400180e0b44006e0802e190500b080600800551007c1080be08006077990148002080161500199080281460a0001a161e7c00280802f11007fa4801e08043c7013f20800208000e508008a500fadd02bc08009890b1bac805c,
  0x8068b10002b8801a9deae40012080010d178160804808001b701277080b4080c6eb000188838e80accc00ec08004e1c82ea4801e0813847003598805a4b597400360804ffd02934880184e4708000a9b732400180a82c1300000c800609168ed000048800c08045e30003c080260807a9300163c800a0800959035b2080780805077006ed080201e9970001e0800955c44c44800c1197bc002e0800dc7001c80800e0804bdf02062c80a8082d63d00006480b2083e2eb000150800c08046010092b883a4080c0f1000430802a080055123cad4802e080023903b6a080141293c80004084bfef000030804279da240162080032900655881dc0816efd000910803008000e9027070808408022e101cb88819c100f5000480805f3b0006c0803808000c50531b08022c0e60400aa080119b0091a88040445c38009808bd1c9000028801c163650002c0bda48002a0250b4008208717cb0001208024080002b09a3f8808c,
  0x800071278a30802608002a162192c800408568430000cc80240816dc500024c802c4e3fd40016a2f9300024081768000e76e7ac0022bf7a080038608ac8004208038c900da8480d60bc9b8003025df8800da082169b0000dc80ea0864bad00004080ea077534015a083996500010880aa080226704f2ac800a03acb000240800557554358800891a9480016084807d0000b48084349adc00560801fd30008f88046080011504bdbc803e027d3000462f6dcc00c8062e6c029208005650757508110080064701379080d62e7484009075996c018c2a804c00380205e4003408005d138120480622cc59000340338b8007a081aa8f000cec803613ca08001817d20800065d374c008e08002e300771080080800755004300801e0801bd904d08c80ca0748b000cc037158009c0801dc50e7ae0836608012c1003534804e,
  0x8005dbab9ff0809e12ec5c00160c541800205c8b08006008000350fb3f8800434ac40002608008bd09c07c8048080f5cf003d6480a20807f5b0002e0813004c14001a0547780002ed49e14012c082c77d0005dc8012080017f010a2883740803b0300044082141daa98004e0cb6f40008080016700fc94801c09062400d2080005902aed08014083de290001d8800408000c10163e0802410e8880006145434002408029830133bc80780800dd514166c805017c744000409006370000248026080061f00b8a080602106e000ac10c548006e12505c00540800fef001da4803a08002650a10d08008083782b000140808408004b105e748804e08005bf5df85480a8082102b000d1c82dc08006fd0089448214054c240066081524700162080181f2ff000420403a4002c080181300632c80160800a57063948803201e85c00a801ae9c03ee08017e1001f388024,
  0x80026501206c800c08003d77e35c4801208a3d800240811087003300804a5b3e040028080013709b1e480380800e873207a48010c78c24011ad8f828006c08000833ee680803c8e1778082a0802807010f548012087a2910000d08010024990004423b4f8001008354fb000108804a159f4c000c0b57cc001004a31c002608078bf000590801e0803c4f00514480f0d9b34c004204d6f0000609099db000014805e1f39c8001227f68400060800257046e48801e0800a6100ec4c80240babac0008080086901682c802808064f900036c803008343c005c03c04c001c579d74000803973c006a0801d8706a50084a602a16c03120800b3f0028f081c0091fb31000030806608003d13729cc800c43980c005a0801a9300592880260ca594004e08000c5226210802808004490f9cc080060825955000264801408000e905cee4801008159b30000b4801e,
  0x815d37000504802c051c8c005208000df080020b112471003c113e3800124a1f84000208000d311ca108012080719500061c804828468c000c03b834001e01fa0800340801ce104e960803c08010930189d8809608057ef000ad4804a080031d073c1880100bcbc8002607ea34002a08053ab0317988018080ca93000c88802422c01000dc08016f90ae5288054080055d010170800e19a6b4001602e698007208011e7002d2485fa080007104a6d0801a08fd53b00001c83240361cc007c080139f00b4fc80480806aa3000c848068081978300136c802a087bcef000028808a08045310030c4802a080c8cf003ca080040801499020718803c01a8e0003208002692e5ca4801e080020b0214008010239e2000440801835011138803cbab560002a9abe740030082487700022c803c080051719cbf48028080066500dcbc800208040310015e0803408089cf004ff8808c081e2390003e08016082743100009c8018,
  0x799c4000c44de9c80086081068b0002a4807e0865fb9000050800408010251194d880180896341000018805c08020b9027ec080480918411000010801c044778005c083dfaf000040803408004a3008478804e3f4a7c00142e94bc010608de173000048801286e56c003e08002410800515011ab900d008269801b608018d7004344805408010a301380c802602738805d40800e1d070a408056023bcc006c183de4003408002e700eb1480d401c7fc006c0853f09000064808e080481900046880088ab7b8003008005e7080061f003489002808355150001c880840f5eb0000e0802b4b02f5b4804e08007f7021e6880100b91480006082575d000624802c0893235000094803401c1c4004e06861000d4ddee88001c0800377005a308072097bcc0020082ae11000d6c81de0c5e5001fe0802f7d000684845e08000531d675880c00767f8004e080102b0ea2a4808aadd448002e,
  0x801c45001094804e047c20001204483c0024057ca4000a0808e7f000ba080360206dc0038044014000a080018d0403b080906744f001509388b0004442cd7800582ef518000808000492745f880542f7b80006c043eb800cc084550500035080be1704b401d0064274003c08120df00022c81aa080552b0035a8805e01ae44000c0833a01000384802a0800fa160000080f80800095043f30800a529cd4002a32ec3800300806be1015978806c08001df05b6b0814a83442c003e0800b8d0c99a0800c0b13e800e41ca48000460411cc006e52014800ae08457d9000074804c080320901629c82060801b31214d98820e140e8c00240804ce7041604802a084ae0005c447b3800180b6a5b30000088072021de40028a1235c001208016db004920803c080052f01786880680f46b800420216c402ca,
  0x80013d0d6dac80200800c0b003fd48054898cb4000a0409f8001e080244d008b2c80440ee9ac00b4080116900c844800c0b258c007601e048002a0434dc004224bc10002a080327503219c81e0026a6c00b60810631001850839c0801d1b04c11882bea274fc0156080023b080045d01c6f1003a1148c4000e080024b1340e08022080707500081c802a0800c5f03b53880500800d8d0050c8805e080302905916c80240820add000fb48020080d469001024801008295c00020800067080044f03d401000a080082355ddcc800e0e311000be5a47c4006e1750d8001008001df0f63d880c04b96d8003e2f65c4011208000ef033258811408002952b0650804210b06c001208007db009378800202dab4005208546250000c08510080035b029760802c0800599021328803408516b3000060801a02371c0028081da230004748002087b23b000038804c044040001a0bc92c00a8,
  0x80bef3000410800c0b7fb8004c0804115009fc0802a080661d004614803008036590428ac800e024af0002408003fd04eb6880669ded24001c020004002a245e50011069caf0000cd06f7800ee15b37c00c8082092900025c85dc080276d00589c802a0802821000e20804c17d1f800084d8fd800340804b77000a5080200800d3d0360d0804c49747800b48305b0003e326d74003408936c7000024805608137e10001c0808e092e34500003c80e411c34c005c59662c000408003ad006534810a080042d005848803489ece000486b54d00090039a50007408009a30017c8805408114b90009e0800608018c7023c2c807e080963500bc48800408004cd55da90822a0800f2900522482ac080bdef001ad4803c08003a1006994800abaeaa8000c12b7000078051ab000b008010bb09ca9080e80511e001a0080189b00e960800408011050047288042,
  0x4e36c00240803feb001d1c802408037a300177c800e081bded0000988016055bcc004e0802ec3002f10800609d77c001a070490003c0800fd101a97880520800e2119866c80140802d9d0075a4859e080000d08001251afe5101520800029080040f2431f500040475740012080040908005d5003de1001e04707c0102208ce000a20bd72c001e53b9200002840334000a0806317006918801208007510d9a1c8012080092500210080320806da50032a480469422100168ae5940009008000a3588060802608000f10800191030305004e080a2a9003158801e73789c00240546ac000608017e9000cf8802a08093b500286c806656bf18003c0ac130001c0cbf8805fc08aac77000020805a3fe5ac009a0801931000ee8803e0faab4001e36b3c00022027e4c008008001a35cbbbc8058080094900b78480021eeea8002403800000044e3408000c08049e701aca08038,
  0x26ffc4005004727c0030134f8c0282089f3b90000d082c409351800f603509c02fe100003d8cb7a0804a14d43c000c6533bc001e080069d8a3ce88028080013701d2688018038b98009c081434b003c008002081093d0000ec80be08000492f1d80803e1bda8400240812bd100026c8046084142b0000f080120805c0b000aa4800c0804c01007e54800e0d77b8007e082550b00008c800a0834e490000788054de1da00018100170005a147e34001e2d7200000e08000df080016103bf550030080047f00d444805a081720700019084500937a5f0000108072900db40048082683300008c801e083cfc5000280802808002830206708108080018508002e700b0a100900811221000900800c080494500241880b419de8000440800d793e89288046080d1d5000174800608003f51bd7a0804e0800679005fc48012080016f00c4e08014080018dc6ab8881f20800347168e3c8060085fc8d00002c804c6c7bcc000c,
  0x802011002f5c814806cedc00f20801e01004d9080100801951003ed0801435748800780801169001ce880040809cbb000210802632b6fc02ce51de4800fe080618700554c804e021b3004a43b3008000a080610f0266c4807801bc9c001216fc20005008005270032c08022097f91500000c8024113e4400020bf2700052080038f01b75c80e608004810493c0800a08aef40002080044501190880a608038d70038f480080803a2703dd6c80465c70c000ae02fff400de081a7590000a881220800b2905614c80ee4cbee8002609851c7000014807809554c02e2083358f000298806a0803c710061a480d80802a8900198c814c0808a770013e481c80800617044b54805e0800449018120803208062090009dc800c081068d000f1c803a060930004e08014bd0bf9dc804e046608001402e3f00024081b38500015880940822a5d0007e0800c5f47c800060806d7b0007bc8054,
  0x813d2d0031ec81bc080082900adc4806e08020ff105d488018ce1088003408000a303c78080260535f4005e081495d0009a880b6080472f00066483ba02cb880090080481302150880600803ff1001708802a0803d3701fedc801821f43c00a0080faed0022148036113a1801620802291003744800c0805117002cac801808000a7080039704e51d002a08002090165a880205aa49800600810f0d0001a8819e0c9ebc006a08067790002b880180806e3300a9f8806c08010910ce13080540649f8008037c628001c080912700b6d080360637740032080049d2c73e08040080015b0671a080380800617003b30802e8b9c8c015c080100f006e9480de1df6a000020800185011854834008001b72b383c821009491ad00000c804408023950592cc801e0807e730003e8807003eb380038080139100f8a880281d0aa8000c080004718858080120a5864004a08007db00c118802a1383d4004c18c48c002c,
  0x81e3ad000600805a0800167080023b07f64500065877c0003c082076b00094880420801697002184820a1f91d0007a03538c001008005f30113dc8018076b84001e087bb9f000030802c04fc78002a08014e30011e480180800b03003314808a080ea89000340807008000433415e08062291a3c0016081e107000090801aa67fd40036080020b00da90800a464bec004408001b10e584c8012080018d080022d0b10d100dc08511e70001688012982aac0084080043f00936c801408428c50000dc808a6eb19001f80330800030080715d001220826a0801d63050bac828e0e5e1000d2080251300a1fc800a06ab18000630204c000c08000c7029bbc803002cf640036032628001a108cc4000a0801f49011f40800c083339b00016880180829a37000138805403699000740808f3f0007e880d68679e4007a0819309001838803448d2600078079a70007e1318140084,
  0x1132f0002a0800397014c0c80040800623004e6c8066070c380018080084164dd7881440800e2f00a770803c24b118007e0803a2b002e148044cbb24400340626ac003c080a301000354804e0e299800123cd2b400d408c57d700003480640808c8f000bc480380d6aa4000a08012fd00264080b4080008913d958800c0807d530003c08066c5b3bc00f208002ab2500f0809408008a50040f881b80800b9302a84882c4080013d0485308348079ae0002808003f1006090800e6869cc0006100001f08000e90fce69000c095a6e70000108058c97b6000440802a4f005cc8800a11c964000c080706301a70c80300cc99c00420802063000c7880300801ec502cb68804426a16000160b4edc00142dbf5c00280b03dc001e101640008c0800241080040700bb290094080380500618080200800e7d025c40801e0f545c000a080077301cf508230080021d00b2f084180802e7f0a77608030,
  0x80e575000150805a02919c001a1e0ae800b2081893d0016a4803801ee0c009a853d4000f078996000b0080959b009500800475d33800bc081350700028081ba0751440386b2e100002e020ae4007a513430000a37824c001a08023ad00ba988010084de9d00010880620586f400340804c15001aac800e08000b35f3e00800c080005304f2b8801c7b2610001e45d164008408000e3079e3c811621dac00010c656a0000894abf0002e22ebac0056080229112fa78800674cc1400a802373400400ee164002a599da80026969a94006008004c700b70483900801b05000c9483cc08001f300af6c802a08027c50073c08042375a64000413e564003c080051100fcb4801208052450021788006080236b02166c8014080309100059c804c40008c006c08043c700039c80ce080253d0031e88010c3dab80044,
  0x80009522576880087f47280016081f49f0006548054080460102da2c805403e4b40084080096b0088a48012083af0000c34c4e80014080103d0016308076082deff00033c801a0393d0006c04934800160801bd7023e8c8150189a5c05300800c8300164c807008018eb091e24803208071510004d88016080082700510c803808082b50001dc80fa08003b3003c188074028db0011253b20c00d40801fa50d375c80a208d76bf000020804c08808a30000d8804a0eb724003c0b39cc0016080b0050001508042080012501719c802a08016150093488024080adcb000450808c08017230b08a880540800293049eb080764c728c00680ebdbc017808008050b6d3c83ec25adf4003a08a41490000188102080052708f034806208001fd0800377015011001008042430311d080080801c13003100800684f514000c20761400d2031ad8014405c4d0002208006fb0089ac8006079aa00018,
  0x8087bb00c8b88026080006d03fb0c80483fea34002ebe8ed0000808015bb002920805a08006bb01e4b48046182fa0046414427801b608008e9142f6c822e080b15b0016f0806a080f8050024b48062080bff30014188060080184907a4f8803408000e5bd28b08014080002b080028d179919000a0802051041334801808006ad00e6f4800608065f300070880801f80e8002208007bb0dbc9c80983c7154002e0801b2f0009d88048021bb8002408132f100099080963263dc001a0801a17124730819808e4d7300002080287e8850000c080263500628880360800e7101dacc80600cd704006008000351022dc8078024aa400187f9c740006ace36000960810e53002b5c802a08010a302772080261aedd4007602a438001a0809995004f5481320802ec10122f0831eb2c26403ba0812a370015a0800c0801fe7018c9880640801b730015c0803c5b0b780030080801d000a98801a741adc0016,
  0x8011ab3237c081b00823bd50010208032080074505c62480540a678c0072080166f001ff0802a703a84001e08119750012e0814e0855cc00960d693801dc53db60003044f680007005e320003c08051970050e881b6082ba8f0004a4809e0802983001180801230c1640006081805300053080121e4324005808017e100a1048008080007102a5d4803608001a301fc0080e80800407674c708006080672700855c805c375094001e0936fab00001080ee08187c30018248098315f2c00a00800301035a3c80140d65a40082080963100bad8800cb83fe0009c0261d8021e081fccd00039480de9a98b001960803745001f2c8018c50d2400060830671000078805408003b345e2e080543e4528003c0814ce700024082b808001a30202508072080040900ec648110041bcc002a0542c8007e0805a2f0004cc80040800a3d003abc8012b89c50000c03be080048,
  0x80a55b003aa0807c1e49c80078ae9798003808047bf000c6880d608059ff0020dc84d408015cd0217d480140461fc03c42d46bc011008017330119cc803408010215471048006080052905e7d08014080118d00ad38800c0802573002350808e1c06d400140807f15010ad480300efb64000a01a298001e19e5c40036a557900054080a1ed0006488014080045d2b6b80802482094800245a9b5000220d0bcc024e080118100229081ea08001330ccbac8146080006b080009719ea11001608026c9003dbc80840800e5705b884802c0807e2f00833c80040a4ae400740d6c3c027c22aaac017a0a8567100000880280d83a80026080244d0bbd14805a08008f9005bb8801208ea39d00005c804c03ac2c004208369950007088030748968003e08001b10a7ef4801c1eb8a4002c080017b0355f4801c08011d71d00c480cc03ba6c00c20642b800c40803e5702e1108198,
  0x8000bf0161e0814e03b76c03800bc6ddb000004804608002877441f8801a080038f021b8480f0080535d001b3480f608003cb020dc8803a080276d0288b480920804459001c6080a60b1a44004808069710072b480120804bbf0376e0805007c60000a008000c13a14c0805a0534e400800c2ef4011e080101f001e908036081ab8b000d448038081c7350001648012a3f0f0004c08010fd063af8805402cd9000f20369bc0120080dd39005254827c080263b0bcb948216dac72800281f60680002049c240040080a3e10042848036080013d0120d880c60801945011cc480840baec40020243a1c00280802303096234801e06adb8006e0800a490037e4801008224830000b4802017d1cc002e080035f050df0803c151d8800180800b6502c988803e241f640004080090704fbfc8032038a80000402ca48002604962400dc0809cc1000384800e0800dfd1bcbf8803c,
  0x8000c11238b0803003581000480c63e000345a0648005608002ef01002480fcc8da84008a080078b03dc00800406a308001a0800e4b0023a480283bafb4000608001fd25f84880180e24b8002008025ab007af88012bd6be400820800ed126763080e601c75c000c0837f850002bc8070082aacf0002f482900cfc140402987028001e08032b30033748064080652100dbb4803608026590283f8800624b07c00c608052930274e080061f94dc00360800b7b00292880aa78848c00a068384400120800b890d197080540800a570055f8802608009ad03932c800a08e67fb0000488042080153d00ac2c80020827bbf0006e080405514600014080642b00062880301f1ba8004208007ed0025fc802e257988003008001df08005cf0118f9001e3354cc00500800d8b00c6f481780311f400d808014450f5664802415d0ec001482e77c0070132c240056,
  0x83e46b00009c8032080ab9d000ae880342b5660001e08a7b8d0000b48096a9b708000e111dac0118024c5400f8081cde70000a4800a080799100112887a00802e6f00c4588004123a20000e71639c006c080060723152c801203f878001068a1380008245998000c080469d000740809a080767300e0dc803c1c047c0090253f440006080b0fb00505880184e2358004403557000702d0f30001e1fba8c002a1029c000320822543000134803c080169f0010248036089e663000068802e08000f10434ac80364992f000424a00f4005a0801c3d015e8880620800c8301da04814808839e70000b480480801ddb0026648096080092562d43880a21b09e4032608001af048ff882260800293007fbc8126179dc000c60803037001df48002093910001c083aeaf00010880200800c2500513880221ff044001e080011b082728801e3f218400b6,
  0x805585001f50800208002d700511c8022080899500e7d88014081c003000680801606ae3c010e03e5f8000c08000b3205f2080441fd03800660202e400340670ec005401b2dc004a3b0d3800520800025384c3c805a0800be920c4908024080419301e2588050088078500002880be080abdd0007bc8018080fed700024c801e2bbc00001a0801ad5058a0c805ede1dd00014264818003608fcec000a15109800140ebac0000c046118005e09cc9c100000c802c288d9c006018a96400640802c39004be4887e038dd0002808001614c05c080021d9b4c0016082db030000908012030e940014080074f00376480de080654d000dd8800a081374b0010bc802a080a0db0002a0801a026c3c0046b6efe0000808588410000b08028080091d057180800e0c2d291000004801e080023b16ef88804e0686b4000a080098f00688880320937240094,
  0x800f2902a59480680bdf64000a9ee77000360633cc00148f9284000c080c7cf0088f4800c0800b650f70c480dc08008a502d08480a808009597efa2c8102020ac000842787d800080804a8103f668802408005e76b97a0803c53c1f8000a08001a502183480140800e09001bec803031d39c0012080c5fb003368806608179e300010c809c4aec6c04b404e1bc0026040d30003c080006b08000891a9169002808006f70143e88036126d2c00ce080360500d8e0803a08a4d6b00005480de08001eb0800313012b11008a08013f9002b4480e0080122b0024ac804808066b5000904804c08000ad08002650a82dd000e3479c8004208b0240030080060d00b86c800417ef5c00b09cd91c00d2080260f000638800c3b66900004080007f3f53e880a4751d80004002c4000048170730001a080035506ea64806429d63c03023de050002a29a06402f8080017b02fe14801e,
  0x5f870001e335b9400761381c800560606f4003a531d38001e08418e500009c8056034460006a080038b00cdbc800e080024106c4f080b808003a90141c08044080011503fa4880129932e4000c080006704c4b4804609f51003c0080080516413084bed41f0400122a3c70002a08267c70000748006129ad0001c0d6188007808001670218e881c443b5c000360800eb701f6c480060801837011a58800a8adeb40018080023300eba4801403c05c001e02f6600010b0ec80002a0335c4004208003970453d880320a6b740048031574007c08001af7834ec805a9c742800861f1144001002d8940062080aca9000c8880d00813f3f000168809604ff7401940a8bcc03520af380021635994c008c0800b1b0279dc802a08008270adcc8801e0801c9900dffc804e0805bf1000490807c0816e730002288012,
  0x832e070006f4808210000111c5c0080c008ce8000306bd960000202354c001c08c724d00003c80120800f3149a6408006080051100f1ec8008086870b00007c815a0800ce344073080389c998001b6361fe400fc2d743c002410bdb400365495c800640815eb3000420808a48069c000c3a2804004402938c036c08058df00131c802e0800ae5006fd880f0080345505ffe880ba3b6154006e089052100011880220800dd301c824801408022db003394803608000f101055080240ef7980042080018d00c56c803c08024290041b480160801337002340803e08012d107eae4801e080955d001d48802808c1e77000048805408008330086d0801e08018e500797480360900ea9000018803e01baf400c408000ef080020b0116ad013e0800bfb543408837208061c7001eb4820608036b900d978802274262c001a080042d005600807867c6f00022080220f08c874808c087fc5500002c810c08017bf003da480e6,
  0x22a79c01b0080074f06c4a480860800af10027688064d436d0000c080010f07c6c880120337440038027a7c003c0801cb700845c822e080428501fd50820e0805a67000624801808042910032f480600800d8d01ad5480022fef40005a86cf540004084229b000324801e01e2e800080801cf901a3f880480800745afd3f8805403a30000d6080009508000e517925d008a0801dd70012c08008288cb0003c0802821023ea8809002caf8003008029a1004498809008004c100cf9882a41a8470000221993400e4080103f315574801808007bb02269c8018080c547000344803602dd780010053328005c08a10390000a080900200c0033a08008154da774802a08005290359b8807412b3f000285aad400036082667b0002f480144f85fc0012623e28001c027ff0008c08002950cc608804c01e420003605dbdc00180804c55000534800809584af0000148078,
  0x8000350abb10800290a54c0036080015100c320802e080bee500012c800808491ed00004c80040802a5502000480620a4128037004d508011a0802fcf0028a4803c31209c011603197001723e376c0020080127d05d2e4806c02669c0112a3f83000185027a0000ed488ec00880800a8b0041ac810e0806c05000dc8801a0807d3b008294801cb905bc003c0802969000bc4803801c96400de01d3080054080110b117820801801cb5000be177b64001a08004810b4d008072080006b02306c806a03277801340a0ca005100439c000160787bc005401cdac003002b734001a167008004208000d308001c90d6dfd00064664c80012087bc7100005c80cc26bbf40102088f6ff00002880640d2b40005a080da5900012c803601a460001e080040f005dcc804e0800737b67a0880e60811dad0047ec80beb0b50001fe,
  0x8000ad08000bf7fce0100c612df4401140830409000084801a0c79d8006a0802f0b06dbb4800e113b7800be09acb3700000c81269d452001b008020a1001e0083f008001eb00d1a081382efd100002329a8c004e028af0003c08016690021e880361954e4000607ed600018080238f00f650803c08116e70022788006a1f8c4001608044170009c080b00800fd9063e6080060dea9c003a08151630013e0806208005c900689c801899f97c006cb6a53c00ac02426400082c58dc0046197ca0002618bd34000409e15400180800a7f3f24b480200801ad7001e6481300718ec00965bc83002120800eed00119c803c022904051403e2140026080b9cb0011c0801c080008308001cd01ba09006e55148c00300829f2f000184802e080009708008f901af710012086c6d900006c809c68e4640038277684007e0953b2f0000288058080427d014fb880b4,
  0x800fd9009234805409b6ac0024632d6c004e08b0980030080d18100232880140800557489590804608270eb0000b480720800be1012e40803008006238011e0809c080010f08001d3199c99002a13527c00a8080009d080019902ebcd0014623b4c0006080d98b000110802208689c90000cc8050021f7c00c0080010f08465c801806c284000407826400660800c910193988036080011b3574148482bff54804260807385000514801c081fee30008f4801e08070c3000fa8802c02f3e0004c086536b0000d8800205003c00d2080ca250038e0803409cd680002085fbf10001b480280808119000bac800608008334b1c98802008035dd0027f8801c08000c508000e5038d61002a080b6ef001a4c800606c780003808072c70123708004086c2f9000108803208010af09eb04800a08643000380808b91009520804607ee34001226b110002a080062b002cac80060bf310003608004490a71e4808c1b319c0046,
  0x800593002970801e0712ec00aa08008db1169c0800a09db24003cb242d4000c12384c00260800a3900605080660850f590002bc8028080188f016b0c804a76ac60000a024384002c0800061104ef4805a02c18000e80800115080050b015bd107b6062604006c08003552fcd54802608000a7059060801c08045ad014d18807405cf00005408002e308005ad009749002209d081300000c801e0800b5100baa880145766d0000a080013724957c80060808945002cd080380801b47007ae08010080000d255300803e080050b5419cc802e0807859000228800208001a31ba3b48012183400003c063328000c0b6d500054082e77b0009e8801e0807a6501649c80180801fa5003cbc80240802bf9002fb480f60801c27037168804e02f2e400e8080030106de84800e0800d55009460800a3026dc009e030e50019271a9140090081fc490001c4838a049078025803d208003c0800b930043708046,
  0x6699a000fc08265eb000a18802a0809161001304804208115b1003110804608015970070bc855e0802f4b001ae880e40375c0002a055a04002606c3a0002e0805bc9000b4c807a080961f0050f0800c9f96b8000650fc3c0006080004f0c5de08054081c93300023880d2159a0c00ca080001f0740408080da5dc000b83de6f0013233a65c00ce06df3000b816c6e000740804a8900090880240801337008570801c0d7358000e0800ac10e2c4c803008005f3016e04804e08008e9ad54208052c0786c0084083c46900051c80c00800ed103036c800e6b2af800100805b97014568803808083d500093880a823c678018c08000ad080032b01f7e100e4080024b08003b900fef902e20800c9500d03483b436689c0010080f1750029648006080002b080006b50af01000e081b91700070c80400806d2500c6e4800208023f30d8fe0800a055a64006608000490e8680801408032ed04176880280800427033df8809c,
  0x328a40054020cdc0002a87f78000408029f30713a08024071ef8005408013430012f080504d1f1001960ffd5c002c081216d00034c83dcbc18c400920a17d0029ea63b84013a080059301d90080240803f3d000428801e080475100c5d480100806b930076448044080022d006704800a08001b70108c0806608002810529bc801a0238c0002a4b6cf4002a36d6b80006081315300017c80220597a80024732a8000200802e330a45c0803008000e901a360813002ec80004e080010f0a1d0c83de080016700d7b8835a0800107852b7c80081ce16c005a120d70000409d1280048080aaef0012a8801e08000890cee74801e080009d024de080328b17f4009408000ad08005290305f5002a08001511d30408042080821f00882c802004943c007e08005cbd0420080064d3a7400420822921000550804e947fcc0072080092f476ef080705247900038,
  0x806bbd0008ac85280851ec500003c800e080018d08001a3009789003c2dd8d000a00801e6d00d7108032131b9400300807f6d00d06c8016a5f840008008006a1262cc0801c074fb8000208031730092fc808a0a22b0001e3ff7b40016081b29f0010f8800c0801af312e31080261366ac00420800e87025ba0809a080060d0c2f04805608efc83000040807e8ffe84001e08004cd05bac8805a081224d0004dc809c9db73c001c080229f0073d4801e08005c900d2188002080c3ad0006a48022080e16d00132080725ec6ec00740801a050033d4800a0803f0d00b100802c0898d80048a34cd8027a0804c33000c3c827e0800397012a2880d80813c43000ef882700801bef008618808a080244307f3b480ca08004ff49f530802a080227f00183c8006042bd0000208055fd00a26480520800e6b00d668801813624800180811cc50000d8800c035130003609c811900000c8054097c89900000c801a080644f0072b8806a,
  0x80586f003e648024080028105e5248008080018502b4d4803603cb38002412c1600022081064300011481500a9426f00000c80f608001c9dc0170800e0830c4700010c801008334d300048c800e0815e21000328807c08236710000c080320800269191674803a0808c47011058806e081897d0028b480045a20dc00720b8da0001a08025cd001dcc81d2492d980126080326f0020dc81ac082f84000c08010bb00154c8040080024102103c814602950001aa08001391a7f348174080296f01d504814a02ab30004850f5600060097220003408001151bfd98801e0fd68c001e020a00002a02cd24002c080076d006244802a0800a7f97bd008030a22ea000a60801ab106e814800608005110c0dc880440802d0700efc080960800ad9038d1c806a0800449216b40805a86579400180a6709d00000c810a0ee4d800220a206b700000c801416e184004810c2dc00d6080010d0800137072de101e6,
  0x8056170312fc802a066db001b82e886001c60807c8b01605c81ce08000491f80d88014188b70004023dab0001a16a0e4001c080337f000b34802a0800151019230800208006491eed7480100ec5440032080033d04bdd8802a0800607addd9c800408025430046ec80440806f9d00b704800c091e28f00001c8042080550d00a89882da08031c700173481ce08128ff001de88002080018d06a27c801209624cd000010801609d35c004496976400100800d8500522c84e64f269000080808321000460804608005cf02018480200805e49010d44805a08001c10399a0801e0808fb3003bb4801630bdd8002408002ab01aa90805a084606f00003c8026081052f000530806412e0b800020801bc5004d6c8016047538005001a7c80016080010d072b9480b008006a102be9480300801183032c2c80b4083ca0300011c801e0800593062858801e080020b00b764813808014a1000adc85aa0800167077bc8806c9a04d00042,
  0x2c367c004401b26c0042080243d03ed808070247020001408000e53f630880285031d8002001edb8000c080021d2e3250801e088d6070000c4805ab334a00094080006d16f608808c08009e30844a0801c064b180018080181303ddb880d20b5164003208006556e56d08022097674004808130690016bc811a0800425d891f8814016f7980012080457d0006a480b8210ef4000e08095b700ba0880c008001071bf23881a8080051500d84882940ca5000024084cb910003488014080035b009a10803c08169d30003988030080bbed0054f881300800a810531a8809c08000679418e0801e193efc00020290e0002a080c937001d84800608036cd04d680800a080743900216c801a02a568001e080527300ea8c800a08012310020e8803802dc58000c1a2f6000c60bacd401200826f3300007c83ac03df8c00320803109046d788016080a4d1000ec48014080313900503c8070,
  0x69a68001ac9253400361ee3c8003a1d3a3c00601a6cac0098032fb4010608009050451f8810a1e06ec002e080025f1353d8802408086f5013fb080140814ea5000d4880460819fbb000a14800208286a5000718808e08016bd00140481b208012370013e8811802d7c8038408006a3235200807e0805053006ffc80e60815233000148800601be2c004662eda0004e1005b4001415643c005e080002f0a52a08008081a65f0009b080700472500008080062301ee608096089e1110000dc801ec73378003608ddac0004080059308e58480480803f370003fc8018080095f0c492c80747cd1d4007018957c024208014e3002788806691799c003098f68400400804f3f02751c80141d32dc008ad47ad00148080073711ae40823c080d29d0051e8823208000f177fe2c80900800529004c8c8002100001d139ac080700801ab9027120800c0560e8001e,
  0x8007b5073a6080b2080030510a1e480aa08004930049488004044fa0001e400854008aa59ff007a490244800180ea46800200e106800060a6a2c000a025008005c08f546b000040804e08cfecb000064807c034ca400440e396c0012118a00004608066970023dc80cc0816d770012548062333a28000c0802063143b00801802287000820803c71021f3c803e0800a9900ac30800c08023030dfa18803408026590b4ab0804e080046908004a30081fd016a4c082000124e808c003c041e840006ca2868000c08002c50b806080a008005e713e66082600886a000060253cc00066313e80016083e6ff00051c81020800abd1352b883360800bcb68e7ac81d67e08c0008e0809665000504800e8519d8006024bc48005e0800b650050c4805450070c002008111d3001f9c805408012c10040dc808e080024b09d9e0803204856c0022,
  0x42aa58000eac5694000a080058101a02880061d00dc007e080534700087080c601e354002a26c910009007419000540dd808000e2977e4007e0bf57001e4a40988040208010fd001cec80f60411480008317cd8004208000e501399480100930b0100000c801a08ac5000282c952000080805e4501a0508016080366d01c674803e01cb0800520804a0f00b8d48014080146f002e9c813c080012502ff94803e0800355080038b0206190064084089d0000608060080319f003d20805a080fc650002348020080110b0d1ac4822e0eb330005a0610c400d20852a630001e880eab4709c008a080317f045290825220e7cc000408005ab003234800c0800923b044ec807225e40800264249cc002eb4eb800006633ce4001219281000561ab34c000608008f51140e8809a08005fb0b8914805c0ae934002208046d3001de88044,
  0x803a2b00678c80240801e4f00a3a482760803551006e7082944357c8004a0c4f5cd00000481500805cc30086b484120755d00002a6099c0006024fa00040080353301afa0801e0800c07005db480500807735005d7c80120800d130069a08004080061f15bbf8801201ef240002580c900060080009706fb308030280f3000280800de70409808126080107b52521c801e080121d00c8b8803808092470026c881c8080079f20f798801c07fa40001a0803d3700eecc8072045e78000a08001cf08004810166ed00260800e870272688058381528004808052e50191b88030080051b00eb08801e6af92c007e080152b0270f082d8080100f0031c082dc48353800e4080160700e8c0813809820650000108006080134f24a57c804e0822f870000e880161ffd4c002c1dcad400a008003010050f48012080121f00e040800621bc64002a08001cf2198a080186a66b0000608001fd00b3c480a20800a7b2969a0800c,
  0x3f9a800021a24a400063ea4d80028614238011a60651c02e862c1b401681b1f14049a3b04e0001e080904100086c802847b95c005ccead7c003608001b700cdd0800a09570c00200800b3f00538480160800aa90341108002462cbc00220800d034be7d880d80804a5703e358800808016d91dc9f880660800a7f0277948012080455300899880303edd48000c13d9c000100808365005a60805008629690000808066080a9eb000334800a5be960008634767401fc0219cc003e2030e000b4080bf33009008804232134c01d4080d01f00020c8186080e23d003c80828e1f33fc00107542e4002a080443f00ef1080180802ce90168c0807e4dd0b4001405fb54001608002cf0ce49080140c8af8006c08051df0050f0803408da03b000018800208016971a29348006044b88007c080032b2caf00801e0c2e740030,
  0x52140029a08008590025ec82000f4394027a7ea488004a1a4e140150087dcc004c142c7400300802ed3024ce48050080028701f934800c080169f01660c8016215f88000c08006fb05f5b081260b37fc00720874fd70000c08024080bb09000738800608007270223d480088c708c000a080128f001db880262886740012625d78007836c3c8002a08677470000dc800a0800757006900802c05099803ac08000f1015d5084fa0801e3d0784b4807c0988a400200804955003f44801208000a3047800801e3a6d54001e27a5c8005a080049300845c801608034c902d678802c0800a310d92d0807c0807853002e988038080079d01e878803408006f108ef80803208003cb00f80c80180825613000bec809a080040709b298802a08001cf00a5b4800e1ccb3800280801003177498800808009490111688006219d5400040824cfb00042c8042080010f028530806808015f7018280801c,
  0x80258d000b5881080ef2f8013208000a702df548018080521500572480060800e3517dca880540805c4d014e80801a08169870000c4804c01a2140042080cc91001770800808034e10558a0801856ee70003c081241b000f988058bb5a08000227247c00160800fb55f62f8802c08000b5104bc0804808003a10145f080180800d03043780801805a250003c08050a1006ef880100801039007d88802c03baa000c00834e290000a08046080033d00b5a480cc21db84054e05fea0003008003b9081c4080a809ec22100001080ac08038e10072d880980802b8d005c688006748ef4008e080002f22ca40803e080116f20dd94800c1a95540006080045d9439a080720800f17019274801e0816a59000100803c01b7a8001c30399000962bbb04002ac176d000ce08001a506782c801c02d5ac000e083ce4b0005e080c60838b0f00076c800aa251c0001803c030001208001bb0110ac8096,
  0x8230290000a884269a93ec004e0800cfb01d6d08012338754012c9d137c008c4a054c002a04a66800c6080abb90037dc80ae039a00009010966000280800a9f003990802cdc1ea800120faba400ee080037100b3e880c0080004f08000ad0b57e9002690ae940018081c1ef00092c8042ccf928003c10ae4000668ab90c005811760c0020254fcc000c0ddd940012113ac8003603dbd400060801aab1b66108090080ebc10008508448083f9590001e0835c080038f0099e8800408002bd396960801a080039703b434800c0800841002504801c08009051d22848002080188f0026088010080fe1d000f1880140207d0008808000d3016380800809db1cb00001080ac08020a10019988018045f780002ce1ecc0072080011906c800821a678864006e080011b029ad0800c12a468009a062f04013806b1fc01940814f45001c04809a,
  0x800cf70011b8855a822734002208009a913f260807208002e309bde480200b2d3c002208004cf12afc8800c1bbca0002a055b3c0066080013708001b708274100140800d3f0612b8800a080035f0375fc804e08018d7000c78800c0801cb5001410808a069a74001408580bd0000ac801208009ad0787d08084081a64d000248801c7390b0004e23a48c001a0a3820001c0658680006080044301d9dc8066080036d904c508026045f94000a23d6f0009227bf5c004c0486fc0072030630001202bfec002608005150146e0802808019c720ba7080262aca3c00041224e4004809ccde700000c803222af48009aa9929c007a2bbce000220802c0902ac3c803c70b68400182052840048572c7c00440806997007a74806a06eec800682d93c800241cedd000762242ec00027e0340004c080582d0027d88138,
  0x80413300066880401de008001a080bf7b00076c800a0802c930005a08036035e2c009c8ab574009e08001330cb0808082083f18500039c80563607f0001005feb000a883e0e000921cc31c05da02a58800c82ae0a8001c08001e7963840801408001070686c880040803659033390800808010393b5780800a03147c00560886fb700004080900cf8e0000a169b0c00200801e010a7dd4804608e74000420800827001d4c807a0b32d230000088016047b2c02a867770400043d632c003807d2dc005a080062b004ae08012080580f013e6480122f1f980078535e0800480800eef0808788124081ebed0006f080140a641800221dae94000e13e128000a08000fb6a086c80260800b99001d38800a65598c007895400c0014080179b00d6248082120d68009e57689c022808009a3698f0c80f00805fb3017f5c809a,
  0xb20df8013234decc000608015bb097658800a080a0bd000384803ca5828c001e32db10001808005bf230700801e03680400080800d2119f48480460ce80800b65274f4005e0803fe9000c00841a0830df700057c80661149000014080ede30049e88048080055705bbe8800a03369c000c0a566c004401cc5400f008dd9400460839e7b0000d8809808102fd000178800a080094903ad34819a026ef000720809275001c9c81aa21dd0800880801b83008d18806c08001b7021ab0800208001a505828c80281a98d4003c080039704e714802c04e95c004208041770197a880224a333400260808edb00026880b203591c01268760d800240825f930001e082120801f390009ec80eed508a0012e080c3250004c480e41d4f74002e08008dd00d9208122080059918c68c802e08002a1266c4080141ed86800160800ae7001614803e1276100024,
  0x80009508001e70185cd0052082808b000be880386eb108010c08015d70e26b0800218bec4000a12aea8002a2d8dfc00aa4f309000a601fca4004a42af300058080006d0367e0807202d93c004a08000ef146a5880720804d6b012ae4862e6822a80038080155f000b68805e9201b40056075a30008a52504c003c0670c400220ff0c000122b12a40036082c4bf000390804e0801d7d0240fc802a0d9ec00006080161b099714800c08027c50cbb14804e080032900780080c20822d1b0001b480180cba2e5000004816069c9cc000e1741f0001c047a7800021d7b8400cc04a83c00b8080125f006774862001d54c006601f52001c00801a05035ca080aa08068bd002684801c0800c890022bc802a1dcf40001e080017f08005b300bbbd004a080044300c590801c0800943003ee8802a08019491d64b4803208001250df40080ae0854f3700022c801e,
  0xd436400180801a2d00a4948012137f2801040807a7d00584081020801979033a048082080002f128568803c08011e7007440802c22e17800c43661e001ee08008f511edcc80a8022fdc00dc86772c03da043a18004c080141b005610801e1857fc00140820795000a6c803a08001eb08007e100ab490038080013304be48807c27285000a2080044304ef3c800608012fd010fe080122ae84400b60800c0b012d90800c080928d0006c880e4080006d70f5d0805206bfc400b00856f1b00005c8376080047f005940800e1c510c000c081f74000c058d0c00840af54402e04c9cbc003e1eca9000340802c570b5638800e38f5ac00400828c4b000084805018f0dc00d008007ed018b64801e080112d002a30817c080135d00ba68803008052b10006f8804808038a7068d588016135234001a02175800dc0810bbf000150800e524e54002e08000830fb508800e,
  0x80166d01ed28810e44937400361f8140008e0800abd07047c802016e94c001e0804c670007488034083136d0000c08024144768004a068ecc0154080328d000dbc8036288db0036208b0c2100001c8226081378d0006c0818e4268a4004208000c7014860805408041ef00d3a88024080386f02df7080880ffba00024c02ad8000801a8a8001602b7dc004a079d980018081b18000a08003290af20c801e09032b900001880a40418400046080048b840fb4804402cd1c00280cdbcc002a05ab2800b601ba5401b40803d21010914824e40f67801a87cf6f8042e0801b4103d69c80300800377018634800a08006c50b0ad8800608009e305a8c4801a06e498001e0800ec3016e94805e08039b30135c0800e08004a903cf4c800c0800409030694800608007c30e3f80800a08000bf03bfc4800208089fb007f7880b20801d3904833c805a45c630005a,
  0x800943105900813a095552100002c809405d75c004e08003df05e218802c086770004208002cf0c45f481ce1bbf90056a08020e300c34c803c0805e070021dc80240551bc003008066c500078480460849fcd000210801215291c009e94a050001608000ef01a43c808008182b1000b2480160802b310009d8802a022d7c000cc7d8a4007e04b690001e0800083034cec80540800a930023c48026097d800034194778003808055e7001a6882380800b6502d2888084080128f01509080320878e3900008c8076673320009008023a7001ec083c00a4ac001ce2518bc00c208052bb0060208034037b1800360802f0b0097d4804208464c3000168800808001f3bacf58800c191c2000a209dad4000a0f1f9800020809eb300064480280801c8b1ba19480561b2d0800362e03e400240806a7500053c8078080863f003e6c803a080035f0800565004711002a19d7b4004a,
  0x8010b130594c81c205f178009e080327b005a6480040802513010c14801a0801bd101e28080d00804fcf001b60812612396c000863f574000a080008b08000dfc1fa714014080078b5fc288804003421800260805ea5000fac80580800b6f009f24804408008ad0cd1b48078080684d001a0c803c026c5400341a6724012e0824b0f000268810c0800071066300819a0800e7100ab7c805e1270b002180957e0000a5c8d34004a37f8280004080018d028b30802c09eb323000008807e0810a750014d482ee08009c7001700804208af55b000034802e0b63a0009008003fd008d00803208006df0652c4805e080004708000ef9033610036080152921501c807408010f106e0ec80a6309540006c0812ac7002f2880240800edb00606080ce08002815d394c801e18bb8800b8059298004224b52c00120804043016950804e01d13c00023ad6b0001e669674000c0800ddb03ed7c800a912fd80114,
  0x808207000e348092080b5790005c08160080063d01068080262cf92c004c0b72c40008091613b00002c813e08006df5bde70807c032a480164055af000645a1608001e080071316f9a483de2d3b100030052b30000e08006fd025b1c804201fed000f4080010f0120788048041d18000604601400205236ac00166d91a00026048554002a374800008a58df440078019eac000608006cd002b9083541925a800340800c25009de0803e08286401aad14c50001c0d3cc80018080010d2bd9e88012274c8c007a0807d1b000610801608038a70019ec8038080732b0002bc802aa31da0005a0808ad100097c8172080cd9f00085882009e1428002418000076a144080820323ac0002080016102f0788058080118323d4f88048080008b0a6968800c080657d0008a0808c029a3800b205981400140800493003f0480a0,
  0xf452402e27a0eb00048033ea0002c617758004c03ac500066080002f080008387e6c5022e080019908001eb037cf9035a7353540036080a14100049880480801c3317bde8801a19dad4006614e558000a080628d0017f480960292c800380814225001f8880180288f800060802ecd00729480603d283c000408093b5006f3c800c94dff4000e080268f0099d0801e234034001c080f0c500063c80260a2e9000120829f5d00086c805a0822dc30000f8809608013f9000d6c803c3cf52400960b0858003681c344001c02edc400624cbe60007e0991ac0060576c14004008080c90040148170080534b01cf5485c8080141b001fbc804e08001a5080024b0aad490018556b78003003e808001a02a40c000408009f707068c8024195f2401100812037000c1c80400800e1d00adf480320800ce3079dc080b4049e98000608002f501255c8034,
  0x4a26000046080013d0d4304801e05af1800421f0104001e080406d0005b8804a080550d004b2c807e081ddbb0013b8801608005930e2194800e080095f0048a080dc08006232e9ae880060866f9700003c8008080363500be4c80340800edb0cfc9c8066080004f08002e3249919000838ca98000c3bca50004610b03c00800825895000104802201e66000380800dc71d8210803c080007f052828808a14bcdc05460800bb91342a8811e0c90e400120800337453b588012198e1c00620d5910004208282f700055c80a6080259d00f00080c808002cf08007c900799100460823b7b000294806e0815133000c088004c9c300007e08004eb1ef384801808070870068ac800e49c478003c0800e174ea7c0800a0805d6d0006e480481bc114006e2213c0000c0a3557f000008804846e50800040800d01004d1080480eda80006c0860047000048801a64b2ec00600807eeb006464807c50bf440024,
  0x381238000a08004457e462c8098028ccc0010081057300051c8042080007f2c69d080c6080040902acb4801a8673d0008808001370b316080c80800edb002690825808018b901e220802e08089b3011b5c8102080164f000e40808c08002bd14c42880400240a8002408003d18be7e08014080ddbf0012c88112081c17b00033c83e0026f2c00d88cee34001c0800ddb00204c8002080009d08000a7199629001e03901c00580364440024c946ec002c08162ef0002ec80be080008b35b8608048088bd8d0000f08012080092359e92c800e08004b1009310806c080199300197880360274cc01e602c600003019036000720ceef4009612a130002e03420c001e08037450006d8803e080ba0d0009ec805204462800240c1dd000060802d6501b14480060800dff0191b8809080cd1800900c2838000e9a2334013c63c72c046a0272f002c8026ac00020,
  0x80146b06f8e88014588bf000644b2ef8002402a4e0002686d4c40310080312d00570c829a0800eb7004a40816208004c7d9c4c48006080222100099080740840421000538803c08005cf01caf08036080253d00856c80064d44480094084f70300003080480806dc10002a0803803e35000849811e8004c07749000380e7fa0002208b73790000248032080041b0215388046a3638c001a08007cd04a8888072091f1e900002c810e080132d0b74e880541ab8d0002a0804e170003f48010086335900003c801e080058f0286e0800808c0707000070800608011593e0e3480d01a2e84006c41aec4032c0800fb50113848498080cf6d00047c8010194d24009e037418002a0802051001c6c804e286258002e647acc000c0259a4003c0813e9b000744800e01e6b0004618d20c00120810b5b000180802005a7400010080012507f9e0805408033c1036f4880b0,
  0x800c770011f481940801d5d04b52480240800a7b00764c809a0802063065a608038094e151000010804208006a3064dd480220260880086098df4007e082f92f0000e081540800a8500655880267577e4003c08059f502eba4805a0800833b62000803a080982f003da4806e0800241009dd0800a03c3fc00320800653025648801c0800283070e00807e080f95f00135c804a0800c110068f08130080017f01497083fe0808be100055c801c0800c310027b4808402d26400da3856a001f00800871057cc080061412dc003802a81400300809b510003dc800c08000b308001df015dc5000a18a8a800320ddb1c00c0d4b8c400e80bb86c00720800a31922da0800c08003e50146b88032080175d0024f4824c08084130004dc801e0a5a100054021f38007608003b306219c811add1e2800600810217005628800608004cd008b148014a934b4005acfa460003c081780d00045880220cdb3c0006,
  0x81f92100013880140800259006bc0802a055a9c003a08002330a17a880140801cc9001e70806020def0000a080009d08000ef02600500660800107080064900ef110014080121f083158808e02120400b608004c101aa80823e0bfb2c003e03bdf80022204a8c004e037c98008408003b9133320800e391294020a095fb0003408006a18cf8c8803ecdba34001ebe19b0003a14048400a208002515abd48805606287c02200333fc0114b15724006216ed4000a208145490006f480180801bd102324c80100800f29011184808608020e300272080940800d3d24b59883b40800371031a1080c6029cc4004a09677a700001080122285e400a0080150b339474806e080049d039490807c0637f80012136efc005c03e534001828e0dc001808045110008cc8046085512d0001b08078080090504428081fe397bfc00660b81b8004a22a15c0010,
  0x8007130035688078080c37100140880220802e7903cd74803801de7c00a00802dd30028d48582084e4e500024080cc445e4800b408023bf0009c0801e082481d000144800c040d9400027b6b080024080007108005b3032ea10090080c047001d8080247f10d800fa18f1bc008c08000c70130e4802208ca8fd0000188186bc4fcc007a0800c890035388004080002508001850c0721001408145b70034d8800c05f320000a251cdc006e05eb5000362b8224001208000ef01c460801008000e308000e907680100740808e6300170880fa7a90c403980545cc036a08019a908fbe0801ace815c00422eb5f8000c18bd10001008075b90003f0803e08005931e4c7c80181b0a0c000a08001990701108126099178500000c805c0c263c00402a2274001808029ed00bd848018080337f017d3c8006083597d000180805a0a9fe6d00000c800c080bcf3000384800e03a16800040802e1f009f308054,
  0xc549b000420800fd902b69c8040507e9400b4080109300108c808a080051b209bb0807408000b504cd9880ac94197000cc12a698021608024bb00251482724b38d800f40802fdb0006608018080958f0037b080e4081eb5d000618812639429c00ea03b388004a17f074003c01ec7c00060945fed0000108048080136900302080300806aa300e780807c9209580044080015b0190008012084262f00007c802aca325800580800f950016988018080416b0003d880ec08117ad000c708028027180001a080d50b000efc802817d89400447fbdfc0168080fabd00059c86100661740050029024004208013d9280be0816c08005bf00cd088038080025905d5988016080142f00750c806c08260b90001a4802c5d21c4001e080075708c480801008013c30c0120802a3b1d2c0006080052f973e00803608026150120248008084bef90000dc806c080955f001084802e0a5e700014,
  0xb933ec003a0801d95016e7881be74aa6400460e505000fe080096b0238cc8076080377f001ba880903336180018084db73000408834eae9bdc022e503dc0000c1f0d28004408001614847e080580801eef000870802c9daab800b408001c9080064d0097f1004008011690061508018189f00001a0800e8f0092b4801804e0f400300800e350ddc84804e080025f011720809c3c84c8002e0800ab50029f480540802ccf00110480ea37a670003808054d101d4a08120080443f000560803408012af0137588182083127900008c841e08008c300433881346b165000160804a23016194805a08002cf5a6d50804208009c717f994803e35b13000061390c4001e044c18007c1236f0008c08018490035a880a2080023304f5a480300e9834004c0800925002c948084080a02100099c805a0800ce3040920803208694630000dc80307451a4004808017bf003afc807c1d1b340032,
  0x8058d3027c00800c04693800081f445800100800425003a68810830832800d808006170175c8801a0a2cc630000148018d2583c003c0a3ab4003633641000ac0bb00800844045b000323681440006080065b075ce0800608005d5103d24800a04aac00032080aee300137c807608005bf080078d0031510038080050953260080d8080e6cb002ab0802208002d70dca7c80f05ed85c01d06d3c3c051408059f301cddc80080800c890187f4805405ee1400960b1c80003a02ed9400320802239021c08805222dfc400262807d800600804fbb0026c880248d03d00022080031d01875c800608ccfc1000060801e416424001201a700000809d2b000048994480126585dec002c19e724001221f7a0003c0949bc1000028803c0b79d00018883700009a1fd124003201c618005a41dd4c0024,
  0x800425119f9480060800043099558c014d822c0005e79da0c00020800e9b028780800cdbd85800c4c73c2000200321e0000a080aa3b000e4c80024f20e8000ca6ec70002841aa200026081e5750018ac8168080a30100398c86360b009800dc080008b06f960800808039e5065950801c021588001808225430003d8800647fab4005c080460300035c80160786d8000208e5c4300004c804c0808fef0039e4807812447c006208015b505397880660800c5b00152c817e0801a93002220800608003ad10ac4c80240800b23125f04801e0800223014bb0800e0801a211289fc800a0837d7b000720800e3d18fc00120eeca0000a0d7e74008c08003470a3174800408130af0009b4804a01d9c800340801327000e10801e08000b30bac0c80cc235524001a14e498008e08019fd0021b482d808026d501219c826208022730008e8823c08009490144e0800a080003b080009d1e8ae50006,
  0x475f400de378d0000f009b73d3000020802401e158009a084b3a100009c80662b35d80024080005308000fb4c30b1007a05ac8c002e0eb5c000182962500074080269b00348880469b2524009c03755400e00cdc6403d608001d3118c0881b60fe3040002080d96f006bf8809ab56b9c0092080009504d530801c20473800200800b89002288803a0801163003144800203afc00070082298b000420805c0e718800dc032df0000ea8658c002a9a0880002a066b7400a20b7748005e080046900c09c800e2121d00046080ee7b0019ec80660800137068bf880780f0ee800681058c80070080022301b648807214dccc063608055390004988054080022da187a0801414736800180811d53000218806c32e1f0006697f654008e0832207000288807e08004bd1fb15c821e1bb45000120a918c001c,
  0x684c8001e08008c38b736c800a08005ab4dcdd88048069fa800080388e8008e9193a4001a5195c8004805dc3800de390784011e1ab800006e08004090a297c800c08043c7011c6c82260800481b35140812041898000f2859afc02640803aa5000e6c8004080155f04926c800652c5c000b0080024b03fb60801e0800199083324801c08000b583df54814ccd139c001e08003592f2c18800408014590f1f508102083cb1500026480027f9058000473e300002c033328001c080be25002c1080aa0804eb30056cc807c0a4633100000c814008016f9045dcc823802094c03980803b9b0063ac8028082b1530000e48006042cd800200800679275ee8801c21e250000e08006fb00ced4807e049d7800107615c8002408272e30000f0801e01a4b400780800727930e0480680879765000074809008059db020bdc8034200d3c00800c82640138,
  0xbef68003c052b6000420817ff900012c80080d2b5c0040096d14000630ec400006080371b00e70c801a0807c67004600805e9762cc0018071d84002408000ad080018514d84d001a080d2f1004b2881a23456b4030204c55000a002d270008c2fe14800f60803c430047bc83c63da68000220269ac003c08006f763534c803208341e90000e0800a0801a17000f548012294e28000c02c6d0000608007ed094d7c800e08163250022a880280cd308009008001c90800287033b29000c06afe0001e0802e7f0280148032048bc0001e0309bc004802f9b4006408011f501ffec810a08034a5000788832a1256a4012463df44002a081b9c5001d58800c96c9f000600852f0001e08420f10001a480540803b7b000ad4801801d064005408009d907eb64801208002330089d0800e75a7cc00a00c203400060455880020,
  0x1cd578007008176d50005288044080089fa6e6b0800635116c009a0999f0002a080415901557c816aa6b628001c08126d700339080e0080d93300095080c4080a59700061883720800199080028304bded00e6aabef801c0080063d5b61e8804a08033250057648054080152b04f9e4800a05cce8003e09100f90000148004080013d55863c807e076ae80044080074f00c4c0800a08f7f07000054801808001af010884807e084017700048080b601a0cc00a2080460903ccb08048080aa8d000740804e0801951000bb48046201648001e1cbf0c005c08006df0061b4803048476c03ea5183f0001c08016eb000e58806208004190411a480900800199024a2480ba0813e97000be0821668267c0022080e5930021908032080179b2c431c8034aca01c003608025ab0054a8800e48841c00288e56e400140804459002944800a0804c1502bb908048070080000c080156b001308800608019ab05cafc8042,
  0x8028ed05b61080c0080023395c2f08082080871d01382480240807dfb006414801e0460c800fe8f3b0c002208046790042a880740800bf5910b80809c0804ce1000f2880900ad70c7000008801c080151f1a5a70805c13a6980022dda9540018080206903defc806c03aaac000208006a3009d48800a0295bc00ba080004308001f7113221001a080276b02a70c80300a9dec003a08036e9004e48812e0800445004184801008006bb01c80c819e0800119728460806c080ae7100016880780801edd002aa8803c08e62000ea03300c018e08001c900d91081a208013df2946cc806e8349b0000a0803623023e748116081badb0000d0804808e58000040bcbf800cc08453f700036080b60800329097d9c81740802027000ea4811a05a9b801a2080028d1523dc80600f105c00188fc39400020801f6708bd608010080017b08002e7039301002a08002d70c4f5c8062081f9070002f88034080055d06d680806208059e900085c8012,
  0x8010c10012988018080241910d4c8800613ca2c000c080772100e39c801e1ca4e8003401da900054876b280036080061f00933c804e7c8300002a08002391f44e480140914cc003008103f900035c801e7520d8001606f51c0006091ad49000030803e0803607060554804e080366b0004a880220800bf500441c8030080008308001070369fd004a081e5bd000b20807c0800d0f108528801e080a35100a524803c08007db1c260c81b80221a401440800709005e8480fa08008c3386028809e0802fe70290a481f627a4a0017408007eb0025c8809e80806c001608000c5080095f0146110120362af000021280740006073a00001e0800815010d9c803a08029e3097e90800e160f9c00340e64fc007827786c004e0802b69000540810a196ad4005e08006070450f0807402f58801ea080125302b74c81880800617003dcc8066999a280006b4a3c400e20818013000a3881ac,
  0x80029303fa1480120a78380008198098001804e8f800123c54bc001e045d4800160800223080036d037375001801c98c00320ab98800060e5bec0030188534001c5c9e1401400a038f9000014803c73369c00584f580404280fe954043602085001580802363008560801c052cc80008080e17f0048f88016080038b080093500492d00480800bcb0065dc801e0800ffb053be08014369ff8004e081210f0001ac80067e9ef000040801db302f9e88006a6d7fc000608014b7237a50804e082c05d000414800c0e0ff4005a0cf768003808002e70909e8804e50f1c40016080067902f0d080140440980022cd8d44001e0811f7d0000d8801a0817b390000dc801e17c398001603abe4003c945bac0012486b1000140803ebd03158880ee080007f2dc98481aaa57cc8020c51dd0001f0c76ce003bc,
  0x8037df0009fc8026080011908002a100f341002a2f081c008208070bb003cd8859435c340035c0800137013508800608055b1002fd480040875faf000114801a67f2400052080254b0040ec801208aec2900001880380991280090276bc800f60c058cf0000048006089c2b700005080040800bb756f2088014300ec0007630b3dc0012080010d08002bd05c2b1000810a06000420804831005ee4802e0800035080029324c841001e0800a6718e6c48036361ae8005608000fb09572c80d6100003b08000a70a9441021808002e38548f08034080032b121fc8801a0800137013d14800c080c64f000154804e028fc0007ec60ca4003c44cdc4000a0800a3d039a98800816e958001c08032ad01d1f0800c0800133081be8806622db74004a0250480016080aaef00362480c208003b301da68821a08027730051e482728f05f00052081326500021c803208ce14f000028811208000bf014db480a808006b9015ad481d408009ad00e9ac8018,
  0xac47c00182c4954003808314db00006480160803e05015a08811608005571fb01c800c080089b055a74801608001f317ed88803205156c0030a1d51400160816f37002928804401c2d000521a535c002c2256f40018080120d05fd4c803c01ce340010080580f011a2480240801c2b012054800ec4e4e8009c0800ab501841080281dc580004a080062b6d3d44801609d440003c080478900313880144331e0000c08006ad1d9d8887242a774002120800b8d006f7c80221d68f8007409533000040805abb0002b8805607c45c00049a6614000e08003f11243a8809a13be04001a08804dd000070800a08012cd00939c802408000c506d44c801e081001b005868803c0800d2b0082e08026080043f00df4c802e50bcf8001408007cf0cfb90800c164c48001c08000950bbb008036447c3c0008536fec000a2904f0003c7567c80036,
  0x801fa5004a0c808208004cf0fb1c080600800029570f0080382b529000100681f00108081d3e7001020804408733ff00018880c49b5cb000f208035bd00a2948046090ba000780202b000120807dbf009534803221a538002a0801cb500184c80342ffe44000c080e1b5005cc480267991c80046054e1c0060080e323001ecc800c0809f6d00029480ea08005bf017fd08050080012502461080780801bf700b780858c2885280012128d84010a021190009675f1cc00881fe9cc01ac08019a9003c1c80426944c800280803e09003528805008016d3004b38802201e51c001208007eb0765c0805408009d9001f3880140980121000010802e0e7aa40066080e1cb000468801a349f1c002a08012714315c0807008019ab0038a080140366b800100804e37000408801e080c0290006e4803e080008b01df608078044c5000540802abb0006c880420802195004a748730,
  0x30858003008054d100be688006351b04002c08000d307c5dc805a23b010011808000e9021360800608031b1008eec80720a7190004408001b100d6d886180805afb00d1d88046084df0500003c80d208049d3001248800c4c73d0001a0acedc000c09002f500001480760800751196698802c0779e000340800f7f10d0b88018476988006608001c904de2c803608012b500ae9081e6080210d0008ac800208382eb0002c0802a0ff0a40030162c940076661f200050080139f01bd0080ca084804d00006c809c080004908000ef59eaf5000208007f701d4708040087a491000030805408001b71755788014084a6000820405b40014080052f010ffc809a1dd480000204567c007c0809f8f00dca480fc08006b901269c80da08004a90118d8802412f290000602c254008a116ab0008808002d719ba2080383df9f0016c0348a800aa451b64010e0805c050009b881f2,
  0x80416b03d89c800801e7dc006608001cf013d3080645f0f2801220800089026da484626a4900020804023000200814783000170800a080101f00a6d480cc08006a304e63c803e057d280004080002508000b51b7f810018100009d0311d080200802d070007d08034185d180020131c3800301a3018004607131c001e0801e17182340801208000e5024fcc806e197440003a4f212c003808001a5012f04807e0804fff00032081200ad120008e08000fb037adc801808016cf08d3e480180270e4003c18bd5400200800295008c8c81b0440e34015c01d07402c47da3ec012c0800b930019ac8004767ed4008a020148012c2eba8000080800e6b02e8d0806002795000040801625001ae8801e080564b00036c8036080008318f0008030080adc300ae60801283aa8c000297e668007003208800120394a4000e0883cf90000b88028,
  0x24a400300080263f003f40801002e6e0001808001c13e9df08006d7537400cc08065ff000954800e099710000a0800d3f04cdf48020085bf7b000034804e0803871030f40800a46d094004208d19802fc080f0bf000130809601ed9c00c60800bb9002468801c080063d007140803608073c100024c8066ab9af80054080029300702080244e364800d22fc8a400741c208c00be080629500159082fc7d5688006c68cd40000abf5fd4001e61e750005a2ca93c0024084cb40048080103f0f666c800e08891800120808c1d00b74480280f40bc001e080048b4058e880026342a40022080037306e0708084104c58001e080224b001824805a08005d5003228805c08535c700022080ee08001750546b480080808f9f0015c4816c181284006e08051e3003e008016080022308003d7007a7d00a808069df005b748026080232f000cf8804008245830008288006,
  0x8002e722e9d8804808113650034088036092b80f0000248024080438b0006548002081bea7001210801008006c500a170803e0800a7b02803c80540a4c6c0030333b9c008208035710004c880b0709498004808019fd001b08806450019000f29a2f6400160804b77001320800608005fb05a12c80440800407039c64814412874c037c0801a6908196c8026454580004802ecf000220800683bef58480cc08003ad0e2c8c80023a9190001e08a1e090000348060080035f0d6aec80120b22100018a60640019830421002080800049080006b45b281000c0fe3e800b62ac58c00040827cd3000144800c0805a77002a6c8036047970006c080010d00f0488056080004f4d85c480064ddda0001c0806283001cc88008811e38003a0c46d4001a080244d001ff080600800a8b0063b081244e9f180146080374501402480d2028588004608001f3080092b00839500a40eb4840012,
  0x8001e707335c80ae08005c900918080080800443046a3080465765c40008080125f1d2ff480580ec3dc00966029e800e03bb91803466b3f6401d402ab1c003e08000c1014848801c621db00024080022357f168804e080d4e30007a4800c0800851019af4802c08005db00b0848010b7bbbc00380e5ed400540819ecb00016c80540804d4100561480064380b000181b9e200046139a4c002c080062b042e84803016b50c028c0800aa917e0d4813e08002ab00dbd880260801163295fac80882d15fc019408816d100002c80340807b400181a60ac000e4599100022080e52500171c806e02f9b00102081a47f0003ac80a22d9c3800464ed4ac0002021aa800462bd1cc000e0276b0004208113db0006d480be080015b080029502367101f4080074b07b66881840836bc90000c0801205b37400364f5c30039e0800d8107f9f480ee,
  0x8030a9000a3880320e79d4000a08001cf0095a0801e0804c01008c94801a083960100007080ba084c9790003ec800a08009077b061880b40804b0b001200800e36b68400040ae3540026157f7000160815913001e6c83260cb0a8007e0804e19040bac813608002870cbfd0836e081426100013c803a08004550754e08018c215d0007408000c50800265108e49000c437f900006080f8f9000c74804602e1b80098080026b13cdd88064081c20b0005a0807a0802b3d0368ec80dc0eb224001208008590127508014080042708005f3003729001c0800ab50019b080660df2b40062080358d00056080481a2ed00082080049301e8ac824e53467000480802fc3000760804c08de880174109e600266080029501773480b40821c4f000f5c800408008ad02313c80920800e75002ec0802408038b7035728801c0817a8b001140803c021bb8002408000ad755100800808009c70079f081c8096156f000020811208001a301b8048030,
  0x2ef3c001e708100001c02e518002a04a7b4005a080c10100864080840806b050089b88024d1565000021ec6640010325ecc007e0b88f002a207ad7c032a11ba3802ac5146a00028080d9f700231080300803a6d0040b080da08001511d480c8010704ea40012080ebc1001f388006d6e1140048084610b00003c800c080017f01b96c8038673e04002e08003d7015738801811c65800660800d030463d4804431218400400800acf1b6204801408000c114498c803a080058100ef8880129ee1dc001a079b400028022350006e08247a300027480300806ee900ae7c804e086016900020881b008008a505f188872408146a10022b081200800119066390801a08028df0668a4800608004d502d5f08082057a44000e0800eed005a10800409c1680050089cf2500006880b408041bd003440802808c6e09000030804259be0c00560803edb0008c08034,
  0x2a108001a080007f06082480280800607722cac803c080019908006f100c865005c0856e4001008011a1001d1c8132080762101bcf08170080755f003d3087240233e8006632a2dc00c00800d21068034801e07e000001207035c00066bcf7000022c8cc4001e10e9100036c18e2400120c590000640801cc9001a588002118ef4001818931c000a08012790021f0803608081af00117c8026033748002a78167c005a080405d04ead0802e02960400b45f25b4003c07e5c4012835455c027008083e900755c82a008005db00c79c833604f70800065d7c6400100801de10034ec804208017cb00ceb8801408412e1000140804e1be68400044dd6e400500800d0f0602cc808208056e700fa38801e08003df0b5224803e2101c000400801999048b4080180889d2b000030801e08012cd04c9d480240814473000f54803c08188290000cc802c,
  0x800851020f90800403619800120801349019d3480b679fc5802e60800b470ea6e482cc08010791314c480220804ac500699080560255bc0054082c3c00180800a6111ae5c803408149c5001824800c0803dab026c4c808a814f98003c02a8a00084256f68001a0ee70c0040080082125d2d4802419757401b20820a2900021880300801f390d89c8801c0b20e000a23fa7dc001e08000a7080025f112ce1001e08016a90092f480021bf5600010080099b06b280800c21e418003e01b2a400120801e49009c68815c08218ab000b30862205b6740050080285b006ee480a23dc868000ac17c1c000e08022750024f8803a7dbf14004241de4000067b9144003208007610040908094080e2bb0001c880060225fc000c2ff79c00fc089accd00009c801208006b90065b8806243e04c001e08db18002e082a2110002c4809e233fb00034,
  0x80058f02f5d4801404e074002e2d3420002012c3200004084bceb0001988024083437f0000f0800c080006d0323588012089b3db00003c80780e354400622007a00042147d34016e1000095390d00826a080008b021224809008018770015d480600800e7d01159c8010080032902f19c8030046e3c004e6cfed000480805dfd004fe0801408058d5005228801c0ab5400156080f2ff0031d480020807225006e308090094c30001e080e80100013c8190080009d0f714c810e0419b800a20801ab1093684800e043118004e2b78f4002e05af60005c0809a7f000de881600801e13054018804808013f900199881400dbe68017a080020b02d3ec82a4080c3e90001ec800e08040a9003040800a0a428e100000c80aa0806811000508800a1b39e4004e080cd510015188008026d28001e046d74002a08002c50369e8800a080148d0982ec800e45fb9800060c60ac004e,
  0x802089000a688024080245f00396083484225500006817fa4000e0807d030004b8803a4c1dfc0032129010005a081fc99000734806008b002f0000bc805e08002d700c1e08174080023b0495a880680801843005a98800608002ab008204807202ca5800600801bef004b9880ae1bca0c0048080008908320c8046080049303804080080803d7303b3f080180e19800070b0346000380504b0001e0802b4b0009c4806c1cab64002208001a3080033700c5b90066080025901b90c80aa66b4c802260802fb3004764818c0802bf90040ec81920863b1b000090803c86e1b800920852ca30003748022080153d02a09080420f237c001a080135d06617880040806ef30046b0802c1cc8880256080074f00b2d480de08716350000308014804db80006080aa4d00246480060800199055f70801e14866c00240684ac002a0805a77013958803c0807907003f40808208ce2a900006c8098120d840454,
  0x80007f0251bc80a80515cc00823ef8c80090081676300013880240801a210014a080e4080025f0084488050c39388055c080011552d64080365a64d4001e0eb6f8009e02bb34005204489800721d5a7c002aad1d80007a080b81300016480300802eb70135c4801608003df0fcc00801a04771c000608026c3008740806c081e8650000e8800c081f2050002f080060800e71000f8c803a03b0d0006008000ef126d5080860f94c4004c5e971c00ba0801471007f088032080039706dc048012080ce930003b080d208032cf000cc4806408032f90015b4809291e0e001780924f000200800e090132b080660814c9b0001fc80303eb41400889b1ce400142b646c001008044ab038604803c1000151037ac4815e08013d532d17880d032308802d608017c925a40c80c25e43980070658f08000808011590076b8801208000d3080040902ec35005807ca04001e,
  0x782e4002820845fef000134801008704290000e48018080078b0242f48030094b9c00362803e0006008002f525116080180800c250048f0803c0802fc3003bb8800603f2640090140cac003209d2a1700000880f608008f5001edc8030080a2b30014ec80220803209001098801e080c6b30008c480300826eaf000474800208002330732c88030080f8a1003098803608022390bf534804205a1180070080022308002c5053b99000886f2180018081737d000278807827a078010c12690001b608004cd9fc5f4837a08000710b3ba082e60800c310a8144800608004e108004ff0044290014b25260003c0801ef7000e48800608022210049048024045e0c00521dadb000080399e0000c0844293000098800a903ccc002a08002930544e0803c054c48000e10325c0034080048102268c800e239578005a08070a50019c480360800c110027b88034080003d08000671af4010050386da0005e0f1fbc0044,
  0x800f4d05b8c8804608001f309af8c81020800abd002b98808a23442c0042080115f00d23080085ce760004663150c015c03a7dc0014080503f002954801c0800107080017501e6e50014080312d001514801e0681980022101e8c0026025cd80108080153d006c8880c6080038f0800511004d8d00dc0807133001c7480304368cc00cc01d1fc00740a1c5c011a03ae20001223891c004608004cf041cd083a408004a9006fc882885228a8010208003a90470e4800a264fc0000e0800959066914802e763e4800485de058001ea1e71c000c04beac001a5c407000107229d00012082d27d000534808a080013d0800239011059006808037ab0005188004103200001e7b420c002c08003df005b1c807608000e505d480800c046ae8000c0809631000390807451eac8005208236410000cc802a083cd0f0000908036b9fafc0218b562dc038a,
  0x807de900c9688028080007f080008b0506b9000e087e56900004c80ea080034736f32880660801fa50452a480767a95500018080253d0025e0801a3c301402bc09a57c900000c805408004cd058224801a08015c501a1c8802e080010d08001f70ac76500146214dc0064237ad4005008009850eeb94800a1494180042080df370005dc80080803acd00124c802408002d70090d480be080296f01434083a818e9d00192080124713c92c80d8080a4690066cc8002089316d00011880120802b97017b8480520a85700032668bcc00040802cdb0be74c800e0642c80036080035b0800551008385001e08006ad009220811a332edc0028351b34002c08002830326e480a208004bd00aa00804001fc8000a4080008b057ec8803608a78750000348024c865b4000c167ca4003608a10000360832ea900016c80520a4970000c07612800b06bcca800f60800b29026914806408000e303db54801a08fa7004bc,
  0x8244c001805937c00260805d7900128880580a903800980800b9b00975880a6022d3400ce0804b5900928080a6080109d292764801e039eb8003008004cf04b1088050080010701f528808801f818008c10a1b0001008151000081227a00016037104006c0869d3d00018c80180453cc000c08038d7058cbc803208001eb014db0804c37a1180026080003d0c54ac80b4081112900014c844203f4e000c808002a102a4d0802a39a33c00349f0f3c007408024df00124480464c37a0004a080386f018b2480780a4a7c000c0ff0d4000a0802a9d0668108054080032b027378807a080038f00544c8004cb655c005a08004fd00ae1880e4066ab002ae08024fb004cdc800c081395d000a648036020410001e02bd6c00041ab2fc004208000a308000df5b5eb9004208698bd00003c80121000007967740800e18974c037c0220140272,
  0x633e480018075ea80006276e44007e062cf0033c09e0c800d808012af14e5688024185420005e08c72fd000054802c05e3ac000c02e5040034080aca90039b480420800b4700d4e880600d648802e408019ed00c4c08024080049d6027c8803a04209c002409477c00264334900058080038f00b04083cc029f88005a08001cf008ed48062038db000760802fab0051e480ba08071cb000bd0815c0ebf9800325891bc00121094b00048080086902ab00801008002cf0552608002080bbf7002abc801802b294002e01b3f0001e0852afb00003c80de2be0480056086436d00004c81aa81b558012a080292106afd4815e0813cbb003d78801c08001af1bc33080a4080038f00707881c608003a900c36c800e13cca003e44a6558002a0803d190008d4800a08001c10296d0801e080432500c864800c080033dd24fbc803811990c0034,
  0x4f1e1000a0080023b0195f0809e0805b79010a748070080055d05823c801414585c001218b37800a60808cf300042c81aa0826f8700007880320802fb30005b481ea08697b50000f080de2588f4001a082179f0001c080880800b2d003030803cbcf6280014023fb0009a10001400ec13bb3c015c33ae0400a808017e904ee4480406b86ec004208792af000078805a0803fe9001644815ecaea1800640800815008340809e0311d40010c7af7c00121815c0002021748000c60832cb900007c82080800dd504c0d480302d0e4c008001e0d4011208040db015ba0812c7063c8018cbe17f0000c4c9578003c0295e00068034a50003a08008270c6f6c80e60f16f0000c0800709029f3880240806b00082020b5c000e08020b100077080d81b72e0003008081bb0004c0801008065a10002a0800e1461f4007e,
  0xa6560004a16106c000a114e88004e080011b080042d03609d000e0801a872180c080060800a218a3734806c09f05c00ccb3475400580802af106813c803c080271704482c808444826c00080822e85000c1c80d208031390006e0810608033cb03aa1c850c0800269039434802208002e3009a08802c08bde0003c080cca7005d88803c0816da10010d0800c081d8cf0019e880f0566ba8007e080c317006c5c800a01b198000292f85400161000053292ed880a8131b38005c091ffb3000010800a0809f5300c4d4801a0805e0d000e38800408001c90145e0803008000c104af40807e080a00d000264801e080ed95000138800206c1c4002a0eb6700052085c6630000848204033aa400d228000035491608050126740005806aa7001104d3ff0013808083d5001780837c0800293ac3f988086082c1c70000d48018080015b03d19c80064201c0004008009490026408006080cb35000b948002,
  0x8002e307c74080146513c80040080161b007fc880140211f000540800359018098800a0810795004af4808408344e30003fc8008080163d00217c80340586ec000c0860ba700024c8006080df730013508054080037305e8188032081f4ed000efc8328080175d0023dc804a3f586000302f0fc0001c847f380062080fa3f000a9480c4074fac00187f8ef400860832bb70000808136081002d0004d480480e9a54003c60ecdc006e034bb0001008000e308007b50197d1018608008f520c844801808000b304404c801a084f3eb0000a0805808003f5040e308038029c8000040800a67024918803808feb80036080063d02db1480fa0800053080008302c569001a080032b0c7c3c809c0434cc00460801c330020d0818e1ee22402620f2bb0023c080511701e2f880f0a8c66801600800acf0025c880c00802d1d00dd58800e0b802bd000004804c0cb244002608000e501a4388030080043f006928801c,
  0x814e0900048c8014089cf73000044805408007cd008d5c8030080797301345c8028a05384001e0561a8001808021f500565880060802fdd037cbc802606b1b0036a080d9b5000da4833e045e000070ca4a60002408aa980008080201b0007b88010080014b0566b8812880c93800364cdf14004608170e10007e0804238be54002c0803edb04859c80d60800061cee1e8800e08061790047d4807e2e9240001e01f184000608005ab0aaa68800403177000c20b49bc00ba0800d8d040048800c080001d08000710a56e10028080035931ddf080e00801393000d10802404e2c8035e080139f0d0d4c803008043e7005514803c61308c002006f484003c08047b10013f4802a08020a11276d8802808002cf1507f8804a0289dc007e04c28801c808000531062888084080315d02fab0836c08106c90025d880101404480036064ac4003801afec001c08002231377e48012,
  0x80cdc10006b8803c87073000708bcd7000060be4340056080010f3cddc880b8080068517cfb880540803a27001da08288987c9001a4564f780284874700013c021d68003e08036bb00122c8024080035504154c8028093812d00000c80560800cb9028048801004f7b8007a08005151002dc8066081b419000c38807e55dd7c000a066198002c03ad8000040800065078e2880506c7238005426bdb0001e0f4b5c0082080010158617080060488c400ae0a8108002a0805789001ca4806e0800269031e588018640d6800be08069d30008c481760800a211618c0852807cff0002e0801cf30b6394801403b5f4001e08035c3044b90800a083c7d9000054802a080111535d888800e73808c001cacea5c00aa08045490014608024080138b016948802a080064701b38c8012080c509005f60811e0804dd7003bdc80180802a4f04f32c80ba08008ef0072008036,
  0x64a68800420800751034b9c804a027e00003455a2080080199b88002413c67000820803e1d000f6c8038088dfdf00008c80640808f710120fc800208224a1000290800a0eac0c00500474bc005a082515900077880240c75e0002444534800100801c7314c7d880a83b272800927d1544021c78648405040b977c0004214d1c004e0800bcf009060802a02b74c005a7e3828007801f0c8003008000350800125052e1900120e069400aa0800139022c70805a0528ac005208017f301df88801e0800095080020b01aff50050080002b634804803a04d838006605cdb400200801e250011a4800a084a68000c0856db3000090803608003715b81bc800c0800b0300f7bc800c095dfc002a080a2d100060080d8080092bbebdb0801808027af0191a0810aabe564002aa340d8008a0805441007904802836531c00aa020300003c,
  0x295a00136022dc400b0080914f000de480520f4a1000080f8e60000410a0e8003808297d100051880160610440014059f2400660802d8907a528800a08017cb000b1c804204d1f000540552480044080ca930001408186119a7c0046080015b0fcfa8802008107990004a8800c5c1b30000a07e98400ce08015bb05776080ea08074dd00faac85c20834de70004c8802c0835d37000130803c08001072fba0880580820f5f000078801202307c0018653a840006029a7800241606e0006e100f6c00300800acf001a4480580804a870004ec800c01e48c001e080038f01a6a0807a1570e4004609c2a00042083d66d00003c80080801837007054802e0807a110187b08086080f06b000e0c80f408000490b919c80f608007371296908020024d10000c1f9688010e0824f3d00019c805a33cb7804ba5c0b8c0138080108500264c8036,
  0x80748d001e6c800e1de5f8009057003800963689ec0016045ff00014080587b007bf8804c0800d790130b0802a0800463743c4c800c29cde400240800f0b017bec801e0820e970005a0803008008bd0162c0800608004818cffc480500801835039a7c803c0b9e8400100804193039abc8048080b8d5000594803c0801c8d0d3a64801e8e30f800a8080037152078880780801a11032a7883b019aaf8002e1ef4740054b738ac00d807d154017602c828003c027400004008001010553808032023ca40022080014b00f288805a0800059046074801e075e88001e311cdc00081e8764001e0808ab5004420812a080070901b7d481920809509000438801808b5a800080f76780006a5ee64001e080cf790025a0803c16ce5800186ba11800dc0800427004500803c0800029431178823008017c9000ab881aa0e2e4c00ca080b07b0021c08110,
  0x80c17b0003c080a4080085f00cef880040800d2d43485080540811d0d0044b8801208005e7005c948002080005922cca08012080fcfb00053c804602f0d0006206a78c002408d5aff000074810c0811e5d00014481341a3ccc00ae08058a901488881140b31a0054408004434f1268800e080048102070480d2080671300a7d8804c08018fd0030008086055fac00760800047b48d18804e45bf4c0006080c0d30008a0802c085198008e084e93b0001a4802a0805c39004cc8803ec3ab5c00dc4ef8dc00184722cc009c080010705cebc801e0806493000e4080327aca9400060808d7900d250807c080028100bc5880800809985000f388012080085d1790e4809a080121d006c00807808001510a1070801e08005c90031d4801802f8740014963fdc008808002b3005ae482a2080020b00ab0881443096a002b805f750000607183c00220852583000060800c08a328f0000788012080434f00a7048060,
  0x80358f01475c8018083a8e900005c802408028db00074c80365f1778001608012bf0063fc805a08018071197a8803208004c70373cc80b8614a3c005c17ac64002208001b189d28881520800551003004811813884c04e208015430014e0812c1d4ec8004608004436487bc802a08022850010f88008580ce8003408c850001a08012fd008354809008090c500a25c804608071c3000210800e0820b9f00077c803408005a708da2c801401d81c00945e3cd4009c0800119080035b04a815003c02eaac00241a43840014de0b5c007c08001d32a1e54801a9c95f0008e096237d00000c804408016a9089a4481600800061080010706975d011608003371c02a0801e09d15c00d008000c101bd4480b61fd7b802583f702800280805363008ef8802a0a43dff00000c8006080baa10023b8803605c58c0056044560001808006b92b07b08070560eb000e609007c00b2080042d10e3608030,
  0x803b45006430801e08002c50853dc802408038e300de4480120740f800540804fcf00134080a823b1300018080025f060440801c0800455004518803e08135f5000494831c1972ec019a0800cb904786080525bc47c009c0474cc017470c9d40368378cc4001e08000e34f56708006094a9c000a57a110002a13347c003208001f301bf5880183e42780024080004308000f1d85901003408008ad037698801417a530002467e838001008025e101a148800e0800265080031d01da45002a080220f000a28801c36cde0002408016ed042a38808c3e5a00009a13b17401740825e1900021c80020822e0004c0856a1f0001c880ec0804e850267b0819608038b706b01c80080800b1b01d00c8258032bb402140800a2100f8ac801208f1aff0000188042420d2c00424083f0004a08275d1000cac8010080ea85003534804e0800cf10022e08014483cc800541a31d00042,
  0x13ef3400b403a1ec055c12a194001e2f0478005616cab4000c0802db3015b6c80160800c89081078800c08000430a68008006228e7c00128e2210000c0800337006108802c080189d02cda080cca738b801300801367020358822408005b329216080361828f400460290280042080d495005154803e0805f3b000dd88012080028d2e034c803405d474000c08008bf06021c80260819b17000da8801c080076d029400801208002f90206948114080002f076cbc800608009e30028c88032109a14000c1056dc0010466d040050af76b400360804e5f02d800803c089435b00005880b2cde45c03ba08056ad001a70822ec2126400b40800c1197337483120645d8007201e7d40042036960001484cf98003640b68c00580803161002b5c80300805147011874802abcd1f8000208b2a030000c4800c0805df1007cf48006080020b0292c08018,
  0x811cff000318808c080dde9000350826a2a1744047e08004071cbea0809802c7b00018472d00005208002ef98f364800c0800515005b4480420805149006b4080362dde84001e0522a80020028018002215b8740018099564900000c8032080031d00a4008042056e1c00480800283080028701bced000c0808dc50020d4807e08498bf0000e880fc163820004008022030c246080300808bf7009f00806c12c438001238799c001a08020770fc310801c300828004817a918003c080127d013cb08180080055d028110820a0800fa713f3bc819ea68cc0019a080655700b1f480ae08012c11c25b08024080017b08001eb00b639000a0704dc00140800053b2eeec800408016690926048020090ba9d0000148034080467b005c4c80c00866a7300002480320800bdd011a388006080cbb3000adc80b8082533900009c80240abd74003608045d900ce5880ae08863770000248038080808f00fe2c804e0800449007600804e,
  0x8392b100055c8046282cc0004a0802b4f0014a48016080029501f68080140800a61285c08800a08009f706534c800c135b4c004e83c7f0001812a4a00018027bd000380862c0001002b7a000020803dc101c66c800a081abe1000f48801208acb40048080189d09c65480500802195017e0c800a08000a7019260803e0825c400ee08331e50000488048026dd8006806e878007807d19801d8103d5800029b053400dc01c80c002a080a387000378804422c9100120080108708a610851c080143b0adee8801e08020ef03368c8028080018508002a500dac500200a6b1c0082080076101c9f88002082560100013c801608076730001f880180732d80018180000d119fe8812e08000b5080033d0307cd00582e668c004803be440008080035bd9e7c4804c084f0070001d4802a08009ef2d564080f2080bdd100034c800a0800493169c088050082141f000458802808018710139088048,
  0x7c158009e1cb664001208002cf6d65e880222513940014034acc0084088a24006a080001f080002b192301003202c98400580822b830007d4802c067d5c003a08000e90800449014821000c08040eb029898802a080bc45004464805608001cf017728821408179290002a0806cc9ff18003e082e64b00005c808e02b4700032169fb4000402c64c00180800fb5055194805c48508c005e87e9a004b00800fb302c40081c80800685067b908012080f3af00017480263b3800001277bad400100800fbb0537fc8006140cd00002080545f00149c8094037e24002633f758001e080d469005edc8024083ba7f0003ec802e227ce80014ad3ef000960d5e6c000408028750009548038080150505170c801c0854f4f00006c804a08090310002c0804c24ebc801284350e801da08015c110b53c80f013d0ec015665d08800e4080121d0055308402,
  0x90f900020058bd0002208010bb00654c800e01a410013608005db00357c803c081890100015c80800800a6f00d4e480ea18cc8800827ea0bc001a0827c050000a0803408008591a2518800c080083f007ce0805a08001b1055ca480062043600062273adc00101c1cdc02de3eedc0004208025bd0069c4826a08010a3127c88815c081d87300023080640800d550243d8807809dc380008167de8002a08003f101688c809a095160007e080032b00fd5c802a080020b61c8908084038448001e1627bc00ba0800683005028809e047fbc0016080007f043ad080142c837800e44d0200004209ba7c0078084237f0004b480dc5f168402a815f514007c0841975000264806e100000dc19f70801808005176fe680806412fdf8001ea22184001408002a108004fd00e74d002e2e8438007a080008908001011981c502ac0800805061a7480e20801d1b0dc48882a0,
  0x21c22c00a0080189b0df89c8150102bc4023408000b50c47c4801a08005fb042040800c08017f521bcc8804e0800493022f2480163921600014080e1610004e8806a080277f00afd480682b445c0046031458007e0e35d40006080217d01a880802608286b70000f48034080051b04c26c80a809c534000808209dd0000dc800411f75400ea08b6e9900003080140800a49002758812608039b300c2d4811a0246b80204080edc50013608250053f400044083a2130002f8819e33c5a4002215bd4800361857e4004e08000c1051bd0809e08059990035ec80060acfb6d00000880780d05f8004c1237200158634f900030057e3000280800e09071a00802608045f504548480040829eb1000114801e080013711e8f08006080061f016d64807203fa8000c292a48403ac080010f0c972c81f4080368f002bcc811402680c003008001fd204c2c803c2dfecc0046,
  0xa793f4003c08044c9020d6c802a08005952a7f98803c0800e2710b8408018a07190003c066b580050044ff800404e58c8005c0c77c0000a02f3ac004208e00800200848ccb000188803a4a0574004408ebf1f00001c80281328f4000e08029c302ba00804c080c719001278800e080876b0043fc804208024430071f880363bf93c004c5ceb240092080074f0664608010120480020a08014b106a3bc825808026c9002cf4828a0808329013058805a0236b40016a530a8003c080008908002a501e8d1002c08015cd03e068802e6dac3400ec083ceb100008c8018080875b00e69c8004080052703c84c80d408118a9004b8c801e0818b99001018801801e338005e0806f1f0032ac8050080263b003d8480d6080003508000671783510008080025107a9e080280800061029e5080660419dc00080801c0900ba7c80120809caf0002f0828c080551b02a46880d4080011901b0b081180c6ae000f2,
  0x82eead00006080140801aff004dc8801808045050065f8800a085930f000204802a08000130800089468de1002c080002b0dcb388006082dff10003ac803c08005150099ac803a0cf390000e1fa05c001666e5c80080087adbb000178802ad99abc003c3b515c0040baf12c00200adf0c008a045338009c022a50001c0805bd50046388002acd41c0010235f1400bc0800d3f00140c805e08003a175e6a080740800dd5001f5880d66bf4fc02ae0ed4300054080177b29b958822e7101c40162144e0802340353c0000c95d7d8000a2b409400180826ac70004bc80300ec8d40060080016f34ec9c80aa0801f7b0303d080f608005fb0026448010085bb9d00003c800c0829d410000cc804e2834d0000c080512501e1988002080f9770000ec80420800685290ef0802208001150126e4810a91f348043601dafc014c01b63401b0091e3cd00001c8028,
  0x82d40f00060480040e83a40072dc5eb801b80810cd50009088066089e04002808006c500d3a4800e080043f10610080120fc4dc000a080039702f74880060801e0101cf8c803e08005030b0cc080365f4bcc007608040bd01a71884940800aab17e340803c0803d6f002ea88100211d580008080033700a1a8807e4903dc007c8116ec000208000b3059240804608004259d8834805a080009d11d00081584498d00108080028102a7408010091860000608002390800511014245006208005a7b80eb0800c0800bfb139c7881020806e77001bd4805a32f180000a06eebc002ad7f118005a0800df31ef0b480720801f0f005880801408028db002e488022080080f7d2eb4801402988400ac0800a7b01b60c8050123be40348080671f00053c8106233508000c0800ce501ee40801a080103d03a82c805208203cf0000a8801a080267b00081480b808251e90000fc80420801b4f002dc080c00a44c00450,
  0x9d3ad9000010809c2a8848000a080075500f5dc8014c539ec002a0dbfb8000a080055d289be480060818d73000948807e0803f7d0031148006080159b00a50080f0082f1a30001e080c601a6f401d00803a8700bad481a2080025108bdd080e60821fbf0001048082080110b22c0e0802008004fd002e6080fc026d080136ddccc4015008095750003fc80c00f0174000670c6b0003e02344c003c03839c00360801349003850801008004c702139080120800277043164806e0800e09003770812408112370016f8805408006a1028da0800e08262d300055c809008022bd001f6c8006080055703d1c8800a02ea64002408002a547118c809e353fc0016801c69000fc5fc2a8037e15d49c035408190d3001964800a080283f0b7840801208059b3001dac80240800923078bc4804e080033b80e608800c98ece000903d0800003c099198002a6e1414003e08008410024988012,
  0x5005d0000a08002330800259025eb50056080025701805080360a847c000a0802f8306b7f0802a0803d3f00069c8072080090500493880200dd7e800c008001df00c088802a620e7c001c1be91c008a05386800660803e0f000ccc815632a6c001e6081b905000a8c8020080ae2b002a14801c4eb31c006208099d70042e880060800ceb03fcd4804c0935b5300003c80020800d3f1237908012070e0400a80ee57c008e08011f501c9808152080032b080046900c6f5007205e8680100020ad8029a0800239007efc80900801003047f948006080017500d9c8808c2ed9800090080099b80ff60817e080f44500030c8014080243d0015f4803c08c3d4000a080004f03c0f080260800a1300234481720800025080006dcf79810188080033d01e9108028080048b7c9b6080a40801c2d000f9880540805b010008b080a6080229d00072c801a09b69000be042d74002a1dbb60006202f7ec00180b632401fe,
  0x80b6a5003be4805440705c002e0802ccf011f88800808007451600e880700801391131388807e080009d08000f10750e5008a5954b800020817cc03520814219001a40801886b710000ecbbbec0078882fc4011e0800d03004578804a081676300047c8048080063d47fa2c8036080156b0125c8802e08009e3082014800c3eb4ac009e073e88000a083b94100003c8144182304000e02cc50003408002ef0065b88138080094904669881d6cd7b0400060800bf5003f408010080051b031da0810e085164700018c802c082803d0002ec80060800b477825a0805a4d3194005e0b9f1000a208005e71dd1d4801814178c009c80a87c005a08005930ac7108050080018d01f4f082e602876401dc179d7c001e08178a30002f08018080358f0007408024080195b08b88880664dee64000a08000b30173b880080206a800644b4a400318370b9001f401f888000c,
  0x8050c900055c803c043a240028080006d067914808a080006b0b7f48807208f664005008057b500b18c801e0800805002108801c080055196f2a080421b64a40086050470014808007c980598080843682080198085828300025880188f8c08006216cbec002a0809d3d007700804608015f705c8d48224085658d0000a48088c5befc009008315410000e4825808003c7003b6480560801c0907b320800c303928000a08009a90040ec80200477bc00424ca7d000060802b3100266c804e081b3b3000868801e08032b3000d9c804c035904005632571800760807fed00c78c80021cfdf800107ec9a800fe0d863400ae2b2920003cb32e58014208000d308001eb015d7501080807fc90003b480e603d2b801c60800829077e2c8020080019920c8e480ac918564004208006d3049fe0832c08023f3024298805a080637100233c8018080049304bd9480040281340038,
  0x8009c703c32480020d7cf800a01ffc98002608009a901b0f4805e080640100270080440fd40800c004002800a60805f470002ac8006083e30900006080060d87d40072080108501dfd0804e080f83500032480c808047ed00076482bc0802b7b0a8f9c825808000f1088b9c80d40c97059000004802e138a0800361139940014081854d0010fc803c04ba04006408058a300825c803c0800acf093b64815e5b77b0005408091c100c038803c08003b90081d08018080d631002600801c01b6480066073194007a080a5a7000308803001c858004e0804f25001a2c802852a4cc009802e12400460800061089100807408056ad023f388082082b4a7000bdc80a4163814008a03950800220c6a44001e081251d000198806e0823a0b00029c81fe087e48100002084862f0bc40064045b4c001a0833f5b00008880040bf3d0000c0756d8001808003050184c8804a,
  0x3ee6b400280800277398dcc800e082ca530008f8800c08031ff002b008012032d1c00ac0800af10015e480440807bb3004bec804e182ae0009001a4400094080017f3f1878800608006c501de2c803c4c6104010a0800b3f003f80804e0800419028bc482bc6a9c74049a08000bf0854f8800a0800097080017f02dce5001e2b27f800124c7784008463395400680801763003dfc80285046240096100015d1bb91080720800b0301cf2c805c08017bf0c9284803c5a1b44003408057c50029dc80320ad710005a03ba04000a0446e8005c033670009427df9800a80acd28006e0800c5f9338d480be072240001e0265d4000e5199c8003c0804d81002a50804e0800883001bdc801e0a53080052b80e24020caa707402ee2ccb0001140779f8002408054eb011e90810e0800269a268a4804816753400163ffa080036,
  0x8132830007a08054080963d0008d8800a088e6c0020080035f027b84803c0803be303f2248006080028781fe2080d2097f7c0012069e78005406f410004642594c00240801a4d001404800208017cb00c008800c0f2b40001c033e28001e0744b4008001a23c0130ad02a400b6080042d3e93808210119a20020a08011ab02a55c805e6b5c50000ebccd4c00160800b2d431208800808003290b5528802a080013d133e64805a080e6390014b08046029f4c002c06217c002a8dc72800340800d8706bc70804e08069710054248018080bb1f001584800687976800300806f0d002cb8802c08dd000042086f42500005c817e107e80057009fc6000a2021744004e08009230e55c081980800c2f0b35b0802008022b7011110806001b7f00084a84dc8003c08b970008e27e61c000c08000c112e43c8014081dec10005748018,
  0x8000710800443041c89001a0c0f2c0010080309109089480020801e3d060fd0801c03c7f8000c080023901548080060800a1f01509c81fa04198000120802c2301af3c801e080258d0367a0807e090055500003480224180e0001e08004e103198c80240801edd0016a4803608003c701395080387d5e800022047d0c007a08004b101c0a886e46b798001ec3eab4800340801c2b0060c08002080149f07d9fc80040800305172ddc801e106ab80042082586500042c801808006f75b6af4803208010030012e0800a080efc5000e0480602f4444001a0822c850002a8804617e1ac00f2079628001c08005034ea110800c8aead800020e79ec00a60801c8d0158888014080004f296c60802a202bec002805deac035408003ad1805f4801813ed8c0014058b1400600808b090030a4801008012af000dd4814a35c89801a40800859003fc0811010000c10180a0820808002a5045f308038,
  0x8002cf30247881320806b5900738c809608000e901b468804a958984007c08042890011ac8074083105d0004fc801847bfdc01448d5b040286080167507515080860805dfd0005cc8010b6625c00cc080181d006cb480aa06956800482ee45800760802b69002424802603d6d0000a08087cb00030c801e08011fb1d04c08018080491f002a90804e06f6fc0056114c6802ac09864d500001080c40800e3b0c53b880e6043874008208007cd0069a8804a080793900837481d808775070000fc8128a5f15401ae08041e7024f18802cc74bf0000a080314500368480320a9138001808b1ac3000038800c0800f59013ab08040061e30010a081667b0028b480520811173000948800608030d7000f24802aa39f0800140f3bb0000c1314080052080bbf7001224804e027978000608004a900597c802402f60405ba08095890118f0805208000b3080010703ad6501220526780010,
  0x33c0800460b31fc003208010f33d6178801c0800ce301ec3080683eec60006c0800e2f001558806a0801145000e048054080680300023480620811c710032c8805e73e4ec02fc067e2c02148f7bf4005a08039ef023f2880bc0800251080047f00c28100f60808a5b000a4c8028028914001a0800101068ab08012050714005e0b6eb000420fff9c000635aba0006cd8f078003e01da8c00dc08006df00c57c81620805c2f012d508038cd46e000180800cf10071b080b8080236b017c408008d1d35000640800b1b2fcbc880aa08091c901087480b8080157d0018b4818231d260023808075bb0003908110734ab0000c0801cb509cf9880060801b4f05e16c80041b82a400ba529b9000900802221019ad08012080035b3c24cc80860801cf90010608024080044300a4d8804e0800493172bbc801e120c80003c0801f1b0007e8823a6d139c0004081c343000414802a,
  0x82586c003ac54570005690058c007c08a0e2300009c81c296d7b8004408031ed004060800c08619a50000588024032d80001ead885c00600801dc515ee84801008ffac00140800709a52d8c805a1ddd280018091c3ab000038800a47dad400721e92a0005c08083b90020a8801c081030000e08fcd1b00004480d2156c500034055d5800ce1f7ffc008a080976f0056c885fe0788dc0030083844300021c800e08021dd0011e0803a08005d1015a148012080005315f1f8800818dc5800160801d35000e4c800e080119b0098508042c706b4021a0802033000c18802008032c9080548805e10c71c006208015252fd4e8801208005995bff04803008051f700121480241c9da4001008003970951b480e416f41c009875b674008a080017b34324080b8080002f0800095189811002608010c9015acc82320415e000bc08005d50059388046080006b1132bc8002,
  0x805bf101cf08802013c73800043c6780005003c0e00034080610f002b98805408004a30831f0800e275d0400a208000ad020d50800a08005f30065f4804e03c240000e08030df05838480a8080120d00e45c801e08001a321f77880760259d4059008953c000a0800c2f005cb880260750bc001816ed3400fa023f88006c080c9e30005708026197b0c00300800fa10031f480d80801915000c4c80723406100004105e58001e02bf1400060800d8102e9e080360264fc00b4080c655000ccc81b608002690376e08014080205f03a228801c08009eb0469808020026d400018080a105007d30802488b238001e02e52c001c08019c700540c800e08035e70006e880660a22e40004061c2c00140837da500005c8006081714f0002b080281fb4200504385f380204080214f00a8f080687cde00002a1d4f5c004e140a700006,
  0x403668002a0800083080030502730d003c0800265524d84800e913280000c9feea80018080696b01280880240848c2f00037080460801b7300ce04800e0b5fe73000008804c040dd0002c34b1a8000408ee30024e3db67c03f6081c83700071881c208075eb002f248012043c600046081c26700030c801e08000f13915488012080254b004ddc8020080074f0054c480280804dfb002d3c800e405fc8004008020c500fc18802a080083f09126c803008000fb23accc808c024ca400f408004810f5304807e024b88000c0838f510003c08044080cce5005eb8801e9119e4001e055ac00046080b579004ecc80243d8c6c001e08002331034d0804a080132d007da4805e08009d906492084e00804b85003de0834a08576a30002b4802a38ada8000609250400b8101154008c080019101d1948006365f3800466c0e1c00020a561810000088034080020b5d35a080240800be117dc488048,
  0x80024147a85080244ad698001e08006f103d84c8036023240000a08003470072548006cd0aa0000208ee32100001c80a814963c000408019a915bfc4802c0820eb70002a4807e08158ed000110806a080358d00083480480801367007344802412dc2c004a08150650011f0801c057fa801020800fa70063cc84ca2f65a000a0083bb0d000060801408f3f410000688046c9fdd4000e080127106b6b0800c08198cb0001b8834c08000ef42ed60800e080010d10298c8010081bc5500054c809e027b1800881dea88002a08000c501d7cc800202f2c0009c080142f353a388016080001f3095948062024a7800060800c6d248fd480043ecd8400501629bc007c082b97f000954800254ea28006a08061c900468c8036186ee800cc0808ddf0058b080500f5330005e085e45f0000cc801a05770000841ae3e8001c029640001807bdb0009205158c0202,
  0x812bad0007ec80b62b0ec8003a3a32e400320c3ac00010080017b10ff20800e0808b910011cc809408048ef000f3c803e8c156000b2d3a2d40030080260f05d51c828e41df0000de08005c90093cc81d40779c4002ac7add801340f0f20010608029bf0739a480140806ffd001e5c80120803ae50078388012080156703163c803c11588c009a08000c7080040f02278901ca119d34006008000d308003b3024935003c080bdcd000194802e2210d0006c08000f1039e58808008040eb014ca8803a032c6400181d3a24000c0801e0714c0ac8074080427d000d848076a228c805b88c92980080080eb81000208805e219f240008081741d0000bc803c3aa63c001208002e34d66b080180800edb02ce60800a0800fa103a64480066d4700004801a730000c0719e800420802195003bc482ca0803901012540805a080f5630003b480380800a5701e104803401d6340002,
  0x8026590896b8802c081f07f001030804808005cf16436081200805cc9000fe080481e0af0001e081ca5300008c80840830af300022c8034087f65b00006c808007d76400100819cc0042080024b00858080c80800ad941e8b086821c38240050082933900006480040801eef0044c48014d49d94004c0800fe90358a4804e0c0348000203235c00820848a0009603744c00f0080115913ef848098081c0030000c480585c2ac4004e081485d0001988014080229100fcb0807c08034630006d8801e1309ec001a0800d6905136880240804c0d01ac80801e0800b47003acc800609440800220804453000a5c801e0800107b21148800608f710500003c807a09318670000388042047a1c011e04b67801be4e9184014801d96400060800d3d064c20804408018fd15a178800603f2ec021c080b2f900050c818c0803d2d00a544807208008410831e8801e37013c00640416940108,
  0x51bfc400060855d1d0001088006080af9f00705c802608009050034f0826a08011150123f4849c08023f3107b74800e451c18007c080047f042a508042080006b08002ef12ef65008c02d11c008272d59000080803413000e8080460800aa9006da480380895fc000c0feccc00640cb28c000e0804357008b7880580806ff50015d880668e884c004a08127d300083880dc08001330912c0801a0800cbb4860c48168041b6c009c0b2d54006c0800e09001c4c8028159a5c00420800a8b07e37880a4123c50011456a878038230c8c4000c083887b00015c803608089270004e0807a080013706843480400815ba10000fc800e0800b3f005390803408007576d4778805a081ca15001a7c802a0800b57009360804e825744003e080954b003c6880122c243c00520801567009c0082605ff8c000ac08002950c6e28802a080384b00207c804a0dcd00011808000fb080022304ca710018080015b04b4e0800c,
  0x80015b00cbe8802a08011d1012c0c806209e3e000182420b00018077140000c08078a100057880540292000010bf5860001e086c82100003c8116bd7e58000a092865700000c800cd1e2b400180a88ac00500800277d656bc8024728f6c00840809a4f0029fc825e080831b0001d0800c080103d009308801608009a30092dc803208013810639088046080288100afbc804e0804115017ca080300800cfb0b6dc0808c46a3a80034080016f02f1c0811c08191cb0007288004080035f08f280811008003011edde08360080050908007570057a1005408006ad132b9880a01e0b88001412419001260802861000ebc801008005bf0463bc802408016cf003fb480241800005c6825c80542cb40400544a3c0400fe0e52f8000a87f3b400920804d2f0017b0800a08002411b9b7c802a05449801e8a68ae8004018a51800301b6048000270f82c00060207e8009a,
  0x800949038e6480520800089080016f135811001206fe64002c08006ad23c4ec80040b5b9c004a08010a526c4e8802868dd68010e21060c00c009480c001a08011ab0471088054081b2ed0000d0806c044968006c08002ab4dc600815c08003d115e81880d8d608280262027264024201ffd0009c0be4480004080300d0024f080301868700012080060701e51c8018080033b226b8480129d8258006e080403f04cd74801809c7ed500001c803087407c006a0848ee30000a880ae081eff7000c9c80780844e7f0000fc80c008125ad001314807484128c000a0803d3303bd30807a0502f4009608005d50939b080160351cc00ae042f7800de08000a3080035907c95d006601a1000044020d28000c08107690000e080847f01a80042080134f049fac81080845b9f000364822008022a308ffdc83180804c93013344803208004cd129170809a2550b4000e08030370009a08034,
  0x800c6d128838803c1cbd8000bc0318b80004063f00005a0801763002754805617b5e000460811fd1000d7480a408025310021f480e80804613003fcc8050080281b000c5c80c451adc401bc3e648400e4080af090002f480d808192d30009b480e001b76402a408008bf00a7348006080469d0018908012043d4c0044080539500b6bc802208003730176a08032c4cec400420284380064080067923a0f081ca9015a40022083cebd000108804808472030004688086080788b00277c80060801c45000b308012103d5c003008992bf000064808e0807321007a70802a08006b90f8c1c805a08037c9072228803c0806c29001e30808ca573e80088080167501ba088156d445ac013208002ab0057488002d2fa64001e08b45c5000028818408003f12f3c10812808045af00094081c80805a0d00a37080a0754950001808037ab0069c0800e4136fc009023426c0012031e200096,
  0x37ca000421e75d4000c030584003017a334000408000e508002830b5bfd008417ca84004e05ba88001a9ec0d4006a08012290010508134022b38018c09da20b000010804001b570000208006550b85a4809a080e8510014e880600807e55009fa880f008034a500f4688218080160707cad8816002a708012808023510994e880420604e400240a9b140058272154001a1b23680064b209e0001a0800fa300ab7c80160806113002ac08024080028100c2e88042084b5a100008480121073d000921aab3c0052027588002c0231100004080a74d0003a8803c08069f70018f081220af1140642020378003c080041b00bbd08036bb009c00100a053c002a080069d022e9080060800bc300615c80060802b3102a7f88042097dc400c60833ff5000198806608002570457a480140800fad007ae480040800305017724806e0821d550011f0804c,
  0xab304008208002959b40c08096058e3c035c02023400941aa84c000e0a3ef4300000880760847b9f00018c801a828518000a084840d0002ac800208003fb10e6e0805a08b7cfb000014806c0b951c0016080d5c1001ba880320804c1b0245cc801808002810064f4802ed00278023a08000131ab13482fa080391d0007508140098f90000c5c33a8000408011ab18e310801403d9b8000ccf19d000340808d41001218809e0a22740082145de801100802b7b00224880a20a8284005816160400442a529c001e0802cb30005f0801cc4492800066d6bfc004226d5b800200801999004d1880e8080c27b001b488350072748002a530f14001201a0000034040d280060080036d861e8882c00800a57002f78801c0800e2f6bc76080f0044040017a080a8fd00792c805c080033b012844801017c964002c7cd2ac001e,
  0x2eb6800240804e19008f2080040801bd10196388030080022d019ff880080805261000578805408005b349d78080961e487c000408002b30365dc807e080510d00309080564037740016089e25b000018801e0806b0f019bfc801ad18d38000a207624008608030790204e8829e08004c14af6ac829a02bc08003c08007db05430080068919240054206acc011c0e1c2c0138080006d027d9c82625ad860000e47c2040024080159b1fb6a4802e08004c758c6e0802c5ab908001c529890002654403400120800281023920800a5e12140020067034005ea255b00030080e80f000510803008002395174d080620800d3d2da3dc809c668d2c004c0805aa100f294819a080004354d9b881d808ac547000048804408000970800167027bf1007201bd4c002201bf7800068f31540036186090000c0d1cb800b40801d5302cd3080a8044760000e,
  0x8059030010d48018080a7fb0033e4801a080434f0017d8801e0800be1017c2c805406cbcc000ab17350000e080050301eb5c80ca08660bf00006082100c0480037808002d7163f5083f6061a64004408018c1041554801ea61fe0004608008dd00d2e4800208014b7003bf0801008000f1042810802a080025908002c5037df5004401e514002204d9100006082e3c1000a8c80080d1fa40016080006508000958dfa690026080b6290013e4801e08069a300184080060801b9d000b5c801801aaac00d21f51a0004606b664004835334c005c080051100434c80120809a250021e880369c16c4000608007eb0c7b50814e080003508001b72b6b9d013e6499080014b212f0008a19bcd4008a0803a4b007e38801e080215b0075f480fc0e428c0016080aefd00019885a2080485b00056c80940c4f8c001e080007f08000e90edd8100240800a6308c3b8802a08017b90c97d4805a08002e30057308078080378d001a40802c,
  0x5050d001080804801000700802e125c7c005a817a10002409ee08000e0800d6905368481da4e501800784c3748002e08013af014db4802608002c50800593008b4100780800a630b09b08052099ba9900000c803c0feebc002608023ef0a62888016147e94000608018f5010ef0800c080dfb50011b88030233e08000c39e2e00006081a0e1000354801408007cf00ae44800408001eb012144808a080043f02b89080c63bc2a4014a1e8010000ebff56c003008047bf00224c803408009f500642c808a080005908000a7105799003c080b3110003c0803006b16002d0080009d0474c083840805293014298800e3a37b4000608006830b18908066080076100fa6480460800aa9004308805408000a708003710192910074090631f000028809a0c94ec000e7289c80016026a84002c08030b900146c8024121aec0048c3235c003c08057e500038c8012058ca0002235f8440078,
  0xb7dd7c000c0801421001bcc80600c79d400780839d510003fc81ce0894a5f000048801e0806e29019e0c802a40a2c8002c08001b701b6d080046fac0800424946940006080074f0860e880140722f000045ccfb800aa080438d00ed7c807208012b9010e70800606d97c003608007791c8da883c008035bf002d58843008009eb00ebf8801402899000188f9a40005408006d9011de88052080023300a68c801a080015b00dfc080660221e40028080045d203e4480c6432d08003022d688002008022670014788034081b3d90007b08012d92114001225dad800180803925000df8804e521214005a0800151042b58804808009ad04dd18803c0805ffb005ac080420800e3b0130bc80060801a4d0046b0800808021af00dbe080280801c73143d3080b00801feb017dd080408498d0001e08218dd0000fc809c03cccc00868de090002e080077905bd04811020e57c0432,
  0x255180054095c70003e6e25ec003a996b400056080944500059c801808393e30001ac804e516008002a08027e30007dc802a0800f4d2de020805ecb4804001e0572e8002a080017f01f20c80680d103c00b208002f9050b2080140f1618000c0801a1700fe20806408006c5021b588014142cf001feaf5fbc00180801db70016f4800a08001cd31cbf080365dd5b4003002d294009808024b500a024801601f27800060800c9d6dd2ec801410f1bc000a08043390003c080080800b5d00fe308010141d500032080157d028664845c0846a6500017c81a4080fe9b00044c8016377e800006080735b00068480c20803653003010801608078e5001e9c80080368d40006081d5390007d880101d9da80038080002508001610a62e9000408f973f00003080e6080052f00b83c80100800b3f027f24801e439608000c08ed563000030811a080050b017cf4801206a038001e,
  0x81191b002770806408023f9009e28808a16e4140014080067f0046dc801608052150244e0801a0292e4001808027b3000b9c807e080159b0064c0800c084b75b0002f880340803acd002f40806208015f70024a48018080156b09fa1c806408000a302df84809c083f7c000202c8880100082887d000918805a080b82100090c8072080049d25d790870a0888ac00780319dc00280807fc3001aac807409d864005433e51c000a0802cef004668802c08008830a3d20801808a7b31000070800a080097750c91c80d80d413c0074024484000a0800a3909f210800e089cde1000034800c284ccc00aed540a000940800a317049b8800c080029508004bd01782101080b98b0003e4e0b9c001c7217c400180aa10c007808008050042e4800608003590acfb0800603ee74006208000f1013220818408000c5080011b029389001e080208902bc14830e3ec48000280290d0034e0814441000d44801e,
  0x8000df01977081ca069df40058195a8c002008045f50004ac801607c080001808007eb88f050803c081ef890000a8801ed01244005c90572c00820800a75040ce080720802ba50030cc803608107510003f080180820e004d40348a8000c080059301b4e080440b514450000088024ab9850001e368fd4000426bd64001e08006bb010c50800290e084000a080008b0543a8801408938b7000050802a219d04000c01fb6400a8080067900326c80e4080611301c124804e08015c500287080ca01cee401b20a4ed80028080018d03ca3880081f61a80012080316d00445c8084080032b7e7d5c81145c116c01da080300101cbd0803408028ed0013f880420bf87400680801c8b00d694802e08002f902aa08830c08021fb02bb60804808001cf1c82d080920808bd900538c801808012d1002414803a080023900aa28803e0846ea700005c800a08326800080807dcb000e38800c,
  0x3056f8001022b618000c0775500042080179b00116480c008006a300fc6c80020806d2500d448801052b9d8007a081ed030000dc807608023dd006ca8801e080028106681c8024080024b058f44800880b4b4002e08001bb0372d8802a0800827ab930c807808016070176c480a8ba3174000c02bb9c00120800dab00739880240802a010066608210080074f00d2c081a008010c100238081d80800bb910bf30808a01fc44000c08135530007bc827e434dc800060800b65002d4c802236fac80002080035f02114c80220813c75000f90807208008a55340b480ce08054c500a9d0810e01aca400c68221b8001e112034006a080059502c59880060c2784000e941cf00048080cfb5000320800c1012280030080721900b3d8809a080016f14793c8012092eb000620d1c2c003c08cf74f00001480541f045c00881ea08c00bc0a1e6c0156080163316cad88004,
  0x80032b00e5448056684b18005a3b41f4002a30df9000de3c9a94005a04a90004600800b8d00c3c0806201ffcc00be410a00015c0801337030a08801e080036d09d9d4801a080038b051898802408a11000540810345001138804e080059f06fcc4807806f10c00526b64180128a06f1800040b8320000e0803a15001d8c801868c884001c080017f0399cc802c5f92dc001c080002928e2dc800c1ec23400080801475022cac8006080085100888880d8080008907a5b8801c0802149000ab080964a6de4003e084a9b900015880a6080198100ecf482fc180e8c05400808b07003d0c801008126410000fc801e0803ee100e68880080294e8006a0d536c0092083a939000560802e0800b47170a0c8026044a88000a0a7d0ff00000c800e08005111d67c880120800d8100adfc80a00800a3d019e24802a0801867009690801e08032cf0005348024080035f0080648092,
  0x2709f401c6342ac80020bd12c8002e160bfc003c08000df08b614800208006553c8ad080a0080052f0b0430818608c31c00020257c0007814a010004c0a3ea8003e0800209178c24813e2a184001029cd94c00700801cb7002b5c800c03bfdc001e080080f2d5658801203a0d4006c54d014001a0807a9f00e078801e349094003c04fec402a419116c027601e0f0000808004ebba36e080960dc8ec0070080011b07d1cc802c08098b900068c8082466e4800320800d870353bc8022082b3030007b0805c08c1b800181471a8001c08022670814b0833008010b10e0eb08002229cb4001c216144001e32947800200806ac1016238802a0800d2d01e40c80060817d970009e88042080012501792c8012080413502ba30801008027d1031e30809c091e480080023108000a,
]

theorem S0 : RSFrame.seg 52999889000000 52999889998046 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000011451500114451410554555454514115555055551551515554555555555555154451551411555555515511551415555515454554551555544555455555411454054551555454554551541555455455555451555155455555555555515555055555555555055555555555555555555555555555555551511555551555555555555555555555555515555555555555555555455515555555555555555555515551455555555515554555555555555555551555555555554555555515555555555555555554555554555555555554555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999888991808 0x0 D0 7495 = true := by decide +kernel

theorem F : RSFrame.finOK 52999889000000 52999890000000 52999889998046 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000011451500114451410554555454514115555055551551515554555555555555154451551411555555515511551415555515454554551555544555455555411454054551555454554551541555455455555451555155455555555555515555055555555555055555555555555555555555555555555551511555551555555555555555555555555515555555555555555555455515555555555555555555515551455555555515554555555555555555551555555555554555555515555555555555555554555554555555555554555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999889 * 1000000 ≤ n → n < 52999890 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999889000000 52999888991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999889 <= b) (hhi : b < 52999890) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999889 52999890 RSData.cov b hb hlo hhi
