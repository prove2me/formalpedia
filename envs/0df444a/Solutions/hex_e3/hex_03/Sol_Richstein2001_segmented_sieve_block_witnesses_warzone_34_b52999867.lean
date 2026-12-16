-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999867
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:07.406562+00:00
-- url     : https://prove2.me/submissions/b995f3a0-a574-45e1-86e6-51fc777be660

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999867. Every even n in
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
  0x3357000b0080166d13a530806a08039fb06fe64804a039ba800040802173000cc0804208000a34c2d4480120802e1906352880200800241023068809a08412e70000e480060800b470bad68807208068ff0026c480780801777019d94807e080228701300880123638f4005608001190180f8802201d94c000653acd80002080030102347480460819a1b00016880d208009234793ac806c08a3b350000548018118fec002a08046810087a880240802821000a50802a13182c0026080224b014a50808a081fc0900074c804c06720c0042080006522dd008054975af8001807f9f8003e0801ecb0031248016080b6b1003a80805008007570f4c6080460900e400260800eb706b3c88004080009d20e200804a03332c006604bbe0001c0804dfb0011b8800c08006a30a6b30802c05cdf8000a7a4ef4001808018a70156b480b603e2d80004080022d156540800608001b10a170c804806af741616,
  0x8002a50099e8805808006ad0055f8801e080120d002b74804a1c9988006c080011b0242208016094974002008023f30006ac801c0802519022adc8012080221b047568815e74f5040034a8f864028a08022730166608186080064d004a6c80420846a3f0004d080486046400064080074bb4859880020803daf0005ec801c1a1e7c0036080015b08004cf0152d100060837f6700065480900850da30000fc80121fcc80005a08008210c444c80320372e800240a22e00052080103d01098c81a6bcc21002fa795b8c004682971000aa080035f091e3480221d4e280014b03a500006080d7830026bc800a05211000060530ac0084a54d04004ebaf360000c44e068001208000bf4d763c802a080259d0bc970805a0c61a4000c08008f500afa480549cc984001409f2ec02523be09002581c70e000580808351002fd0801e08001d303555c8012,
  0x36048001e047fac00960800cf700d410801ad47b0c0066d1c950000aacf7c40030d670640036144450000c033078002c0801b7301ada081f008002390800241009901001408004c7133808803008011a500635881600814f8f002a48803c1d64c00024b9f208000e0f6ac4004c080b62f001af481d608334d3000668808a025b04033608007d317f9f8804608472810003848054080f4210002348054080147515d26c80f09491f4003808392d100040c801008b461f00003c804e019e9000020805e3902626480542165440076080457f000858815e0800c5b00c04c80063c40d00064080349700517880020d125400467d8548003608016db00c65480b40cf4bc00560810e1f0017988022080da5d0013a4800e2ce3e8003603f1e40010083fc400500804d0f00127c80340802d610133bc80c008008e13fff3c807a01e010005e02004c030e,
  0x801c19006e40800c0b803800080800b11047de88028a884d8002419e300001a08005db02795c800a2bf458002a9b39dc00089e1cf400fa080001308000491847a101200801ab107c62080180823053000270800215dbd40064080044f023844800608003c73e55a881042cf83003f606849403341a8d04006208017a50273e8801208001330800175076e1d003a08005db0521a080361c88ac000608241cf000108802008084af00093880760800101080016102d1d500480822e650004ec801e082e8eb0004b0802008129af0002508052080038b150c9c800608003134614008002080118303c464806a8859d800428f796c001803579c000208004810108b0809a7301ac00620805093000428801c0800061049d408020080997d0040008048080df010003d0812c08497b10000688022bc48ac0188080060d72b4ec8198374bcc00ac06309c005c1323a400b4080384b01259c827610343001cc,
  0x8012d100418c82700802e7f000b0c80640dbf0c037a08007db002128809608006df20f4d480880800dc700344480980587a4002e2bbde000781d9310000608004c700870c8036037b78004a080015d00b17c804c08013bb00fcb4802c0804c2100047c803a08007278e8000800c01bd98002a086b74006c9aedec003c0806e810002f4802a304a7000060657fc006e08000bf080011b0184e9002a08c1fd300002c807008003e506c15c806008016d300272480321d60f000820d1b14001e08000e901e4b0801208016391fdcc480424149d8001aa93684005208002e704cad0801a6d0c6400420800097080029301b06900765d675c00300804f85003c3c802a0806f83000228804e03564c003e2b4d8001ae639b940230083e2b70000c480ba1d9950035437b0b8002a52d11c00ac08000431ca01c814608001fd009650803039dd300018080ce00010,
  0xcdcab8005a0802cb7001d7c80023fca90009605086c001008000b321de3c809e0b20b8000442ada0006617093400740800f530620fc802a318d88005a0c48bc0030028f3c00361d124800060800a6103a2dc807c0817c5d0029ac801e08008510510d880320854f530000bc810cd387ec00300800e7d01dc7c80a8081686d0003b4800e38f8300750080076d00563080460681e40068733f3c0082080002908000e505be910002b0f9b4000c080833f0075f480060a68a21000008800a11e29c005a079260000e08009711a1b44801e08f428000c08004190e9050800a0803703013b548042080ea7d001428807228d61c004e0527580026080023302b3f4809608001f73ae9e080700800c11001740801e0800d01028374806673a538000612438c0002080268f0ffb38801608011e7031c748092081736b0022d880040801e4f09357081080807d750039c0803e,
  0x20dc000a208024c5000c6c801408005ab004ccc80b8080047f03e2a4802608001e71080b8802e3788640050052144008208002b3a0dcb8803608000a738c4b4803810dd2c000c1d9494000a080181300fe1080269fd76c0042083d193000040806a0918fc002c08003d1014a44806a080148d0111c080087360f0006008046df023c50801003f93006543ece98000202bb2c000c08043a9052d0c801c0800e4b2212ec8002080b4c700241080120826ee100013c808a7383b800d603bd540272080279b00359880041be28000140806c59019df8800608025730019dc801c08002e359ac84805c08023e3075cec802a0802bf90aaae8801e0837beb00004480100807f430009848042080230b0027a8800675204c00360b2410000e0801e2f0bab2480100803841001104801201b87000ba08282f70004bc800e080032b00aac0826a0801cc900c4cc801c02816404ceadda080018,
  0x5c4c0c002a029c40001a081fcdb0005cc80280800fa702892c80020806b59007b98803a080dfab001f5c80182f0d6c00800800f17002044800a0800469178e00800e08540bb0000f4803a0841ce70000908024080004908000ef1066390014187100008470faa8001c0a6140000e38546c00b208000ad08000bf056f410020a5d60000100800065080050b0443a1001408091ed001c8881b40800a3d220ef083920809ded000c7c82e807de6c001c08017f5015fcc8068083fb090003c48004068d9c006036b55c0072251238004a1b3c040024081ae2700028480f4080187d031884800801dc54000a0800161013ec0802026b4800028024c3000980e86000010080090786aba0805a08001850bde34800e2fe730006a022ca400080803bb900064c81f00800dbd09d64481825b376800160e966400060810b25001ad080b6080ab71000514804e080017f25c79880040231000060,
  0x813ab7000bdc80cc08027b90005f4801201dda800080800aa90184d8801008059450012d88086bf027c00a2080003d05a9388004028a1000080940ec1000020803a0611ac0788080131930c9ac821c08536c002808024670a7424801a0526a00072019e1c001601d790003004e330000e08003059f7844801608007f701d74880546ffd80000608007cd25f0ec800e02994800420814c110018ac801003ea6c002a059160003e1bbddc001c08013df0199a4800608001bb046020800c08060730017e8803c01f95000128acfe4000c09450c0012080c6b900615080320801085036e2c806407e6cc0024080cb0500566480801ddf7401027839f801020b4bec07c026c874002a08001eb026ee0803208070f9010d2c80109570cc001209d998000c08005c919c620804409ecf800c008a5980058096f89d000018802a,
  0x8013ff2f4eac8054585c6c00aa03b630006608d4b4004004080c048210174002b8451ed0003a5c5fa4002a080010d0c52988044081930f0023808010080005905d060800e0a6fb401cc081389500306c80660802e3f000c60801ad4ff44007208010bb00aa38801008000c708002f90bc689002608002871f289c802e036f000014082c480012080201d0029e4801006819c00b62fde3800120be0f8100000480220800f670e7840800808048cd033a90801c45b4a8019408003973545f081184126e0005c7dcac804483ed9d80026223c64000c083814700044c803a0255000086acc124022c49a7e400ec08012472997c4802e0803bd70007f880080802e250026f8804c08004eb13e3c08018080100305883080020800fad0011bc803608024df02efa080049438a80056080b3870034ac8006080276b003160803c080266900bab88028080014b0151f88012,
  0xa33fc0034080129733e154804807fcd4000203fe000010080029519d160800c028278001e01cf2c002008048010006bc807c08000ad080026b01871500501eb71400dc080215b00282c8042080018d058f38807e0802fcf005e7480120ad11800540800cb30020108020063b900010080463d0031b0802610ab4c00de053728001202f09c0066094c2800160803f59017004801e0800aa93d9710806606e574003817e1d400c6084bd870000988096375cdc01d808000c74da8dc83fe0803c710007f082080823d910005408084080587b000288800608070570003fc80847d1a74003e0805ffb003e7880180806b5f000478804c01dca000aa0802485004264804608003adbdbd00800e2b7c84002802d0fc00241e0c54005405b884003c0800a3d00caa4807e64cdd0002639875c0012100002b2d71c0802212984c0024080006d0be80c8054,
  0x806899013ee4802c08010c9001294804c080399b000b6480c246457800780800f250b2eb880340800223009ba0803002ff400014082f87f0002788084772e5000ac083cb6b0001f8805a02a4d4004215d68000020800cb3046eec802a0d83c800300462580040080267b00613880180802395000738806816d4f8004e080004304694c801217777805880801ba71dc70880040810a8f0038108048080009d1af9a0807808000c72d8250802a082c4fd0007ec80c8083835f0000bc801c5a387c003e080170f018028821c0804f49000f20801c08007b5011e688012080e83300270c805a08003f5080044f006211003273e44c00220e01a8009e01abe4000a0fc91800205cc368007608cd9e100003c800c080011b018234802a080005308000d32c5681006201b28c000c08299cf00029c801e0809f89000188802232f39400420804a6b007ce080184dd090007277f63400a83e8adc0620,
  0x1bf6c0002081c6ed0008188012081fc15000bcc800a0675c000260800281281d2c80061bcd1800b20633fc005674bdd801d80800259315678808c01f6300094080173300481880ae3ff0540014090b8ab00002c80483c91ac00420bda100084112b68004c0800db7009b108032059c5c001608000ef08002a50e1961005047db00000452f4e800ea084f8d900006c821e080009508002650f39f902c8114648015208170650005b4800c080026900ef5480a629fb50008c080186702a448803c08000df3411408016080008b08000c70742d50036072a68003c72e6d0001208243f500018c801a11dfb8006a19e24c008a081a2a3000090802008005290031708018080993b000200806a0a77e4008a080096b00310882060800821002314816606ffc00074040378004c08013450e8bc08008080008907a330800c080005308000710675e900820bf5a402ee080c1e70055c88126,
  0x82c374001208003130fe8688030080848b001608800c08000139f7800803c08001d30800779009fa900325c503400061c7eb80040081c9d9001b48804824c888003c60843000629d227402040800bb70accb48270044a8c001204e340005892edd0000608015cd000dbc802401a784002a08141d9000228800c08058f9000b10800808a00ed000040803a03a94400b60808e15000220819608016c300d974823608005810e8ce8803a080dd690003e48012af18b0001e08002f57c761c8008459eec00162a7038008408000711667d080120df5fc00ae0229b0002608169df000a0c8052088bceb0000c080140803e4100b9d8814a0712e400040802b3f02d774800202163800340803d6f000750800623fa9c0050082498b0006ac802208036e903b820803c0800d3d3a6ff8802607f774005e080103f00c7e0814008002f51708a082861164e40120081068d00161481ec,
  0x80116f007d788036628f2400dc0402b4001208000c106417080020803fd30130f480120800fa1476f98801001e9a800b00800301080033d0069990004080620900288080ea08018df00498c807e080195b00321080781299c0005401f758006c083e25d0003c0801e0801f9d001734801e05a078001808006f7044658803c03ae60001a0fa3fc0076080831b000300805a08007cf02753480061dd840001e0818fdf00051c802c084c74b0000bc806a08000ad70ec788042082a1e50003fc80aa080004303a700803a21225c0036080002b0800035c1542100b630d46c002e08000c50205f8802c08016f919ea00810c10de08007e614b5c00920800259094e8880b4b32fa0025e089237700008c82100c44840078080038f05f75c805a08006555086a0801008001f7091ec080b4080fd0f000eb8816496efb000d22582e40016cc0b40004e0800c1103a41c80a82b1a6c005a9c3ae00042,
  0x127110001e08005a703bcdc80420800419d9cf5080562b2a7c00720816fc90017e0807283322400300800ddb0edbd4807808008ef82a744803405555400660803cdd0004f88024080738101c890803c0800a9300697880020804be500947c8136080428503cd0883083009c8000608009a909f70c805473ef5c011e080ca9300448882428a3d7c0058057bac00da08003df02ae60801612672c006c0803a1503077480543499bc009c080366b0248048086024050002e08012bf001b2480660589f8008603760c00123389d80016080509f0012e48032b62dc80018080aa35000778801006fb2800b40944c35000030807808006490341a080180800c8301a97081b80807e6b00128082b20800ef942f82c8306080107b0eea50806c0d8bf80082080022d612f9c800e08001a5278348804c95f880000cd9aa18005c0d1410000608042dd006eb480826b4ea00014,
  0x80e2ff000a0c80186827a4001e08001e73571d0803608062ad0003dc801036cfe4001e080c1ff000648802008017f5266d5880180ae5c80012080354100043c80100803b23018e4c803e08040df03aa4880a81fd348006478e7c000b6080136d002a94835a03d7600306080043f004ce480c608041f90004d882345951600082a93cbc00240800b6f00459c80083f232c00100ed414000e063068002e0805a13001b0c806c0369cc003c0817b7f0009fc801e080032b0062a080304194c0001407d758000c0800773023300805208001250800209023e8d00d804d2ec001208062510160c88024080b2c3001140817a1c62e40006080058f0234c08086da4f64008e080771b00292880740800727019190832e269cac00e08a1abc029e907a2800320803bff002b048036b4edb8006608504c00f604321000180801ec7001760802e13fd1c002a,
  0x8000950bc21c803a0800373036e288038080202d00882881ea08013df01a4cc803809866c05640803b2100367c809c01b224000ca44c1c0034080017f00e88c8024080061f0cf3b4804408029e30024bc801606d038006e920a2c00160a81e0000810c93000043988f8002608022a300485c800a1316880098ba13a8000a14a8f40012100008309fcc08042062d0c009c08003df0bc244804a08041e70025f08016080098fb31474803006a77c000e0267e8000a08049e10031a480320853f0f0000d0804c0805ae500028880f2081882900017c82aa0806d73020b808378c2367002ca080016f1c74e480300a4c94003206752800340e15700018067fe0003e1000089180d1c800408057af000e94804a01cbf800666734140070080350903f834803e3a3f600036080047f009694800a0800dbd349ce080021a02fc001608043f900b250807a,
  0x800f2903ca68834406379000841060b8001008a47fb000048800640a0dc00c2cd77b8002a4f2cac003c03e4f400308a53fc000403faec0062080026b187ae0805808084cd007230801a0a74d40028081147f00260480120be0680132023bd4000605cc28000e0ea98c0040080089b1c4244800808020e701b4cc80160802b3d06d440803e0d8dfc000a06657000120a42bc00d808054a900cb7c81e20814cf50001b8864c08002d70076808038081da8f00011080ba15e7dc002e080003d115440802c1b2c9800540272c000360801ac917fd14801c058e6c001e01d6a0002007ee6000061e3634003c0802a9d016f0c801008282400060971d0003c080003508002e30902b90030521e38006609ef3401a6897e800028a04fd000384d5840002209afc3300000c8060080006d052fec8038,
  0x80083303abfc805c08c9601000014801608001910da76080061d8fec002c100004f04e22c80280806943013104801e13ca1000200801979002870801008013270103b080b40802653102c788048052548007a03121400183a717400040802ff506b124807a29ee68002406a630000c05d84800960ac9b400300800e8704e0d4801c082cc650007d48014042d3c00340801c8b002b5c800e0800d8d04a7c880be080015b080040701380d029c080021d39ac3c83dc0800c07227784801441d82c01060800bcb02b3c8801a083f6bb0001c480e80800c6d148ee4800eaddef800a80800305194468801008001330800167070d59002002f788005e1669ec00180800779004464808608c5b33000080801e080094f007afc80f608000c108001070908d9002e0801fe100adc480180815451001e848018080014b02f43c803e113420007c0427c800380d0dd800a608051f7000bf480c60801ee30017a0833808004c70039b080ac,
  0x8cd2400082087fc0012080009508000a31059c9014408017c901cc708064ce8db8009c0800af104317080440800685bb69188052c7e444000808004c104daa480220604b00008c5b160004e4d0f0c005a080017508899080dc0340380054080014b013230804e0484a4003c080045506cd2c80aed4fc4000a4080a6bb0091a8800c08002930641e08084087eaaf0000588438080030104a3c881b6080a9310094ac801e2d76c0001e05387c001c08010e70050f480661fa40000780822ef50000f080020841c27000044800a01db3800440803aeb069f508058080002f07644080368a4b9c007803e1b40032b828000064141e88004e0803be100120c800e08002b3031a80802802a2d0003608004cd069e7c801e030648026c081a219001ed082e60800bfb02a4a4828e08007c9123d08801412b660004698ace4001408010c902c80c805808006b9002a54809c,
  0x802bcd006824803008021e500728c80100804e8b025644808a08008bd0351a8801e0232d400f00800083040c8c80500803e81001ab48006d5da00003c080064700a498808405d980005a47822c0046080017b5b6bc0808c080be2100084880a2082fe3f00007483780805a3b00305c81d408295d300020c80ba0d107801260d8a6c000409357c006c08000b5063c54802c083b08f00004c801c4740fc0012080033517eff8802a01c62c000c24b76c004e0800bcf04ee10806202a5bc0046094b600008080a0db00e4b0800a2014ec002a0895a71000078802a08022db000864802a0800265010980809c0800e572df528803208232250000dc80707c6b9c00aa086af9900007085ec08001250800239010d59002c0886927000080802e0803161067ecc80f60645a8003608002510101c4801e0800ef9002f10805408009a9099eb8808c0802b5500d9f080160800b1118564c801208063e9005b80801208148ff00030c8018,
  0x6c1c800d24c99d4008608638ef000058841e0800c0b01f9a480145a970c00280806cf50026c4806008047ed016e9c805608002410a2f888022080d12f00011480323240700018034e20000c080360500dfa880227af3c400a2080012502d3c0808c088101300002880700804d83004a58803c0805b790045f08032bf80dc010602cee001be01fe14007608007db02eb1880020800c8900341c80280801b3b1e0b0480020866f07000220806614d93400100800191029ff4800e081e5bd0000e8800a0801ba703be7480e00801c3301be24805a080009708002c50768d1028008125c9000d50814605c2cc005eb8831800980b60a80048399968002a01bdf40088080062b650784800c383fdc001208000470bba58809e080114500e9ec807008085f90076d481eca1b6a401e2080308500b51080a650d084005408001a34da72c8032080378d00047880100804df9018498803c080049301a0408032,
  0x890400012080b21500056481d601ccf0044a0830d6900070483e40800b8d0031ac80300942740016082e1db0008288038080125f026bd8803639509c0040080e7cd00015c8002058c28007c08018fd04f5f0801805808000140bc878007008000f1209658802c041ae0001c09613800446a32e000220801615030474801e78822000180801367004890801e0808bff0001ec804810799400960aaf28001e0801d99002d3c801e4e69c000540800dbd002f8880ce0805d550010cc8118080033702f274817408003fd0044dc80800813915000c4482d063e50c01b008007d3004a2c823208508000180830100042b936f400080bf6631000004800c08548bf00002c80420384a0001608010f1000dec80a80800ed102b14c8008aa7424004208001b7052070803c215ed8005e08002b303135c805c34079c002885d4b400780806cb300783c80ae,
  0x507988000a5be78c00602068ec001a019f0000400800047080006d088981007e45575401087d5ddc01fa08000b508003b3074681004e03a7240330701f74020408016e50055dc80e401a9d4001009f9e4006c080051b545cc4800c08003c706ef7c804208082df0001e080500800bfb6e2a8080660801eef02ae84802e080c8810060788090080059300f5888008070148002a05fa74004603e0280006db1ee4009608008c318567080141dcb48000a08030df01365c81b0080016f080023300ac45003e082146f000338819c052140001403212801200a91a75000008826808002951e7db8823c080587b00055081263ab09400ee8129b800a20800bcf01af94801e06e7d800420812b3500030c800c08055670002f4808c0800713017194800c082e1bd000394801c080078d003f2480140801085548f2480100293640032acfa380028080094d5d45d8801a08826c300002c803a,
  0x801163005cdc804208101f50000f0802a51f08400020820575001418802e08018670121ec800c082519f0002f4807e585af8009c3db0f00026080015b017a4c800604e5c80018081d34b000428805208001fd020244801408bab8900002c800a08021af05473880120800cb303144c807e03d6c8002408007450368a0801e05e854009c08006a108e56c80020af3f9f000008801c0872d9d0000f0804808301d5000060803c1f3188017a5900c4001808007cf1990bc842e080602301f688803a081682b000ad4801408067c1005b3480d00802581008f348116080042d1ef2c08024081fd4b001718804e2878e400282279f4001208000c50638588078374e98013ec2c54400b608003ad0932b08016080010f1a433c8044080141b067034807007f494003808001b19a5fdc8018080033b0073fc8006038350009608024cb0a11dc8022080b131000ae0801a08005cb238f3c801608868000b608354650000448006,
  0x8014e7001d40802602bad4004eaed5680072059da400de0801949001dc88148080024b00dc9880c00805fcf000828807e7a3424000208000f109326880b4080007f1e5d40801c0bfce800020c01c4000a080cfef000570803803710000060537d4001e94fcd8004608269f900009c801808af62d000054801445dde4004c0800397005004844c0800e6b08981c83b46be9e4000c080013d7dec6c802205dea0001a0800ec302b23480280800d4f644db4801a080002b0621888076a85c040032023ea80154080013d08d8d080246ab5280024162f600062185e540016080628d0020d0803e0801c73018c4c801c080bec0032080001f140cf8c0040e70f0003010000a7065010808c08003a94e5a288006087674000a08001a5009ac8803215c5bc080403cab4001e08011ef02bed080780807f5b000320804808003d10162708078080e4a9006ce08016,
  0xd449d40010080015d4555ec8068080465d00113c80ba08013f30120988022080582b00147c800e3b3ed8003608005ad0052cc80b20800925119568803e0800cc7035144800a8bb2e8000208018131956ec807e080d523001298801c08002770080a0807a060dc4000a080002f04f03880bc080138b0eb5e0804c081a0a1000978851e11936c018c0800935006a04805208040f90003f08198080c24d0001e0803608018490054fc8050080260f0c436c802408029a10010cc801e0800949030f70800c2759d80016d9d904000e0809de700623080820808425000e9480023307e8002808001750b49d8802c08008c3141640801e965a04002e0800c89002148802001dd88000a01e8f400060800c91008418801e02859c001e0858609000270804a55ee7400786a73bc000c0800167080023300ce1500580800ceb00393c80420800593004200810e0805afd00086480d2032ac000de0803923076d0482d8080024b00da74818a,
  0x2bfdfc00240800e2f3b8b4c801e08005c90041688004225d5000d208064c10208ec80fc065754017a548280004e08047bf01f194804a5d18b0001e080fcfb0000ec80a8080071f0bf4f4800c08002e307d3cc8216080061f16868081cc08001c1015618809889172800c00329f8001e05ac8c00a60bbbf00068066f2000a608000e3020034802c080074f2b4834801e0cf40000300803bd10442a080340a8e28006e8e9214000a0800115080031301216900380202480006290944000608007c9007e4080400802e5b0213c0803c0f790800d8096f780126080017b00e79c81f21c97b800420804997000d8c83c0024a5c008c384c7400600800b1b00228480109dd064009866f15400a0082b84001a09e0815000008801808265d500012880de536dac008808018070027248020080125f00241c801001ba14001a080010db72468801e,
  0x8046d500b034809002e4ac001ad4f6f00040080025702d75080726c4eb4012c0432cc000c081309f00117c805008011c300b78c806408001b1008a2480aa01e740023e35b3a40020dd4dac004e0803e6304df1881320801aff00109480120d54600012080a829004a7480160800d4f003870806e2665fc0174962dac021ca324f401140381940046080031da4fa60801e0e5704000c0e769c005008002bd00d7fc8016081ec07000540807e02f45400960800e7107b6d8801e1fba44000c080de5b001bfc800808033eb00512c801e021ef800120800bb900ae148004080124708f0048012080050b0084a883ec08003a160e170805a030164001c0e10cc00120843e470003c080502de7e000340802f83001fc880420801f8501026c80020800493a01b3081480800053d9d520803c1832b8004a60ddd40006080c3490010e88016080090504185c8020,
  0x7d2b000142a8c9800520ce64c001a03fd9000f401eb5800300800469017ce88032080096b171e8c8006a013980124160cb00138c10260002a0800c07028d4c816e08022ed0645f082e8080036d10b360839608002c501553480248f1ef4001a08007790090b880100f6108006207c0340016080f043003e58803e0393ec00120800223007be8806c080e0d70001f0802a1089ac006608004092ff390802a153e140012aab3e80010188fe8008608007c918598c8042080016700bfc8800c05eab0002a0803b59000b3c800c83c4ec0088057d14006808000ad01be84825610efd800060800a75002b14807a080002f04d918801608005db00653480140594ec00480814a0100169c80220800751032c10800e02163400060315280016080bedb00378c8090024f9c00e05a0ed400ded0958002f8080cf790002d08036,
  0x823000010080bf0b004e60801e2c802c0006080636701f998804e111ec40002087ba3700008883c09e7ba800420808eaf000d0c80c008266f300028c803408009f50a749c801269a638001a18a3fc00340826f41000474805a0801307005a78806208014cb38d3d4800c14e4fc00120800329026d58800cb2d680000a04034400300b073c005631fae0027c25c49800220220d4001a080042701adb080b20801e0704fb9c8060080143b000edc82488810b4052ebe52e000728f0e7c000c08578ed0000dc800a084c1390002d08012080061101682480021fa428000a0800337009bdc801808174f700045c80300bf6c4000c2d3dd400060c9ea0003202c54c000a080043f00afc8800ece41dc003a3cb6b8001edb85a4009c189aec000c0802da90004ec807a080452b0140d88010412608003c081f51f0002408018,
  0x8044bd003c74806a08000e90e75b8814c04efd000ac0801367007cc880ea0ad5ec02fc083c06700021480280807267005ebc800c08002dd1059fc800889fd440010056c7c005408021e5014e44825e0809a75000330803206979c001e1e50b0008408013d901a6f8801c08009f708af90805605deb400364faed800040817861000510808c046e08001e2dc104013e080002f076ac0801808023d508b730800a16a8a40008092017b00001c801023ef14002c01b4ac00dc3b481c00e60800e0909e0f081020b318c007c3ac31400860800b230026f880a008092ab004758810408051970003e084c05901600032094b52300002c802e080136900df20803c0809a55000438808c23a7d00018080006d080041b02b5e1001008000a738130080120a2ccc0084080283100344480140807b5f000f148036080028303b14080649913680024080009d0834f080145210980084,
  0x810715000230801c080037708003d100d7e900140800f6b013cf080160a14b4002c0801a7d081e24802801c71c00b4179a9c0054080013d05edc4809208000c708007f701b3e9025c08aef2f0000308018063c60005c0855fc90001e880104d91a8024cba9ab003a20eea4c0048bf8074003e189560001e1b7fb4007e19ccb8002e080752500053480da04a9f8000c0800623060c8080460814435000864804e0775f800320b98b400120800bb70277908004080029300a8788012080142133af44804e08018550038b8802c0801d5d000bb0805a02b7e4003c080040f00fdcc809a08001a3028fb0808608041e700218c80300827c2b000104801608003df004f08808008022030076e880a2080361100a72c802a019f6000cc0802209008ca881b0080058f006518809a8405c401d01960c40004080158f0fcedc80020806d7b00abf88006080eef10001cc80040a929c006c02271c0020,
  0x808baf010cb480160802911026190806c022cc8002a0824c5300006c800e76bde8002a02b7b4001e59c33800300967d8004608084ef002844801404292c00480461cc001c64527c007e084345700012080b0132040009a3659c4026a0800be9059208838a037614003e080151f0010b8804e0804339000cec801008071830005ac804a0802bbd0069b880c008010a5003188801201d48c002a08011454c64e0807c0801fbb000c78802602b664000a080064d045b8880b03709780022317454001208001858f91c080020814fab0010b480ca024138002608000e5080058f0376b5005a0800da3001f788346080157d2289cc802a28e8b80008080048b032bb8820a080098501198482c457056c014a08012c1000f28800c0800f670125b0805201f65c005a080610f00a068806099fa98001e0800fad02367c80360fa0b00032080050301f1b480a608001d3007f8080c8,
  0x2164c000a29bf8000200800fbb0dfe4080521254b4003608000e93e367080060800ae70c1bfc80620800209038020802801bf90005608004b10e18ec811a080045da2ef9082ca0907ac02d6089012b000050815c0801349014e78801e080010f08001cf03a7a5009c082864300005c80101b26dc002a0805e9f013590804e2f3d0c005a0800059073500c0a40801c3d00c92880460f93fc001208000b3075318800c2e4df00026046ad400340820d250002348032082f71300006880221efe04004208006110123f080420800989007fbc8026458d40002242cbf40030085421700030cc01801d994003c0c108c003019e75c00ce08001b109656880528d8b140528081b2a70004ec80120804955002520803e0801e2f01d434801208010692c9e4080040800185080043f032749004264eb940014087da0b00010c80ba036ae802ce02fc3400f0080373f001bfc80200298dc0030,
  0x2a670004008035bd006a50807408005930092188046080060d04e0fc82e206a1b802ac08107ef00102081c208032f900063c816e535c80002001f5400076080038f005634804808076df00a26c8014080015da02ddc8054087d8df000094800408003fd17eee4804a06f698000c087b81500004080280801f8501a9d0800e08159010006d48084182644003408020ed038664804e080074b1c4418800e03ac7c00366b5b40002411a638003c02668000120802429001d4480ba0803cb505d8388048033fb800360801bd101388c80d808085d5003d54827608006f10045b0835a0805507000fc4806608655790000508064080007f03f40880362883e40018080024b1a490c80a201e258003e4ceefc01c80816f6900021480048980d4004208020c50077708048081bc3b000f0080c6b4ba24000e0544a8004630291c0024084a11d00009c8156080a6c90056b880a4067b70007e,
  0x576d0001c1e3bb8000208007cf00223c806c080c540006070270052e080fcc500230c803c16b76c002e083220002008026c3012e608064082c87500013880ba0817279000324812e0801d95002918801e08016b50010548028080009504bf3c801e0800b6511aa80807208032e900843c802608075eb001330805a0800de7010eac802870866c0020317e4c000a0800989023ce8807203cc84005c0800ae700c1fc802a08013073c1408801608017e900a41c808a08003fd0cac9880983f7508002218f474064a0801a030671c0801611fd3c007201d13000e416abf80008080340f054f8880520805243001efc803c080f89f00033c804e72006000a8080046900c6f0800e08001c908001f3092ced0154043494001a0800b89004fa880280832093000048800e080276b000a4c806408472730001ec803e80418800240800dd3003b6080400833ec5000060801a118dd4000c08020c300367c8012,
  0x82b14d000708800206d67c001e08090c10013e88006080551b0068b480420a1fd39000008803a08096a70060e4801e080011503cb888008043558001e080768500080c800c080075500b8f4803071a674004e080020b1aced8800a0817f9f0005c481260fa008005a080058f0041c480ce0802221006ad880460809d970088ec805c06854c01562686e800160800065080010702ea4d00064cb3f000623dcc6c0024d0fb04000a0823b6100027085b832c5e0004a081494b0009148028282624000c08008dd01a154803001ac640044036844005a08108f50002a8802815a158000208085a3013ab4802e0392e80018073f98005a0a3cb4b00000c800808011c3268d2480301dd8240022080009d026a0080264b4754001208015c500737081560806929000bcc8040b803d400426055e002b40af678000c11f6e0005e0800355006d4480180802149111c848002,
  0x692d0001408007d30d6bc8809a0800c0b027fe480082bfa6c00762b1358001402c330001c762e58002008001a5104618806c080377f00094081ae0800d8700108c8092080020904924080be094e19900000c800e0801b91003ff8807e0801163009c348036050bc0002a02f594003408002b311a5f480963bd3180240034cc80098080045500836882b00d5558001408eedb7000020801008014990010808044080047f0d92c8803008078e500066880300803367009278804008175d50027a8803e0546f4005808000950484d480200813dc9000314801208154d9000f8880060801fe104e3dc801608000e9080015d0647d10090080006d07d4f08018088560002c080042d00c848801c3e1b1000506f4870013608005934cdc04819a080cf5f000370810206338c000408008270208bc80485415e400ba664a4000cc080029501cff880800aab08300000880a801e3e800d0044dd80408,
  0x802ed300150080120bdf24004e0804a8f001140805a08003c7013fbc800e081bf8b0000b08060080554f020bf0802a08038c90045c4802808274c70001a480480b1234000208540ad0000988072080017f11c33c800a0841b7f000180802409b9b8005a049dc4001e080120d24b1788014080076d008c608010080003d0800199057301007208000c7015e1c8006080004f08dbd080a2122a8400d2086ab130000a880120800f5941cae4808a0800d0f02a6f080a4080c7750004e880ba080323503a094812485ec2400c6079560011c0209c8037208772e100004480823642c0008608074e70106ac808808001df029fac808a081157f0038108006080032901161c801876ca4c00140e50b4001208003474ebf38809608009773869a48076217ad0003c6800e8005c0807277001f4080460805e8500047480800801241007a74807e080095500308881aa1b0bd4014e0fa72802a23b90ec0160080010d010464805a,
  0x80006108000ad939a41001e083e66300008c803008001670800283075a3500a208079ab0004608018080244d006fd080100806e750002d0802a0801979075f24802a3a4b3800aa22cc7c00880cf7ec032008012fd25e6bc803a082252b000150810e0801393022f2c801803297c003087de6c009009390c003008018c102cacc80440800727004114803a87a998003c39a290006e073454000a26b2c0003c02ce3800d40800095080026904862100ac08104390041e8821e08092c3000b6c80284eaefc00060826f53000a50803e080082300a6b4801c0809e810003fc802c03f96400220801ac90568208038859ab00030325450007e11a6a4008208005cf006d50803c08017ff003258802c080b16500a1c08006085a51b00023c801e217ee8013c080006d08000a3037201008a08108950009cc8012055cf8011c0808261000e3087f2049ef4001803177400160800d852401b080500c87100058,
  0xda4d400340803ec900ea0c804a082d059000058802a08005110034e480580801a2100c27c802008037c904eb74813638a978002602855c00724b3e7801b60800bdd006cac813e080442300850082980290d0018e080239508b45c80f41e6ad40132080570b01a1a880e0737a98000a08013c3017bd4801e0eeab8000e080076dd91a9480220a5a68005a083de4006608001cf03049880540f3db00020285190000a18c9b400200422cc0042a36c880018028af80094080083f00d0208032080d6d900350c800c558f04043008003d74e8cf480a8080bf6b00068480320802b8d0a7510801c0800ef91450c8807a4d7b5402b8069cc40024080922f0001dc802845ab24001e275820000e60150400c008190610000dc808419dfe4001eb28c80006a0800f5b002f048002037b68005808097b1001cc880360fae0c0026,
  0x806f9b0045d88090080220303814880423ba2f40002080002f08000a709dea100ca08020c501d9dc800e080337f00a390803405bd880054080c4bb0010208024147828001e080be5b00012c80020800e87043df880640b58300014080023b012d2880280824eef0002b880961fc80c0006044fa0002404f4b8007e0ec1e4004e08000ad08000e5017f41000e415afc000a08002410303f080120805c77000834808a080050b6d0758801e088886d0000fc80061b7f500018828420003203478401e0032cfc031605031000ce088d3c01ae080131900748880560800bf502bda4801e39a030003a08014b1031ee4819208018c706b418803e080dfab0001e4802889dd1400960604e0000620ac0c003c14970c021608010f10e6010800208008e109952c801e08039bb042490801e082492b000f448072120970004003a53000de08002810a3e24800608006fb0a64288002,
  0x80ca4b001160803c0891e5f00003882bc7c2e10003c08005b3013ea886e008021130028e8801008000a30800161019b49000c08000c712de008066090d6e70000248026080006d24a2e880303cdac8004008032350036788006080eaad000ef480140804ac3000c7c800c320ce40078070cc40022080263f012ca8803c0801b59030a508050905690004e0801675001d5c801008048310035948066080002b08000591f46b9002608016d300478c81c6021db000e4080357b0016088026080013901134480245059040006185df800160ed6cc00bc0c211401da0800fa3000f10821c029c38006c26314000120800db700391c801608018df001a10800c1a17680024080031d0202b0805a0825f51000384801409be39300001480641ac5d400e00207ac01f8041fec014a722bb8002e08004450052d480180802851001e2480b60850501000050805208007271a4ef480aa080229100bcd8803a080003d0800083658efd001e,
  0x8001d30888c4805410657c0010080217d04f074803202ca1001c008003df03b550800246fab4059403b71c00040abe7c00320801a2f016a9880821b12fc00300800abd10467c801801b4ec004408001a3015214803415d5840014081666900014c802401dd94001c0391bc0048037b54000e68c32000f68323f400940800a311b072c800e0476500006080353b00220c803c0d991c010008002f90517a48030080e29d003a8c803215bd380256bc1bdc002a0773e805480801b37001cb8807e8debcc001608003b988011080321eee9c0034c0bf4c001abbbd900018085e987000040811e20a864001808007c30078248006022308005008053db0019288048064bc8003a11484c000c0803e2f0122948026080f1fd000140801e08009ad142d3c80460aba6800aa080a3b7002f6c80520802f11003f008050,
  0x800133080031d04980101e808152ff00073081085324e0007e0807655000f6480a208000f1022520806002c4e00028080028304c5f0845808006650708a0814223a6e4008a0883bed000168803e0800455023f0c801009e7c2b00000c8036080068311a780800238e8f400280408cc00087fbd94003a0800119080016f066cd9002abf70e4002a08008e1024000802405bab8001e0803ad5004a4c800212a978005a9005140034245c4c00140e0d64004608091f30009188092bc609c0328bb5714019a03b90001240207d8016a16d40400960805b4b008198801023f358003c023b200032082c4d1000aac80220801fd3001b488002034cfc000a1556a00012078ad4001e080947b002100825a027a1c002408001391205fc8012080017f080024b05d0e10046080049d080051700372d00360abbe8003c6e0970005c04ff7800281783f80056,
  0x8024af000a94817a20ee20019608051a300c2f480140808353000a0c802e0800ae5004ad080420802d4901b0e4804a08004cd0cc928802e0808047000a148176439790008a080dfb70007dc811850b584000c08098a7007be4800604eb8800c808e8685000028800aa9a31c00080edaf400be08000ef095898801a11a4ac00dc32d72c0006080011b457a40802c08063f5000bc88004080759d00bca0802a16c704005422d8a40092080134339fbc0808297e4ec000e051be000ee08004eb621edc82969801b8009008000ad04efb8806438241004640807361000278805808013c3003a98800808008530f6718802203363c001408019db005e7c8052039228001a069104001c070d4c002008005cb002ef4800a08000672334a880140906ea7000050802a21b93c00a8136a3c00280801aab0be974802a08017c904a928806e172f04001c0808a23000ec4802a,
  0x800265cb4b1880be75981c00066bf4600012080035902e68c806e297aa00016080016102d06c800e01e15800ca08002c5c4b68480e60801feb008db880283eec98001808091610001c88012023934003802684c000a0891b7d000090802a080308503e54480de080021d2dbe8080da0801acf1a1134809402075404740815dff0002dc814a082fa59000858808c08000ef04f9f08072028bc400d002ced4002c1d48e4000408016f70017c4801a08004c70172e8801808088850123088024118880002224ba24000c1767cc00b60801517069ef88148c326e80044089cca90000e080340803eff01f6f8801208005cf049d9480380800f95085ccc802e01e528003eb9ef1c007804462c000608e80af000010801608006831201ec806c05d4a4013a08003b9014db88066089ec570000a4804e4476d0009c408ab800180803cd104d108803a084b3a100012c80e0,
  0xac788003008014b700efe8803e082fc95000514800c0805ba300038c8006050ea80042080eae50004948072c5e5a0006422bdf8005c532fa001c20802089000f1481b608011153a9b50807c1fce1800f2080035500979c8064613a4c003208011f50b68888010080443f000ca880020dd5dc001e080031d161168800c03ee30000a26e8e400d20314280036081c30300108c801e9ab21000600967ad7000030821c08e7251000018813e05bca400240804903001524800e0810b250004e8804809dc80f000008803c080020902d670800a57bf040008080006d054c348012b0e7a8009a0800af100474c80180817cdb00054c804a07ded0004c1040e80038066cb800a604a22c00681c6a4402d608000fb1aefa080fa20b584003c7d9f4c004a0800fb30045a080423f83ec00909b434c007808017c9243be4821c0ee1440036,
  0x8083e7003cfc80b407bf9c00e40801c19000a2c82b208000ef08001fd016fb100240800097053aa88006080064d003dbc800e08012df020420806409bd67500001880ea0800dc702613c801a05a350001e0801d4101db94801608003cb032988802008034d3005c18801e7e4fcc004e08004d505ff5085280800ae70de080808402acb8003c080024b05620080160801d21003f3c801875447c00500801fff059674806608001758bbb18801c0800067b28000801a08022a30a19cc8022037998005008006410038a88010080686300ca98801808042cb01435880740da5f000040800713002928803c0734d0007a0663dc012608000ad02557080280fc360005a314b44003201fa0800220801b6b001ac4808c5169740040be1d5400f888331c023e748bc0005408002330b2de880560574c4003a0cf498001e08452170002ac8012080002b080027752e88900300804087007848802ac05cc404ce,
  0x31188c000608002f502983880d49d4f3000603af150001e1f532c007c5a15e4008a2a4d8800800800c41002b788006080a8c700485c809601e1d000220812c6b0004d480360801a511a880080a20800853080b8c80aa0adbbf10000088012ae32e4004c022dac00740801ca5000bd4805401a5fc006602a350054aaad86400cc22ca4c0060111e04004e04b7c8002008011ef337fb880040800397004980805655ba4c008a03a4c000a008002cf022680805a080b0cf00090c80ba080f257002ef8810a164f44003a291090005008e80e50000708046b123dc001e0805b87000ee880c808211c1000338801608ffed1000054802603cee0003c080002f08006bb07a7c9006071e078008408005b30056e080f40800241c4cf68842e32072c00240f4cf4001608020290722e880240810001002fa0802c0a65f8004207ce740010,
  0xbf8798000a0803d970011c48032080001358000080540800a490627988070a58d180030080023b800148800e080549100097c80b2081fd8f0000788054080325900123080f608003e50068c48014082ecc900033480521e6f480024156450002a08006df005514800e080127116c28081d44170e801740805999006c5084ce0a52fc012a080050310560080440706480016080611b0053dc800839709c000a075918002608001df018094804621b73000022527cc002208011c5026f58801a39b2b40028080015b01f55480a80f0b1c000c078e4c008c080078b00373c8028080b6ef000384800e0802c17002938804c08002e397e00080800a5b000004039318001208014210f945c8050032794020a080018d6e3120832808007556a79d0802a03702c004808073bd01698c800e8a4ed000fc0801b4f002c38801c08f220001e11a354001e0814c80042,
  0x167be401000800c6100144c8030469dac00da080062b1231d080b208042f1001134809602ebc0002c20bb6800d2755204028608001fd109b7880183b1c18000c081067500015080140806180024080035b4fb50080180800a1f090f50801808008bd0ccbe080660800f47001d748082080005908000e32652f1009e047c24041420fa640016976140006c2b45c8005c08001c1168850801c0aeeb80002080501b00e96c80a628f1b800120800cb5384d8c800c080017500a53c804ad1bb980082080f8cb0009cc806808009050b7ff483c008033ad001184800a080155f00831080240806c05000af880125e8ccc001e01fff80032080076d0992d48006080958900b258806408016bd003270800c4886b8006c0806719000360800c20dbb8000208005bf002d4c802e08015370ddb38809c08010c937e7b08042229d0400b6080463900038080101ccb60001e032f1c0056,
  0x816fa9001aa4800431e39c006e080177b001610803c3a6568000430f6f0008608005090050d482bc1a202c001e14b0b0002408001910104e8803e471db4007008024410144b4806044de7c003604d2800006081d20f00008480360823fc9000648805c0809f73009a3080960804dc9000f2c804c08002590b72dc818e08849790000b080e208005cb0032c481bc08134d7002574804a07f060002a0802d6504858c80221ebad8001a63b96c00400233c400a2082f6230002d08002080534502b4748012743a38001808061c7001538803c08009850089c080280804c61003e70804a08002d707ae34800c08000b505e7548022080088310320080680801e6d0118d0814e05eee4038011efac00100800c8900635480320903def000010820e71505c02ee264cd80020a42648002a02bf54006c082a8a10008548010080092f0058ec8002080095f00ce68800409e880000e,
  0x80214f0320d082f60920c9500001c807e08006650eb86880522fefa400ae081230d00019881020800853b6955c805c0806d610084dc801c06227400b00a84840010080004704cecc803606e148002a058f5c001e08005b3009a38804a080149f000b5c8022080074f005f40800e080094d0057ac801608029210066488024080195100ba9080444734b800ca08017090048e4802c7f267c008a0801da518f5988058026a48003c51450000e6080059f069bcc831e0819f5b0000b8817eb0af54000e0800925004d60809474cf58008a0801835152b74822e080008b040578807a080050bb5488480ac08095810013448042080024b0ac608800c57fc60002c080011b146fc8803c02bbd00012080446501f73c802a080991f0008f8800a08006d300273c801e08006556c3588806208319c70000d4802805808c00bc43612400b2080e053000a98821208095090005fc80ccce1a4c01ba0800ceb041e68801a,
  0x80079f053548819822c3280040080062f5f3268807e080033746d2d480ce0801f4b00326081fe0803191001e74815c14bde4002e080263b004ad080203cdbb00070080083304f350804edba34400120818f1100027081ee026a1c00304db62400360800ed50216f8802e080004708001cf042235001808005112f0e8c80960803c0d0023d0800608011c50a206c81562c08c80008b78978002a878134006a0854a210000608006080296504a2748012080041b0a7f1080b408000e302caa8801a08a48090000d4818a082d94d000a80800cbd5388005408000df08001a3059f41015808dd300094081c06f0009d880440862a000f60df4a40028080055d10c02c815e21114800060a7684006c080074500b23c8024681b14005822e0cc005c08284110000ac80f6432f8800163b74bc00060802e0700135080360800fad013794802402cc94000c0801c45032e74803e080037300afe8837c,
  0x84d50004a0802f7501b6a4807e080018d080021d01a361001c080683f001b4880f6080264b000c548092be0c5802ce09ca8c004203859800ae080017b0ce72481ec3dfc5c0032c284e000a8080061f00c4f0800607d74c004e08011150db838803a35bfec00024d2670004e363cec0012081cdcb001730804293d48c006408c3ab500002481940803e4100477480d2060e68000a4a48ac00180350f400563b363800f40818ca1000e4080480832563000330807422e2c80274bcbe6001c41d1b6800dc08000bf08006410162610012081b973000774801a08185f90000e8804008001011018088038080009508001df135a59003c08002bd011560801c17104800c0cf25c800b03425d800a008024cb00c46881bc08016a9002c7080b006fb30008a08008532992b480542b5a4c007878e1f40006080103d049ac8801604b654000c0989640026,
  0x6da61000240855180054080072701908081bc08004d502812880140800fa300d8a08012098f1130000148066080020b08007eb009df1001c3919f800f012f31800540802b4f009cf080180837000038088d3b3000110807e0800f5b004de481de080095911a2588006080187f239c1c807e0800dd374adb082640807d3b00d12880f25e55b400600826ee70000dc809608001c9869638802823692800860805a0d00fbb4809408054a900708c803c01e48c006e0800aab71f5a08070081e43100048082944df98800260802a9d057e74806c0808c1700cb84800a080060d52c920800c08000d308001bb10a77900380802a5506537880460493d400ce080760f0004d0801e07973c003a2ddbc002e465db48020408030fb03a9908072019e2c00520c9ac8005a37de8c00240800097023fdc80b6080004308000ef1f480100061bb9d400160223f8003c08005e7005cd0805a0800ed116adb480480805c4d016c14804e,
  0xfc2a0000208228950006f4805e19c6e00030469f8000060a93ec007e08056ff0190988006bf7a5c001805a5f4007201dd18000c08001372a1d4080b408006850053e8809008036f7004e1880ea074eec004234e7e0004208012792c7e64800c0802ac5000d74806c2e197c00a80800611016b24807e08013430bb0e08006080fbf300021c803225c51000906107f000580fb0a00084470a78004e080102100c9e480506f61f4000c035cfc00361ad968000a08004550c6e34803e56c6380070080094f8b2bb882a00800577004ba8815e021c7400107a83d400368b6020015208001fd37179481980819097000e24800a0803df3001f6880200807e730037888028080002508007bb0946f90044051fe0004e25e79c01e005141c014408006bb025eac80120800fa11090288004080201100f1b0801a3558a4000a031038006c,
  0x801709015c00804808001a3138f30817c082652b000a78800c08000a307a1e0804239c1e4050428ced400ba18a3600004080018d661b1880301c603800120801a7b00cfcc801808017e10994a480120fe8800030080033700cae080600800a6300f420800e530f4400060807ced0065788058041b080024080000b39aa40c14c027088005a08001cd23e2048036c794d801a2080737f003d14801e080245f11e9f880260819d8700008c801e376b80002a083f1f7000554803c080422f000544801c0813153000294802003be6c003a0800bcf0b8128805a093e1a900003c80f8019edc046e0802cff002db8801e02af74000a0a1e6800300802975091fc88036282ffc0024080105101a3c4802c0818e330000a4802e080033d070ad080722f8bb40008080138b04995482580800c2f1df224827c0800955472f1c8064080493700e09480483f069c000e3f3ca000360800a93005344800a,
  0x21294001402152400340802a5502d4a4803c08002ab33663c800808002bd03625c803425e2dc000e080fdb7000260802408006b968c308802466afd00004246948004408006a3006740800623126c000c02ee640084080013708001f702ea3d002a5ec3400022080059f39657c802a05c6e8005c021650002a09f154007e080030103476080183b6990000a4d2b5400500289f4006052af6c000409d8540074080026b02411c824c080dfb5000374822808b22950000148424080035f00de6c805a0809985000528803e54922c004e3ee310003a08003a908793c801e0800b510188a080362a747c002a0804f850012608036080118d0440f4801a100003d0c6400802245f0e4008660b6f00066080032b08003d100d485000a6cf7b0002c041188007e0816ae30022fc80220811bfd0001c8801e14040c00200800c2579776480be080014b016bc08120,
  0x226ae8003eb966e40046080018d4e0c0080cc08009070bf628802c0801e2b0020b0801e08000c11293f4801e0f8ee800400803ec5000eb8803c0800665030ba0803c08005650041b8808c035b300030020b7000540802b8d0008688054080210d00202080dc081fe490009a881740800035080013dd668c10014080f961001108803408005a70077d0809e080139f0280dc808408006d9184de4803a10231800025e0c6c001615ad2801b80800f5b04c55883fc06ea20027c080092b3c1928800c0800e8f0010d0801c32d5e80030080044f159b588014c2ac500036081147f00223c80061dc0080004036810009c97cf0800141074700010080101f008cd0801408009ef0036b8801008018370010688054075a2000260800251017474804803aef400040811167002e14801e080016f03a80080540800dab00eef8810208283370000b484ec080015b48ee148096080247d04a79083d201c4c40018,
  0x9caa6000b808377570005d080483fba60003e08065e300092c802802c37c0026080109d001b58817e0b940c007a15558803120256fc000a080017b03eb20803c08025f905269880120800b8d007614802a642990009608113ef001dc480480800455039c84801a08001d321e0c08016080025f01bd1480120800067080015104e811005008005652a1a908006096fa4002e080356f04daa8804408a56001503c634004f2080c2a70017fc80ae038c80001c08001eb01e228800c08035e70395708012080279502cbec80063bac000024099a380024080089f276ff0800e0c5986b00000480040802443001b0c808c0800bc3001994809a0808d7900030080aa080229f015fec8186082c38300056080b408003f1178c88801c020d000012446d24000cc35f64003c0802cef066d148054072c2400780800f4700492c8050085a0310000f4813c0802fc300c06c838608005810093b080ac081aaf7001ed88018,
  0x897f910000588094080050b00366080780b80b000fc080544900055880aa402a1c005a08009430a18f080b4080169312f898803008d438100002883ea0537ac00063e7a7800460800af100f684801e0802f05010ec0802a0800347022ac4801e0800119014cd0814035e2b0010208051a701349c80f60803a87011740801cbe67b8009645366c000608070e5000c90803c080732b003ac8803208085eb00244c80400800c7318b28c81820800d8d1cf450801608000c1064974805aace450002a031854003c01a4840030080205f0033cc80c2048220003c0804e3501905883b408058bd000700830008000c714ff00811a0800e170beebc80343b085c004208002bd080035b0286e1003c080014b2eee88802a08032b700561c8012080023903831080188d68400006080006507f5e4800208031ff00319080840a1b6cb000008800a0804f8100036c80a80800985003dd4800c75c4ec00440bafd4003c2f2b7c0066,
  0x8027a7000b1083b06120d00078cac30000240803a67014f488028a191d800080818eb7000838805808069d300043880361e363c0036080083f25f650801a5de80c00180801ec501d6cc800c1388b40036207598007e0801f5100530c802a0800e712e63a8804848bd280022085f2c00200800e8f026cb4803ab9bad00024081a5e70004f880380801b910126888048080e3ff001dc8802a0808951000bd4801c0451ec0066080062f00efd080263ccc7c002e036708002c0929f91000010802808001a325e7e0823c080011b0800581015579012a0800e5901c26c81165ce3d800c0080a2af00704882860b453402b40e21e4000401c254001e08000712108d0801208002f500816c802a0801039007bd8801827c588001a0fb6d4005408136c90015d48072085228f000068803a08007db006dec8036080325d007128806808085e1005858805a04f10c00880e4dbc0026,
  0x486c0001e5923740012b1b9a0001a062ce4006008000a708002f50206fd02a00801b470bb29482fabea88800040801e0701ec90802408214d3000f48800e0800161046d44802402be7c002e5e378800a208004cf05262c804e540768002c08001f7020a508022081bded0000e4803e0c7d3000b408b3a801cc08030e500be50800c45e4d8001a0bad94001e051758000c081799b000190802a08005091236d4805868d6fc02f62eeee000c408120370000d8803c08103450008a0801a08106bd0000dc802a1fe328009401f3b0023c08000df2321f8800a080b33f006264808454885c006e080023300dd8080be07926c001a0bd290004808004fd03e1408006080395b011cfc802a0c026000581adc300048080134f07aee080020d1584001c0c941401760840447000268804c76d2200104080463d016a0880ca080013904bc0c82fa,
  0x8136790013b482741fcefc02c60ca4d8000608008e900ac84802201e8b8000202b634009a080001108001e734c98140140ae280b000008801608631ed0001a48044041e1c00105c658c001e03760800440803659081d4080101cc3e0001a07954c013246c8c8015c0f6b50004c0802b99000858802608048e500514c807006cef4000e0857f4f0002508010080009d08002c51191f10080d1f750003a187a04023a4faf88006608073c9000e3481a0080110b0086a4817202f02801b00807907010068809655c47c0002024b4800421ca27c003c080780700b4d4800c08015c105196480580657b400680800b8d13219c800608002330a3fd880280806d7b01de688074c07e50005a0809ba70001ac801215df58013e091285b000014807601f5f000f6080064901014c80500867819000124804604258802220802263081aec802034da34003a,
  0x802851001454802e431d600158080061f0046d080a00800821d360b083a47c1068008a0801f9701418c809c2cc41c007c624f54002008302f90002a4806008004a3019eec80f0080763f0006f480a2138ec0002e892adc000c0478ec000c0803e57054b7c800608007c3017298801408001990fc6808040080015d00c60080600800053423b4080063c8b5c002c080092300412c8046080955700099080140f51c8004c0800c890132f0809606b16c01aa029c70010210bbc400fec6a7b004d804d9a000480800e9b020370801e09827b300000c806815488c00400801a35042dd48002080314b0005c080240800a7b003c28800a0fd05c006673abf8003808006df00f068805253b16400140800377b205ac80a2080121d140df88024224410000c040d08001602c994000208023ef0032f8809002409800ca647bd40276026ef80176,
  0xb14f8001e0805e73000abc80380278240012080cf6d005df8800a0807c1b00027c803c08012df0447fc8030080062f0440ac801e0800101019d708026107b6400101b165c0036085c98000208013ff001e8c805239ce100260107b1002e8080022311a8c080b80801625036870800e08004c710047480160805d79000dc8809608004bd048b0480302bafc400200514e4001c08002c5006a14802a0802abb020250801808001eb156d80804808004433b3a30805c0804f07000a1880241f1ed0005208000471775dc802c080623b001ae480ba08001b101018081c2084347d00017c81200871dc0022025818001e081aff50002f4808a08b8f67000078801e3e42ac0002080020921e518800a080102b027e94803e08031390005a880760277d40008a014dc002a03bfc8003408000f108006cd011e21004208eb84001e080074f1c0f20803008000e3010c80805a109fd401c85b75ec0080,
  0x80baa10008d4803c0c551c00340383f4000608000b308003b3021df900324a863c002e026988002c0cf4f0009a128a6c012005229c00aa100002f2a41f8800409438002e408d91dd00003880e215a89c000897dbc4000607dd3800280800097106de880500854da9000358809014d32800280801c190014e8800e080064716dc1480067333f000b808007db00972080d86115b0012e1c226c00d65f374800060b304c002c080e6ef004a14805408075b90023cc805e03a920005006fec000240208a800dc24b0400042080078d11c21481ee0800257217e2082da08bc81f00008480aa0858841000068800608008695cdf4c801c0800a57003e7c801e2617f80012080ae230006cc816a120b20009c337bb802dc0800b8d099bb0801611919c003052ff44000c081f373000084800217f498002808151b50001388018,
  0x25990001e08140c00342d6204002008cb9c00040650c4003679ca8802c602228c042c080051501048c80480800b291d242c80469ab91800e4919830001408031190005c8800a080067f22275c80080800b230ca31c8016080214f00dbd8800c0395400020082a0f700008080280800065080011b39eb510018080009780580080320802e3f0013848040080625f025a4c8014d8de7c0030c0c9ac003435cf9400620801e07005618800408002870092a0801e05e7dc003c11abf400720816bfb000198802c8ae890012408005f34de63880d808bb7800d49833f002ec0800517003b888008082ba770000f8803608279b500025c80ee0803f370014a082520320c4003608018d7145e908056d96274000a0a4af000080800be10453408042313b8c00180811435004f7c80660800551175c40805ea9263c00382be4b40006080bd5f0087c8805a,
  0x81884100048c80067b3810003c08000650800089125779006c0801073320ee080a20802ecd0034bc801e08002f93cfd2080de0850ec001abc35300004d18f6800146e0200011834761000240800805004ae8803802f8e8007c1cc26000720803b0300bd0c8098081b36b00023c801e080d43b000110802208049ab005544803e11fe9000224b633c001e080163d014f10803004b510005601d4c4002ec64428010e0800b6561172481620800b290411a880cc0803ba7013d1085b21f0644008430f1d4005008022e10259b480128c4880001808004a321989080280801afb003f00801a106f94000c080240b00c55c80461ca7480014082aa9d000800800c080227f010f78809009ad68002a01d63c00a0080050903a3a4819e080004315dc98800e085f06b0000a4800a0800a2115f618808c080051700e77080420e59c401f0646a7c0054a0fa04001a,
  0x468c88006408058a90013e0801e080007f08000fb0f615d002401d394002a08011ef0c70c8806c0807d030004b0803e0802c230055c4804808d64f900007480b20800a4907f50082be0bcd2400240838afd0005dc85640b142c003008040f9009ec4802026ae44000a075e4000140801c9900084880ac0803901005c408020053600006c243508005801e168006202ee44009c08004b1007c64800608024b505a23080a2097408900002c8012085e1d5000028801c0800dc701d190802a08000ef06318c805c081ddd70007f4806a3dd9d000140212f800186e5dd80024044b70002e080229d00504c80bc01d5e4004608001b15bc230807a0801d2100115c80d008001190410948042080102b0253388068080188f000fb8804e82337c0084244b740030080a58500017c86484497f40066080021d07b638800c01e590004e08090c10033a4800a2770e0005c8bc8580016,
  0x95950004c0801567001c9880080800af30073d8807864f76800463372fc00020807187000e3880700c63a80014080243d0114208076128784006808198d30002b4807208001af2dce0082ca0806f7d00eedc8318451d4402a40800b8d0041648054081eac90005ac80440800ce500c0f480520824d690007e080125b78bc00020542a80006080343700a5dc803a080b07b000f188066030f840014080102b004a9c8030026fe40078072d04006404f74c003608007e1048f00800208012710015dc809a08171f50000d8809c0800ae7524850801a0977fc004e0800d2b00f040840207bb1401180801ca509b1e4801e01bdb00062266cfc000c0839f610001ac8022080d53100273082b209dc140092080546b018e68802e080076101ed5c800e02375000420800d8b276e9c8048080092f0a0b148096031ed0000604717c003c080eb3f0001ac803405d084000e,
  0x80035f08004c1004d81004e06347c001681a21800140800301080057700bdb1007604005c001e1de0f8008408003e530a3e0806c01b8580042080031d0711548012310b6000563fcd64007008005f301d13c8036080226700e3b8800e1056d40028080077307b594802011c6b400040810585000204803808019990106e4800a080040f1a0130800c080418001208017cb0676ec80da0895c0006a081f4210001bc805410ff74000c080074556555481161e80000016082521d0010a480900801d0900f1d480d8080058106cbc48036a3474801400812c6b0002c883521cf26c003c044c1c0036080611b0003f0803e0800623004ed480161509d8017c09f610b000010809434582800fe0800f47089eb4804608005bf047940800e2b54dc000c08150350005b4801e4a0470000c29ab68002e0822bd900024c80ba0800d55002d18806c2de6d0001e22704c0002,
  0x1d7a0001c0800083600288803e0748dc005e04023000ce0a26c4001c0800d4f750444810e03c18000a20c7b84006808068bd001ad4801608178250003c0800e0800833015ecc805a081911100061081a8080848b00e82081a002aaa0004e431aa4001e08004271b5d68807008000df0a0b78801408000bf2ff000807c043578000208013490015a4801e0800107115648818482f440002c065c380030436408004695cb4400260801319009c10803c05cd680090080062f00a91880ca05408400500806caf000e8480103414e4011a08000bf0227d0803c080075700aff8825e080005302ae1c8020080050903067481262752f0003608004075f1e6c8018080153d135dc48060123c9400340837e17000294800808d3c8700001c812c08000971283cc801608001a50c4428801208000434fb75c805608002650aac3881b60802e5b000634830c057d4c0006626ca8000c,
  0x5bfac00403de0cc006e13edd0003a0809c110003fc801430631c01e429ab4c002c080d4dd000704813c080002b08000e57133ad0134097ab40042080058f039890800a08008bd00b0c4806ebb4f20000a0836eb30004448036080357d000ba0806e04bb74005a01a7d000dc640db8009201df8c00ca083fa450001e0804e0c945c000608006a1043728800e19db34002e0802c23004980804a080014b3fdc1c802258b5b800ce08011690e7f7482805895fc00b6c38b60003a354c54000208002e300d04880460801c13003ad482122bde28021c08000a71174c0803a080556f0066b4802c57ea4c0024aba264001633540000300801d1b008d60803c0800aab006858803887b8b8009a0800209009744800608003df0229c880300529380030080076d12f9a8806808e70800b208030d7000b1c829a9ce670001a0801f750092fc801e,
  0x801fe701aa8080720803dab001f4c802438081c00360810680010b4574800140a0ca000280800cb901299080360814a470000fc80300801cb700d9bc800807530400660482d8000c080017f05af7080240820533000178801002485800320800c5b2edffc80361887c8002208010fd0167048006c8bf3800ec08a3d690000708028161b20000e0813f69000784801e031888001e082984000c0800655d02d84803c0800f5300100480541fed54008a0a1300080a024e8c00be2a32d000081ecc20000c138c380018083652f0000e880100800565035ef8803c0819883000780805a080139f09ecdc801804e054008c157cfc002208009050321c0800608008e10e9e2c80260800409080059f004e89008e0804d95003474804e029af0002008001cd01a4708006023e24005a3da81000e88743e0012e0800949001bac81b40803db5004d948008,
  0x80163d012020800a08030bf0276b480141825f400222c48a0009208001a3080024107939d00340bdda400120801b65001950800259346400fa0310f8000608000ef2a366c807eb79cf0001e08010b10158f481b2082a6530000d082b80801a3f0077e0801e671f5c004e0823be7000088807608180ef0016bc800c0800a6f3c51e4805a0805f9500aef080260803ee701cbc4802a080cbb90078708034c6e208027e4ada34014208002cf008058800608239e900021c80a808116770004bc800ea73e70006a080179b002934802001b29c00040800623c6cb3480382232ec001e0894891000028807204b4ac0036080026900cb688010080bd35000288804419805000100800281019a708018080013913908080440860817000028805808006cd01a32880240800bc305ca0080800823ccf00010081602061c000c6084f5770000cc835012497c0280032eec015608145cf001008802408005a78cd4e08050,
  0x8002574a088081d4080097108e4e880fc1e9f60000e01c81c0022032b800090080801d007920802008003a18d0260802e080ba0d007fbc801803a6bc000808008e90283e4800c055cac005a080092f9c76e88042047f2c002a0800599003e20800a0612cc00f8080a7950006a4804003c3b402c608006d90d3af0801808016eb0063a0807c0801c8b00baa8801a1735ac002e32df1800c89f6dd80198080217d001178812042a97800340801ad500153080486e592000aa0556ac003638bf60013208040db00073480c408011590f3b4c80120800c610232b0804a13e0f400162523f000180801b3102c7608018058d100074a4eb680028080f0010051a880482321e8001222652400680812515000eb481680c647c053208005cf2082c0802408223e70001f88006082008d00015c80e63605e0001e05980c00060800d0f023ca8803c,
  0xa12c400281dd87c0018080026b00ba2480d808005092d0f6c803208092c50114b0800c08020e3042dd880042c0e5000180820257000ba080180966f0004205046c012e0c9590000a080024b0068c480180801e8901d5a4800880df44000a139998008a08004b100f294800e07b8380006080532301c2dc8012080228501676880ae08005ad002d34802e080229d00a5908006988704003c0878f4d00006c80cc08021af001b3c82be0801147005a78836610485c003e50c0b000340817c5700094881040800c736f200081143913b8001c08003f10d9aa0803c0261a8000e08000250800053c8f20540480809cbf009b2c800a08353fb000048805a082865700006c806e2e5808004e075fdc006608170530004d080062f5d8c004023595c001208001a31c224080320834eb900013c8012061198003a08023290017c481f419100c0154080154900522c8320080385300253c81ba,
  0x469b7c0004080010f00d92c8012b40ac8002a080343701e624801e01d74800a2080006b08000b30b2bfd00080800e7100151c808e0801583032fe8800e077e3c00be0e442000a215a2fc000eb7ef00008806a3b0002c0861bcb0000b880046a71f000320806ac1000e8c800608006a100376080600825a000160800eef0043a482589293940056080214900e2a88016386184054608092d5004ce080360807bc7000cb480320803f6500365081083d3dc0007202680c001c02c04c00081d677c00060800cb5014b5880420303a4001e08018c70c4a6880041775400038080605f000b9080940800f3114f62880060804e0b0117cc80cc080043f01d58c80380800b237683348004cbaaa40048080b9f9005604802a4c4f88008a58a8a4006e08005090204688136bbacc40018128f94002c0803f9100106483300801915000b14827c08001c908001cd00f1f501d4,
  0x805713004eb480201427bc0004302214000ec43e58000a080364d000b94804e1bebf8000c3531f0009801ef400042080074f004d44800a03dab8003008005d106caf8805408002770064e080c80801b3706ea708286d57d9403b608033d300099880700bae280002080a89700056c800c080285b00076480960800d85002b108082019efc003c02e83c00740800617080069d002abd00b208001cd085068803e08002b357243480040694bc0044080863f001d6c808206e928001e08003f5187fbc80b4087772f000024800c2250cc005602995000ae249e0c00c6094bb8003a08005c9b2a7b480180837d8100015c803c0800c83017cf48030359a3c0006080149f07b9c0803e1cd57c003a0ac8900818080062b23d7a0802a5205340058080011b2c34cc801208000c506aed8802c080184d1c4ce08010080038f00ba00801e08719b900006c8042060840000e,
  0x83f9c70001d481b8080121f003e848016080064d0164408008081d4e90002b0806a08000957185fc8062727b9800120802ec309d8dc804608000e308001df0145c9004e2e55ac01bc154df401640800c31005cec80160800ae7002ee08008080025f701d5080100802f450009f0804408018f50099c8811a01f94c02a40811f05000ce481680800d553ec6dc80aa08064c10076488108024d2800180abc680004333e4000261ff50400b808000c1012ce48014266e3c006005853400400800883001e0c8008061244014a08002bd00e96880664f256c004c06093c005009e32c00342a5f4c001e1c2e70009608020e3023e8c802a0800a970d8cf080c20800ffb003bfc846c08fea1100003c822408002ab008374806a08025d90087488012080005302fa9c81d6074c3800101c63c8000c05c67000440a8238002408031430293008018673390005e01ad0c003c,
  0x80029501a84480966baee8006c0800175034ad080185abc400050080007f6f4ea080be0800313005d5480f608020650a237885ee0820bc01b0080008bc6ae6c80020858337000068802a0800727011e6c8040080078b414a5c802c080201d00082c800cd1a97c001208001990efcb08084080121d0106d8801808007550a95588018085fd8000c080158f0a19308018081d8af001120801808023dd007b108016080ff1d002eec8062c1114000340d0788003209f184001e269d98001c0800eed05a60080140356780006080080f13b044801802921c0010347e74001e084573d0002408042081112b00318c8044aae694008a0803b71000fa08022082b0010004a48036022b30004a0c78d4026a08053fb0004d881720bc4e4015e08000b301b968814e0800425007e6c802c08041770084f480220815faf000b7080089570e00102adba54002a080020b1b2308803a636594003c,
  0x91f8001220228d401d2080009703eb3884882b4a8800c408000fb088800805a68904c00ba0e8f08000e080026b02857c804e08025ab0b58a0801c080074f009df8800e0704e4007e222d100054021d48000a15d7940042080451100e3d080021360e400160803dc9000660800604b0b4004a0800b5d007ac080600807d8f00f5008108093a61100001080280800335019ce0807e0801c3d00648c80a8080181d0df074807808344c300006c801417b51400240804ffd00d8148042770150001808000e501e1c083600800133236d808426029504009a08003df060600801808003f508799080a40810c69000128801c53ee90007a08020fb000a1c804229b1d8000c0801391224840807008002c5013320801408039dd012d48800608716e90000348052082df1d00043880300bb758002a080023b04e00c8044092ecc00d208059e9001228802e100011b0615b4804401dbfc0028,
  0x80169f011f1c80140feca4000436993c002606b36800166078fc005a0808551000b88803c08007b57b3840805608027a701e35c80b808002e700804c80aa0801a7b057310818a09b82ab00000c800e080071f0591e08010069480003208001df03227c81420630d802c00803b210004e881f2a3c88c002e0801b83010e18806077e428004203a41c009008015050520d48068757924004c68b8b4003c46539c001204d37000140886b800581ce468004e57585c000ea9972002be049dfc00040800cbb015b34800204e598009adbb934001a4187500052080083f0036cc8062080cd93005cf880660800599003ab4805a02994800640726c0002a043fec0054aed46400060800aab05ddc8801408041350143b0802e08010f100468c805a565e0000300813cb5000120801a0804ec10004e4803a1ee8c8003c,
  0x2ae1580022082091b00131480e408008a5001b0c80062c5f80006608005d512294c800c0800a212235fc8012200000308001615d3109000c08017e11e3360806e08004ff82ae6c80700f8bd400ec0801b0500611c80fa08009850039a88294019f50031408b476f000098806a0800e17044de4812c0801bf700fa748074081110b002abc800c080089fb9dd3c801e0574a0000608007b50bb0cc80e83fc8ac003007620c000e08013d5339bc880100800b5d4d7888805012e16800180808777000dd8808208003590800527006ec5002008004250096d4804202143000340802ea5022338818823a1480004080028708003cb012031007801dee0003808020b1006730801858f30000460800b1508ffc4808cb0849c01c201ad9803a808065e30006c88004080474d03af80800cae3eb80008066ba80006c5a5ec001001c14c00620803865000fe88064080096b0c2fa080423653dc006c0800bfb0040148198,
  0x800ae51f481c85e809e99c00ae0809c970020688042080654d0016b48012c28930002808017330954608006081cb230006fc806802656c00580801e1300ff3c8030094578d00000c804808003e515ae3c802c3ab65c011408108ad00044c803c080881f007bac804844f51c001022310400d2081008d000858800c9f42000054dac9e8004e5988e400480b02440056080090501a180803404eeb8006208006c5007904801c5a642c01a63d6df005ac936e380042754424000608017950d20f88036086ecc002208046270031f88012080a2d7007a94805a184f200012d6ff8c000c0800191080032b010195000c0810051000e7c8006080019901ad00802a08002570086c4801e0800ae500b8b0803008006d91ee8b0802a0800425003da4804408008e903a2c4806a08099cb008a60807e080a0f10007bc801e0800d2b0e0448806e08000c701e794804006d4dc001206a9680008,
  0x81d6f30000d8805403c7b00018080003d0be7a0819a022654006a0278e8001a0800b112e9a2c804c080c3bf0010a4802adaa3a80050081097f004cd88048092d280042080158f0060a4801e8b0628001e080029308003b300b1bd00120800c89037bf880400386b801400aea249000008824608004c108006f100519500883dea1401c208002390070f88018351438002408006fd00b4f0819a0800a990023b4803008003fb0071ec800c080008b3230d480220800cbb43596080240800295294f78801e0800377040f7482ca08000a7080017f01aaa900c6080003b0474548032d18f48002a0bbbdc005a08007514505f08018081bd7b0000e0806416bac80024b1dcb00006c91f440036042fa8018c0a44c0003003096000143aade800040870f7f000030802606db8c002808001e72f5ddc8026080111501757880480f6478003c622dc00018034e10002408006a30ccc6880a2,
  0x800c610046808012080732b01208480540801ebb00582c806209ed871000010801e08048a1005e3c802a908860000a0800517080069d002e45002c0802141001dd48066019f78003409bac000c8080a8c7001df080c408059d1005ec8802408032290191a080440815f3d001f5884f204eb840354080bdd1001c8480282840c4001e08004690a62c0801808001e700a3508006575ae4003008009f71ca58c801801ce84016402198c00ac0868bc000806146c0016080043f0133f8806c08015b5090b40804a9d2194004e0815841000cd08082080affd003ad480126d6788004a0800a75149cfc8046080025f769758806c02d4b0004a0805e75000bbc80400932d7500000c80860cb71002dc15111803a0019ff8001aa484fc0028d8003c000c0800f7f2b9c74801e080065b00438080c60800089444aa48002080152503fbb0800a7ec3cc00200800a9f021cc4801612f450003c,
  0x1cac0001e08007c9064d84814ac980b000165cf0ac001a01fc90006429c2f80126080150b16ebdc8098080a55b0034cc836c340d1403481845ac0172080156b007800804e64fb0c0006c4e3180036080102b20f0dc800e08000e5060a3080482db8c0004c080006b080030104cba90086023eb4004c080045500f654800e0800c0702a448801c08012df01e210801a0800fe9002a2c80360802225000a10801e6266d401963a73b8000c080009704be10800c080ad45000678800202dd9400420802acd0018b080340802653029088802077c4e8072408001af024000806c08006cd00f6188048080120d189cd880a203174c001408a23bb000074800a08024cb0128e88054027e10007208039eb002124800201f618002408000b503c8c0801e9df544003c72bf3c0036082dc730000e0800a5b914c0008081c001000a848016ca29f000380a5aa00070,
  0x8024b5017604807a1c781800605064c8004608000f10b46cc80025cbb6800a61610dc022a081a50f0003288094047c7000c608155f300015c80244da8f400120800a6127928880841a63100074080003d080008b05f75900549dd4a0001201a9cc00600ae16c0022080577d0328f8802401dbb00002165134000c7533bc0028080e7400202b8f1c00060754b801a84dfec8069608004c700ca44800c0800d0f8f70cc8110052b140054080795d0002a48040080445902b1648026c6a7f00018cbabe0004c081da8f000078804a104a2c00120801b9d04acb080dc080bb9d0002b8801204491c000808002e3013e648036b77bc80010080040f06640880063bc0ac00500895755000094802453e51c003a08000a70258308002193f84000c16d224004c3b2c4400140801bf700a10c801e0802519001a38800c,
  0x3ed1800445b74d0003c0826887000398801c10b9c0000e09439d100003480be0810363000eb880b001ec28010608002930116ac8018ad2c2c00ba45c108015e13b1cc0004080835100045c85f40637d4001808000c50800265026545004408012d10bb7248046085462b000078806808093b3000298804605747400145f8a2c007e08017ff00f5c8808408005b351cbe0801606917400060800bdd001c98801808030c7001938800630c3fc00084702b400282f1c8400021186b8001e2a70c4005407d024001008095b700486c801208005950061e0805a0800b6500b3948048080060d00a26c800e078a40001e0800283087a9c803a0800943001f5080bc08630f50000c88090080be150004288216096762900002c81ce08000df0aba90801c033d68001a0c9614001c080025fd4fb8c80840800989003a8c80c803df2403940800653815b8c803608043b50080a08012,
  0xbd97f8003808004e100a558807e16d564032e052ec00074080006b0800115034f590054b433b0002e0800d4f0b2ee481404de5a400a808005b311d74c82e608022db0007f8800e0844a650000d4804c08075bb01910480720c2d60001808bf5b7000030801808000b508000d3142d41005607354400040801e71000aec808a050d48004e138f540014085d7930000448096080015b0800199032eb90054090b9a1000020809c08012df0308c8801e0a339c00520d720800120788c4002c611b64002a080022d080026b0751890006080009709e764800c54b46400640801d35047a3c81025ae8f801f8080011b00e6b8804e085c0630000cc84e004f0ec021208000895b79f880120800bcf00473c805e080044f08008bf003949000207724c003c0802c23057c1c802220a5e8003e08008f900f7e4803408015c1006b7c80129a92f0000c05d648001408155b10000d0802a0808f1500077c8030082f15b0004fc8082,
  0xa1624001626c7a800bc03b5f0001608002e35e9ee4802a867690001a885b84003407f38c000c06eb44006c080a3e700882c80120803d970109e080960bfe44001e080179500bbc880187db2a8001e6489cc00261f5680003a100006d101fc4800c080088389a33c801808003710053648024080337f013614803c08034bb01ca3480620850ef700004081c802c2d00498162880004008000170800125472801006c0800083080011b038209004e100fa40126080006b08000f103e7c101b808002930057b0800408006659784688024080016100b280809208006df8aebac80040806e7700b31c800eda2f88001e07e3340016080015108005b300b311002608bd059000074802e080a80b004de880600800fb3047ec880aa0800c9500e3e4803c1196e4001c082d3eb00009c80a20800049080007f0699610044080327b0138e8801e65e78c002208022b7024b8880c69eee54004e716af0000c080103913a08880a8,
  0x800fef00153480280800dab01149c800c0801d1b001dc480023a40680082080017b00df2c801a0800c0b1567d0802e080092b06ab0c806c08000fb34445480020837df5000278804e080096b014194804c2c249400a208001392bf9808008027710002e080bac1004c8c80560891643000028803a08c1d0b00005486c60983e800b40800c3117b20080b6086f5400120bd070017a525634002a309ab80048079828000a0aa01c001408072cb0007348036082f21300013080180809cbb00044080100808ca70002a080600804c330134a0804426b65800124be81c0046080007f51745880260802f810530ec805435abb40016836dd8000608008a500452480840804b590081cc81040800fd300884c8340467afc02d8028c3c000a0677e8000c1f9c50005608085e1005474819e0801d75001d78810e649abc001808cc00700002c803639c6b0001008a05a9000030806e,
  0x800dcd0069fc80360800d4f00f3a88068080080f001eb880600801597000ae880180228e800ee0801723054a74801e91bbd000121effe40084040ac4001404112c0016080788500327080740801949000ff8801808000d3047fd8802e2a2d9c000e078b20000a3925bc007408013f904c804803609ef0c100000881000800c6d0464b881ee020744024c5423ec0348080386f0281cc81cc05baf400080802fed0005d480065fe580000a0801a7b01cc5c803808017b3148174800a080087100ff78801e0f14dc00360c4bc000080814be700095080d010c110002a08003cb058ecc806608372250001b08012536304008003fc640012080c6a90009088036135ebc0012080095f0d8ab8804602603400360d2720001e08063410005ac8026987838025e08b96890000948664088425300009c803209b4c63000010800a15369c001208016f90014b88092,
  0x6db14000c0cf4ac002421a7540016080064d334488801e0800977005a3c85ca322ab80038063428001008005f3058b78806208610270000c4801e05e1d8001e080016715de2c804c08451610002ac802a15f27000500804f75004ab0802868eb600008062030006a080735b00168c803603387000a20b214c02ba0800f67055f188034b797b00026047dd400f64034480010087d549000078801408002b301b710802208543830000e48038095ee8100001480a22a00c8008e08001c9162c248014080247d0a3abc80a608000f1010f6880260800af12971cc802a3f446800b209b8aa100000c81940801c8d0037e48084403604000457332400fc1d6a3c00503eb4440406080044f00a75880b40801079003de08030055bc00054080026908bab8803052cf380068a60f58003620b06400644f1034004a0e4b200016,
  0xdad30005c08017090104c880d609bb07100000c802c0805bc9000eb480220801e2b0066f0806c080023908005110109c905b2080009508002411c7635021608001190103c8804e0801e0b001464800c03a20c0014080035f00862c801e0800c11001d908042080035901460c801803df6c002a835318006c08f11c300001080a208004fd0a2c1c8076044040001a8781f400160664e000020800bcf0032a4806495fd54006206a4f0002a01b39400606c04f4002a6c7078003c0800e570034d080640801471000ca8807817c6b8000c1a4720000c09006ff00004880741109e000968d7dcc017208812e90000f082a2080819b014bfc825c082063b00009c800c0800a6701be7c80080804b1301819c80400800f5b256dc4802408001850800259011a85002c2e468c001e08002cf58e7908052029de4009e080bf8700187080acb454a800aa08002416b5f4c806408000d302cf9480e40802bbd092e748008,
  0x80685900b564832408021dd0011ec80e20800a9f005808801e0804f81003abc800612ae600026bcdb0c005808415e50000b480320eccc0000a08000b50a7cc4802a024858003008009fdaee1d8803c08000fb04fb00800e03092c0082ce50200026141994005208091f900baf0802ca00958006607fd8c000408013670618e481f41bf94c00ea08197690003288276080141b1931b48246080017f1065d081da080f0f7002dbc804008093110011348060080328d000a448006cc08d0000e118264006a08033c103c1e080481f8870001405b5280058080c280020085c5cd0000888006081a945000394806008001e7d83d0c80401d9d84001e08002ef03c330803e02687c001c080094d00216c803c081d61d000414802408de9eb00006c804a082d38004608001f708002bd00771d0042082241d000108806c080004308000bf214981003808022db00af308052091e24000c0832d5f0002648042,
  0x29fc1c002617cd70001c0812b11001038801e0801e3d048084801401bbec0016080205f06c228800208001bb842314803c080026b081cc4806c14cd1400120b3f500118080c1e100390082ea080055108006df00369500060801db3014d208078080e339000230801c0802b97042e58800eb812cc002808168d9000684801212c348001e08006b903b22c80080808fb3000274806480856c01b808150a30000d481620841fbd000160830a084b340026080c6dd0047c080840ade58001c0ca980006e08007510e3c54802286c2e000080642d0001e080094300206c80e4080fad90044ec800408000f108002d70518f5003003b844000c0800d690077ac80620957a8300002882640802309013940800c01e6580076081d49b00023480080f943400120c79280010080008301ba688030033af8003008084410008e8808a08003731d8af4801a08003b30045e080e208000c1080010d0b2b9d0242083e4970004b880d2,
  0x4cf29800160801c1305025c800601afa00056081e9f50000d480300802b3d00074c8010087363700005480060810895000b8880420891d9b00003c802a0808da70029108050037b700046142b6c01be8d44c802c2bdc12c001e2419980014080006108001cd026f8100185e1830000a12a3d4002a08001a300e178862c08008cb03da90801c5aedd8001880629800021764040004c323f4000215fba800780866c710000c8800c08005cb002d70801c049cc8002c082a497000580801e3a252c000a1479f0008608026dd00bd64800608011a501e0588064080264b001890807208007090f9edc801804a274001e080051b02a600803c040a2800a2080006d08001a3268945002408477f100021c8032429028014808009f701b948828a08006f70132c480f42ef65c03fe09d6f6f000010800a5b12a4003208bbe800580800751052308805a0248f4003c,
  0x803577006ca080060736e400240807e6b00046480400805815009ef4802a0824a19000258804a025f04005406e6440048095023b000014807848aabc0058118d6400240837c390001d4802c08008f500916c809a0802417006fa8833c06270000f20808ce300352480c401ddcc0014aee83c001008008e9d6f0a48008080011b047fec81720644b8005c08042e3044360804602bbb400120803d8500123080020ca9b40058080022d02f4e4801a080139f0018b880487eff6800128d59a400ba20a0200288080007f08000890215510106082f045000084801808010871b31ec805a080092b05646080780ea69002d208156f10031c4810208002cf00ee1880e8080e98f0044e880200322e8002892b938002408055e7000ea08006081164500432c803208f6f0001c26b3c800c60802345003444800e0801ebb144a30809a08011a10054cc805c03ea940126081d1fd0000e88060,
  0x809af700030c801e0ead800054420738003659eca40024bc52cc00380cf1fc00c0080017502275c80fc79dabc029e080006da54800819a08321c50000a480f007e17c0064080286700e1e48012080016f00ae0080f205248c018a100009552b1c880540c816000602888a000200800eb75978608022080199300ea54801801c8b40038080089b00eabc807e08007db00c580800a050dfc001230229800180821e59000108802a447cfc00260b007800462bb5f40104080041908009f500391500888a1a640020d2e3bc003c0800dfd03be34801213488800548c8d50003c08057e500867882ec08002330609008110077de0000a08190610010ec800c08001af017c1c80186893ac00a208021f5043440810e30bc7c02e2080001d102120803e080048103799c803409d707100000c80f608054490017d080fe080158305de2c8048082c31b0006ac8012,
  0x80004f085080803608011c5001e84803c01b354000214d118005a080599f0009dc804c080010d08005e7013e0d001e0800d0100a230805008018d102111080360800d3f14a634804608005033853c8801e083143b0009548018042444003e08007c343cb50805a1a570c06120809469001e38802208012b50d01648036080010108001331daac9002acfe2ec009048dcd400180800745004bcc8012080079d0092408014080037112f6388034080b9150001b080d8080016108005c900a20100320ae92c002e0501c0007808060f50048908008080787900254080480800511081cd080184eec8000c4113a1800141098d000900800737bcc5308004b65fc8007408015d7022ac0862408265990000c880c03c53f802d018a1a80012080003b279f34801685b438008a080038b5e1e748036052f98001e0fd07400322219f800b808003d1004b18800e595a8400a00803f0d001434801a02a1780016,
  0xc1ae6c006c080010f01f5bc805e080b107002a488060024528021e083346300060483f408001f308002cf018d8d00420800a1f0039c081bc7ed2780014080705700056081360f1944001408011ab001c24801e08021e9007750800602393c000c080028700d8a480041b657c0026080397d013e88800c08003a900e8c0801e0802afb000bd48082080001f15fa80803c03caf8003cdd60700114080073701597881703248c80006223fdc000a145ba8003c080e4530001b0807e6fa6bc003e0a50e8002a08046b1001e4480120800d6900e300800c080749b0028e8804203b3e4000a0800517265c508066080077300a3ec8012081459d000d2080ae080546b036c84800e45e7e803d8080051b1a78f8836c0802351061e20812c080486b01f0d8805a07516400400806dc10002c480666beb78004203f9e4000e2fbbe8004008086b30035b8802a0d6fec004ed0c5d8003c,
  0x1b7a340018080588d018d2c80440801b4108b754801e081c50b0011088012080043f09b83c80240b3cd4006408074b10002dc80781f428c0090080300d01e1ec84a6cd80f800040800c737801b0800c0800371006618809c42db00001e54e46c003c11b05c000e082ec31000130805a080637700a39c8012025408003aaa78640050080068500664480460800ddb18e0e8800c123a20005c080183b026518803c0804d950004f080720803c0d03452c80460d050000060e5eb400180800269012e34800207864000280803ae1000690816a08041f3009184822808049450006c483fc02264c00dcacd46c007e0804e850005a0805a08018b9050ba480c0b6ccdc001402fdd4000a08052c702bad08042ae2484004a08021d70386488010082a4c1000c18801a08004633149fc80240822549000b2c805e08000890552c08012029bec00f2079a380012084f07f000044806c,
  0x801147143f4c806e080069d00cf98804c08001cf0800443009151005a08009a901b42c80de083e71300042080200800655003e2080f008e700014a083f2a10000448064080015d1b6864801abd2630004008003cb0c519080cc080072700b9e880c805d758000a07782c00240464340012027cd8000899d4c8003a081362700011480420814dbf000240803c04dcb8006802201801f009c3279000018812c17c3400114168ac801040800cf7008e308004080062f00667880300802fdd018e88805a3eb74c000c0803c8500231c804a0e444800720801d710008748066080a9df004a788078042f980006080051780a584804804d75c00ac09b3ca900000c812208054f700049082f20807771001e5480560800305012e60801208797c30000948066bd3dd0001808137050020c08004509e380006080becf00810c80b41f289400200827df900008c80de081be350000b8833c08002417f8cd0803a,
  0x8370df00006c803208e108000c08431810003508058648000000c08008ad0c3468808a229f44002403612c000c6d059c000e08000df0800851016ee9009408102f50002708032080b85500018480f608015250891a081e60801b6b000b9c804644e7e800120801cc900ce64801416e3dc002a044788001c080013d04b6f0808c2dfcc800a00862f630001c8808008000ef011b48807c0837165000060807e082b6fd00030c802a080a72300021080480c97800042033234003c565b6c00440c20d8100000480a2080010701fa18807661d40c013a080017f03465881f00800c8949ad788222080235900647480080807f15000b6c804215dd60002a44da54001c36e34c008404a4840050080010d02d44c8186080026b4e5b60805e69770400c8080045500e67480180c6ddc004815ab1c00b408017a501b74c800a26ee18006e02173c000a080067f4e60d88072,
  0x80058108005cb0065ad00ae7fabf800120802eeb00d8cc8002080aa83008090804208009e3004964802acd8908000a0d9a1c00201e7ab400b40821073000f4c8078086dced00014c8096080183703f260819808038710005f081ba0800c31004be48006152310002ad92f9c001e0800c41002b20800808000710559d080880cec4001b60800053080005903243d01fa0802717003fa0806008000c117f4e080d00801993001200802008943cd000040816601d9640026b8b208000409b9a000120803d9101cfa4800c080df670003b48090080010f077004800c08339470001a4803e080051508008bd0039710030a56c7000543fc05800540800337746f00808204ac9400ce08038ff009260804c0515b8002c03233000061db6cc00820806bef01176080b6522544015c08070c300d91c80ee1f82a0016a04577c026e080ac6100063081529158fc001c0800eef1035e4804a08005db0ef140800a,
  0x8013f92592f8800a30adac00621199b0002a0800137010ae480120800985003658803c080040f004120800c6e25380010474bb8005a08180530007bc800208b6fe700007080760844bcd00012c800c0680f40006080015d080018d0b20e1004a01c16c000a1b8148006608031b1007d0481b818abd401c0280374002608001a30bac70800410000e522edf88026899b240070080c0b5007014805662fcf0014e05c55c0150080017f1ebcac800238aeb0006a080045d280df480f208009f500dc28801c08011c31e4aa0802a2c0c7c0036080004308003f508b9e100ec0e9408000c08000d3126b90801e48dfe4001e08004d506f8c88006137bfc0028080043f1584b480720807d39000b588146080352d000dc481741a37a40046cd1658005a080243d0007bc803c08000dfd591d481b6080b119008fa082300800577013840808862b5900056032cbc0004141f6c0054,
  0x20a140054081b1f300014c822808006410047cc80b8db49ec0018080010f00da7c807208005ab009018808008200c3000118802a089077f00001c801038711400183dc92c0182080008b0b5dc0804608123470013bc803201d8f000600803833001790809402d0d8005c0800ec300689080ee080069d00f1d481b0cbce1400120d5c30012e03565c002e080007f08002ef0ffbb9018e08240ad0003bc81506e91c4000408007450037ec8054ba5cc4007a08027370f27b880be08ef75b00005480a409c4ac002204dc70004e1a5914004e080a94300019880cc599fa0002001eee000127c6cdc004e0211600012083861100007c80b40803857000e4483a6078588000cafa8b0000608002cf0075e480d4080c0b3000f748028080006b02b614806008005fb5b18d4802ccacb4400ac080033d09eb44808add122802c608006fb9c4bac808a08030b90048f88090,
  0x800101230988800c12c7200002c0166c00240801f9900620c8034021204004e0803899000ff0819808007d382cfe081b8080e7cd001010823e0801327002de48008080030101e2bc801e08002a5005668801e08008271acc14812043120c0064b0ce5c002a080003b080015b0537f1004e030144007408053f30005d481c20801b3b05f60881cc080bfad0010b0800608c33fd00003c800841408c000a0800281005b808014080b9a1000e68801e0840ba30002148006065930005804a220001e080d9f1001ca4804e031e4803360287f4007e649c2001a60a102c0190083ce3500038480f008554b90001a4800208026050008b080460800ac1a5141c808c1e49c4000c08035ef04c36c80180201640018082b4950000ac80600837f25000044800a135ea000b610000253841f48082cc867000c0080026531a4f081aa22722c0006760f50000e0bf6cc012631dae800a2,
  0x80ff8f0003d480183a6f64003a08006490a629080d4080112701ee988102080c69100059c80160800a99080808803cb2ff80000e434bcc004c02384401c808006c502bc148122080059300de08810c0808bdb0007208042085299100006c804a080041901faa881ae0810fa3003d74810e08016af006ff0802a0bac84012e1bd22000a8060950006c2512b80022352ecc0002297fd0004c04f4e800cc056a0000e613375400600801b8307dce4821a0811b550033c0802a0806ae100e13c808408002410778d4801a080061f0060b0805233bf1c000836dd6c002842abfc001408087a10029ec809a080045d00b49080d40cbc98011e08012b5002e2c813a92c578001c0800337012e4080740802cb700dcb8802217fa24002008029e900a24c80180f673c00a008001c90117fc816a08000b51602b080c61eb684024a08013ed00c7508050085065d0002f0804c,
  0x789a24001207e908009c0f446000941d5cf80006081e859000a748002080890b000fc8808408aaa00030100001f080004f14aa0100166dd574000801e01400521d292000080802fdd001bd08064110238002c0802a83000df0801215e8240066080320900110080c608005f3004a8480a62e95d804380804a6b00e418823408076f1000450807e08000d30180fc819a2976e000600802d4d0032208072080038b668734802e09a3e0003209d5a4001e7f0e800088055050000206457c002a08007db0312c880280801085014b98801e1f572c0008d81b2c001e48a540000a0801d39001efc805cdcf03400060800af306f838802a084d19b000074804e08049e100584880180804253003d7880280801cb5010e48801e804714008c3567c4001808010bb0073f480dc1b9bf4026661b01000d808002dd49bf4080340800bcf00c9188032,
  0x2f584003c67c1fc0010080db17001fa4800c02c94c006208040b7000488804e08028db00059c80105b053c00380805c1d019d848052080002bcc316880a2085a5290002ac84ac26d43c01c6080012500dbc083140804e370002d88006081e38b0001948016b0b9e0003c0814035000e88805a08aa2e700003c8018082f4400360800a49150fa8801e325194003eb74760000c0dbba80042080aea700061c8022080001f3b2b00803ed9b2bc001e0811629000788804e02f87c001c864b4c005008009072bf44480120272f0003608014e70062bc80e2080010d08001911cab8100d401f5b8008e080032b0800503004d050056080094302ad30802808000f10183c0805008273970000e0809026ff0001240801d9f014fe88446230e0401bab83a5800368a479400241dbdac000273400000840801247060a78802208000ef0f4e3c8006019f08001208007db4da81c8044,
  0x15a104001ea05b88000c08000e9115b60804e08304390001448062119680001614abc4003eadd0e800dc02f46002b80800bfb05055082060806cc01e4080cdbb00050480420800e7d23da6880200803d7b012bd8803412ab90005a0800ceb6c3aec80240c878402900801c2700b854803608044ad02982880720802a4f000bd4800cd58ce4002408004eb01d61480580ad06400060803a79000408806041872800a8a9e1c80002095efc0090082ccc0058080148d0095f4801208000ef0ce9a080781af8b001f209fa20d00000c819a080040f004378813c184e6000e008708d300016080be74def40036081e28001e2314d4004e03a02000ae0832b9900050482420a2640007003fea000420cc1140008080008b0303ac805a0800ae5003c58804c30f780004e083aed10000cc800208536770000e0801e08a0dc003c,
  0x7f0a800221034c4001808053b9000b64801a0981a6f00001080fa080145903fd8c80720800a210906488024076a100056080079f66560c80360800b1b004348803c026f60006a08000a30b4a1480685fd434004e883120006c08c96f1000028800aa3668c0080080d247000664801608008c31869d880720800b930275048074080232900dbec80760824163000ab0802c08003010800397022e89002e15bcf4001ea93b6000980363d0007c080a283002d4880621a25a4001c080002508006a106faa5002c094e6bd00002c80720828eef00008083428664a404668735d0007a5452cc002a08006850024f8803008df81f00002880522eddfc008a08017a5015090801209875400180c9ffc0008095b335000014804e08021a10094d080340800a97140208800c0802b3102c9108006143ae400542c3d6c0014438f74003003db44002a080128f0018408016020b2c0030,
  0x81568b0000b4802a08002bd01698080080801e8f02017080a208000b301e8ec8012080307d08b718801e080353307420c80b408004931e0a64803a0801a87002970802a01d7cc005c0f119c001c080cc430017ac802011723c000c08022e509e3ec80360802c2f045cc8805a08e3cc003408005d138edac801208019810008b880420317c4036e081cf8500015882aa0331d400ce080101f0011a8805215b37c00120546f0002609f80c001e080016108001750562a9002408418e7000040805ad00bbc0054080842300434c8016080001f08000291710d90080663688008e080006b07047c8002080031378afe880160804db100249c800e118390011e088b22500002480445a8ecc003a080020b05d9a8801e56a3240018080013309b3948042b55978001e08022bd043bfc80fe0800293007bd0802e080163902522481740800a8562ccc4809e01d8d005260319740006d27518005a080021d02703c8056,
  0x80006709fc24803808093b50068d48046031a40001a0800167080f5c808a01e8c803942c9a30001409f368000603fd54008208003fb0080e881342da2b00036085eb710000ec803408000c1015444804408000a3045b5c8048085b77d0000c480065335b800580a2d08002008001fd072e98801c08032e900b910804808001199b7a808020036140000a08004d50076bc806608000116a33e08018080ddc500351083ae088392900003c80de080010f01f848805c0802573005f208094163b48000808001f700fa78803a080018503e694802a084b9430001e0844408083e900f5888032080275f07967c802403f2fc00281683cc00480800125080031d014dfd003ecb4d300046088c24f0000cc802006343c001e3efbb800040812b990002408098080025700e8d0801e0800cb5001c34803c080bd59000424805e01bae00306024d4400f00800089080025705b38d0164093e59900002c8024080499701fe648028,
  0x802ddf07fe54800c0a8d5ab00000c800c0804b4301698c8044080122900ed7480b28818c8004808006b900415880a8cc652801da205be40014080b4f70004f480d608026c9032310809008009d904f170812808c014b000020805401acc80010292968003c01dca000600800a131b32a084ca026d7c0046061080001e2dabcc00443aae9c002a0800119890cd8802a03ae8c001e0800a97003238801291783c002a081e60b0001608066137ca4029a080028700a1e0801c080009d89ffe880360800b23002334807808005294e9294802408002f50094a4808c08667130000c480040689dc005c038744011e0800aab00c7b0812e08050b700bd2c811e0800373092898802c0833d91000080802808004ff0126f0805a0e62ec0032080056504fac8800aa3f02c0006186fd8005422e210001208e74c0342029d1800187f69980002120a0c001c,
  0x96a88c00420800829005c08801e31040c00528a8808001e08002f91da29480de080161910071080da94060c02560800d2100177080021e23bc000c0803be1012ae48046b58f48002408141110001e081741022b800c608011e701a7fc80ae080146b003510829403ac68008c05c57000180b8ee000660800e7504306c8018089c7c7000034801808097d900019c80280800cb912daac80060803d0301be8880540858b0d00009081b8083a6e500004082a008152630014008034328068000c080013d207480806c5a6d0800149a078000843fd898001c688ec00048080023b2d4b3080260804c01002104803408003a900d884801422d4ec003006d82c001c08003b903c4ec804e0803a2b005b2080aa57486401540713dc00a2050be00002080892d00658c804e279d40002a3d738401560848c0017a0b93715000004800c84d75c0010,
  0x8054fd02514c800608031c70112e0800ecf0c3401060800c11001578810a0802c1708e6fc80a23a0ae0029e0813607000204801a2470f000420b0cec00040801f99000dec80200800e95070b5c802808001392f04cc80ae293a1800420801a9300245481d4080082100420c821c347ba401580802d710022ac8070080037300e01c802c4b5aa4004008026f5096864807a0802e6f08cf988030080017501ed288006029f5c00160800161442aa0807808068ed01c11080260804bd90006bc800c12019c001e0a3070000abc41d4010434cb64003c22ce8c00a0080028300e04c813805d60c026408a27e10000848032080368b0058a0801e0bbc9c90000048030020894010608002b305155881160adcfc017208003b9cacba8803e31f87c001e195bf0009060c550000a0800f950a7c34809c75fe3400260812f91000218803c0800d2b01880080c60801069013cf48054,
  0x800dbd008c8481a8beaae4001e0cb298000c0800a7b19398080185e8b100006081a5330008ac802c21337c003605818001ce080428300062c810808b1e5300001c80f408001c1080030502cacd02f00230b4002808002dd01dd6c80b408001e703cdd480320c9130008a080403f015e7480361718b00088080025f54fa208024024168003808012cd04b7a8800c080abaf0001f0800a1126a40014ae04dc00306aa7ac005208014e7026e50806265a16c005808016e5187794803e08116b3003160801c21f0a8013825bd6802060804fff000c7c808803f66c00e005ee8c00ac080015108002bd08ff3500084cf2bc00100801e2500ef7c80180ed5f4011c0fae1404260819fbb0002e0806c08053ef001688802a080cf07001244801e08015cd00111880641a0af000540800971003ee88018081556b0004988002138fac00101c6a4c0072080e8510039f08012,
  0x8006bb0f01288006080655301321480b80800d69190e84804a08009a9864568812c2ecf40044e08011a701d36480860804fa900d1c8800408005ab0302108044035b88003c080808f001a9080cc200f480088080048b0225d881e208152ff00037c80e4193afc001c080142f00876c80540802f81001e0c805a08fa1ff000018801220592c001201a880001a08016d9002384806008022ed0b606c8016081e7f7000420805a080094300501c804251bbf8002a08010bb0c510c80f208027730210b080e43a47880034080007f02b44083b4583ab80014052df0000c0806e95000218808e035694001808004a308157c8084080013308e7c480083541b4000a080072730e8e0803e08024d700f44c82500801db710dc34807405605c011218a578010402b9f000585aec4000445bc438004c01c320001204e8340038080071f06311c8106080bfdd000f0080442a291801aa,
  0x801e6d0025bc80120800eef040f98807208003fb07c2e4859c1193cc002e527be000260214540052044190001e0831e5300063c805a0869f5b0001808030813a2000381eb5d0001e080f86f000134820a159fa00052086e09f00009c80ec84f9c40042020d20000608050d50173cc804008202c7000204801e0802da900082880387cb0c800040804de10178208050072e80001c63ab18006003da88002a088a04003e5348d800ac10f9e005120805045000734810c080051501a52c8152080038f006f80807c0b6d1800420801c27001d34803c06873c007a08043250267c880365f5034003603b0c000660800241080035f0334dd00640803cc700ae2480020807e430001d880160f29ac001e08034f100054080680802a13036df080780804c07007000807c080011bd2d788801a03e0fc0004081c58b00063c800c239dcc0060080118d033dec8026,
  0x8043f9005fdc8276080036d0e5998806803681800185ae73800040b7f90001a0da12c00b430c25c006002abe4004008014450013bc8036095c7e700001880c0080245f00163880bc535c1000a00911f2b0000308020047110001c0800b6505cfb8800601f8b4002008041330006a4801c080a4750003b480020c4450002a584dc4006a0913bd900001881580800d0f0056d880e4080293f00307085ee080075500239c80060c7af8001c3fc090001a657a6c00880804a2300147c8012080025102eb78800c06fc90007211e59c00028e27180018080aa8100033880d20a988c014a0806607004660801c080159b105588800604c434004808001a30ebf1480265e2ac0008e08000bf08000c14589050036beb5e800a80802813007bd880b6038a4c000a08030df00190880749af100001e0800a63007a6c802808051710039e4801e332868001e,
  0x801cf90d06b0800c0801345010f3880260803bf50008d4805e055350004a04aef40034093d81f00003c805c08004090453ec804253c3c8003c06db20009a42c9cc00d405a7540078083b23300048482ac089ba3b0000d4801e08001fd76c04080d23145cc00f662f810004c0214f8002a0a7064001208081c7000960803c03dba8002a1371fc0006115fc800360a8812500000c841c86b7b4002208004eb00a3e08098080c757001db080b8080001d08001390b01c1009e5baf3c00b40800175020f8481d408003cb00c40480040802f4b01f6a4806c080007fc42d74801a084497d000160808e2d272401d608005093129c88004080006b197370802c0800a8b652d388004260490000208001bb958174804c0401dc005a05352000481cad3000b6151444007e0812db7002378807c0801835021810802c0805c7502d628808408057230014f081f8526420011e,
  0x80aed1004238800a0800e21001f4480f0083bf0f00005480420818d9d0003008014025208007c08007b5014d60805a081a35d0002dc80e608007c9013660803a03af5c019a0807c930022888084080223102c3f0803a03852c01269e86b000da03ddd4005a04a078040e0beb0402d0080132d000e9c800a4b17e8000c693c60003c0934c03000018800608982af000084801808036b900c30c80240807ba90008dc80500dff7c00240dddbc001c83952c000c7cb6b400600806a910004ec801408262bb000eec80120803d1b00052080400802d1f010da080420802e1f025cbc801e531ae000484b7710014005929002ac245ff8002808015c102872880082bb1d8000c0f0ec0005e080b5af0010148126082ab2d000498800c026ee000925e7a0402c8080058f35b944802a041d1800542e5c3000200839821000050809408000b3517308800c,
  0x8ae94100003480a0097597900000c80141bc08c002220d10800900a01280020080177702079880e46a3400024c09a268005e0234e4007e080031d10cc5080080802273007fa0800c0800a93009cb8801c080ac93000d5080de05e7040198026634007208089d1009480801e28c374003e15660800a653d39c000e1ce860006c0502e8013e073ba40004089d96900006c803c083256f0002c480e60803259000ac081c008003d700a44080d408001c103ab9881da0801df9006bcc821608006110528688034cf73b0001201a58c00080800cb3008f5c808e04ad00009c080007f0337f8802c48f6b00094080057707a32880e4080008301f380801a08005bf00605c8028028344001a0800685002dc8805808024410e6f58800e0800dfd00119c801e0ef5c0000c105e98002e05e68c001808000ef0ff23480b408002d747b94480060801c73001ba88098,
  0x5b2ac00460810b25002328802a52b7a40006080de83000a08800208004cf00878c80900802add00082480600800089085bec802a11cd7003e808000e5914be0802403ee08050a3cb8bc005c1cd8c40030084c1110001c480180801dd71090f480240800b990d374480600812eed00261480b423eb2c001c08089b9014a24801e48817800080c35c8001e08001bb01007c8064080132700a6a480020803001000680801c080be09007e18803008012fd0725e8809001ecd80012080035f02e4dc8054081300f0004a4800e0803899000c2080280800503005610806e080631700055c801e08008330249888036c01c94006608000c102c3c080360800c6d071e54801818fb74003009e3dc300001480220800397168c008038080035b005ff0802a08079c9005fcc801e72c500004c064698005c2d7b7000900808eaf009490802408ac83d000028802a08002f50079fc803c01a56c01aa0800a97002ae881aa,
  0x6f413800240805003004e508022080033d00afbc800615ac80000608037a9000954801801ad84003e08cad77000028805e0801a2f00324c80da08013c3048ae880ca59d3cc00fe08372d10000f881440cb24001d4080722f00818881020807255000304821c5b4a5c001608000fb013fb0806e2a196c008aa2c7c0007c180000d9bad6880260382ac00460800a3902e3b080122000007be5984800c08060e902169c802a22d1600008082af0002808003050115808008080028320b09080040b0c28001e025104001a08008dd0082e8877a08000e5011cfc800c0800b7b00f2a4802e08000a708001cd043ad100120800bcb0a0eb4803208001910433d88010151308003008017e903ca688102085829700003c805a080047f005eb0800e080010d08003fb02509d0006086e5210000c88016080692f00045c800c8ac6240018082daf3000b64800e033d7800164c749c007e08042c5001950805019a0f0001e,
  0x8008e1001c0483cc44290c028802ee4c0084256b940006081db09000140804615093c000c0803fe900480c802608000df0e3030804008003fb10eed080120803ee105915480140892cfb00002c801208003970f6d60807039f60000387c4e9000400832f1100015080c620810400a21cc2c0001e14d2f400062b3b180002080258d015c34805e098ec8001a08001a50fdebc800a0d3ef00014370988002a024d94006a0801d5d000c6080060a8a8c00244f9f5c004e12c6f0000c22765800722878ec00060722b8009e0800a9300190c80461223a000840802c2f00afc8811608050ef010ad4812408000df0259a4817c080019101e58c803608019c711e100822c3f04f8040e1b7bfc003c08033ad007cd48032067130000608000e301186c80280dc5540008065a8c00420806bff0088c08022080038b139e248032,
  0x8000e508004250571710036080a42300598480224501200032080068500e1ec80221ff7880114139ef0011c08002c508c22880f60800fbb01d8c480ac0800617008fac80da0800f590012a0805408002bd75bcf8800a08003f103ee8c804408000b504d65c801e397a6000363d1024000a3fe9a0001e0809809000684804e389688004e080c88f000d5c81400846b470001cc812a08030e5033c7880062869d40006155b8000aa0440fc0090b22f7c04e00808f4b00257c808e08009ad019ad0803008052bb0016b081201932f00096cec73c002c7c945c003c1759cc002425bafc001e239ab0003008013d90150d0804c07c4b8008cd01800001c08023f900edd8801e082ff930001d4802a9ed858000e0326ec004c080370300042c802408013bb0043bc80200833fad0000bc809443fb84011c21f9640058c1a7cc008001bcec0138,
  0x80004908001a505ca01004e02d834000208002e708003710240a103460801051000e4c80aa026480003c8b78d8006458ee40004a095494000a323538001a080433300394480460cfcd8004e090131b000024800208003a1d55638814e1af09401ee01a3c001b433aa8800fe08018a7000a6c80340de60c0018941fdc000e08001d301e518806608002f531feac8058080041900582c80060800ec3047fa080120802db301a094801e080821f013d40800608003a107089c802c021dc400060338500048d861c0003c08020650926a88034080275f0075608026457a5400b22f09d004ecc09e88000c080002508000c1074041009e081d81f0014e480360807edf000218801604ebdc00240802c870349a4803e1456a801e60f554c031c0d5f540012085eb8300018080060800829146cdc8020080009d087eec8036080077901bc08804c081e241000e10800864f1200048,
  0x8001cd1d172c807202d120002c080d715000ab880283a9ba800080807dad001978801c3f4ef0000c370578008608001c1039a9c80f0110a3400040bd2c4003e08162d9000c58805802dd08005a0807ca3000f2480500c5dbd70000048018166dd400d00805975001fa4813a1b952000360425b4008401f52c00183516a40058accdac003c022d64001e0809f530046088078080035513cb7883080800a3100234882260c3f24002404863c0018080348102670c8020066b0c0016082dac1000588801a2a13c400520b5b3000140800a6f0784d880343d29000008081405d000190802208015f7008ba480180b0b5c003e058c000030080b9a7001660840225b554002e080008303a5c080140809581011698803a08028810046ec802a5c229000aa0800acf0076ac80902e03fc007e080222b00f6e0801c0804be300a0f88054,
  0x801fbb0080a0809608523bb00009c80120803a27031a10800e10bfd4000a068220002610b7ac00a208001e7080024b08beb10010080fa7b0040b0800808005ad5856e0805408005cf00c158803008025130006688028080042d026c2880fe056b3c00280800db700429c82421c13d800782e0dc8021c0e2f70008a0803c710056cc8202080100f12c85881940802f050017b0808e08003296f534c800e080fb4d0001888028022638008c08004bd0113b0806008005990075d0801601b0fc000608019c70776b8801808cd78008ab60274005a022ec00030080049d0613e0802008402250000a0803c08003d72f39d8805e08049d30220d48036705f0000180800427063030803e0801b9d0a843481180bca2401ac080023306263c80121cec38004614aec40080080109d005dc480a208002cf03d748846008003470f29b8803c083d600026080149900163480060801af3000958807c2b42500006,
  0x800e3b006d38803c08159110012c0800c0230580002083c42100007480180a4c1400640c20f400b6080160f002e40800a0800821005d8480020800a7f0cd8f8803aa943f400300831e8b00018c803e2be7d8007008008e99e3e3880aa651ab400d07a2ca400da81463006d8353ae0001602f8d400080804a5700724c803003ae5c00663bd32800841e12d0000a034fd4000208007c301a588804c0800061697080805ab0a0cc00481cc2cc001a36dd08005208001bb196a7c80020333a00012080002506c3a4c00a08010931ba0088020730fe8002e1b537c0042080128f0c9498803612720c007a08510c50001b8820208004270f531c86fc0801a3f014f7c801e0800d0f09da7080020808ab301207c8004b8728c0092080015d161240805408008f900473880162495dc00480872b930000848008c5f4f40012080e0e30001788004,
  0x81a4fd0009c0801a05f47400187c418c004608062fb0064b080360995c400920813dc50002c0824ac6ff0c0062080094d2838c8807e080298f024fd48042080010f080015d08d8d9000a01d40c00360c3dc800260331cc0006080129701f0308018087fdfb00002080a603426c007e0800a1f6ea9a8800e04e74c00ea074858016608037df00ecf48084080031301247483360802a6d09df9880780355c800fe22da8c00700f75e40086082070001808006fb246d6080220f32c40006560af0007a080d7d1001cfc808e0816493000180800808002d7080038b0057d1001c43f6c800840804bb502cd30815202e7e4000c08b16b300006480789031fc01ba08028db001470807a0800067116f44824c08001cd08002f901b8e500ee080179b2ab1d880a8a4f65800b422a8b000fe145f1c003085a3a400540800cfb037b1c80fa4b0f48005a080065b00b6648006,
  0x5c9ddc001e63e8780042086a0ab00006482700801d23002b4c826802f094006808005fb00578c800415ba0c002c028354003c0bd58c002e01b420003202258c005e0801a23229e008044046988006601e9bc001615ca80000802f6f0001e080268f005054805a0431800058080337907b57080483e55c000848324e80018080150502b398800c2fdff0000e080233300335c81983087a400063e916802e003b74801820810c8700071c84e44c9944004e481c50000267da9400160219c0000e58886c00460800c07002b68801e294dec00b4080fd67000114807a0800955005f00800a089860b00003c8044c56ef4007e0afce8005811b248000208046d501fdd4802e080052f0f7698804e0801fe70186fc8002080022308002c5012c290030086519d000058803cd2a9a0000a08006410364ec8006,
  0x80006d119d6082f0022e40004c0803b5f00a338805c08042f101e7d080220f921c00186d0cec01280800089084e8480108901fc000808009fd2ef69c802808206f900042c800e5a9730001093d0b000720b95d400b608045d90045e08058080e3630043508008080903b004a608004080112702029880540865fc30001b080b00800ae70078b081360801e0b01fee4828a080016f081f50801c0801625003c488062758e9c00cc0801f0f018d24815a08003a1015108800e08088eb00593c802293d8d8002c0800dc7042f508120059c9001f6080038b004f44808c0800e21003754801c0dd5a40012080088306915080208cd4d000360882e4d00010c802844925c005401b36c003c080026906c60c8002080d9430001908058080a9a3000360805086eb40003408040a3009df8806e0800061080009708069d00643362c402462dbb6800240a1b2000604966200258082668f0003f0806e,
  0x3ade74003e038200011210f80c03bc08058df00133480403f46ec00200e44e40018b0f2f400240583cc0028708ec4000e080748d0007408010080220f0574e0801808002dd017a90805601c82c00160802605025758804425e8b0001c08030d1029508802a0805a130003fc804a2c2cf000420925c110000148022080040905c778846a020a640058081016b002bbc8056080b56700036880520c4734001e080155f00c378800e084765900005c805e5eee40002c7761f8001209af681000014807808001258d421c8034099afe9000024801e080136d00e670801208001bb0876cc807a08043ed0005f880100805585000c78803618cc5400a8080018505d53480366d13d00068022700028c08784ed000078803c039d50006c0ff88800b00808441003d48810c0800a390025e0803861057000220800a5700249c806008026d5000c3c8050080ace700055481f6,
  0x8002dd16f128850c080b4770048d0805e0802717000714801a08165e50000a080400801003157aa0803008006a306cb40801408026cb004838800c2e67000072159bfc0060081727f0001dc802208001a3c00a68801408000c501c6308004098d9cd0000188096080072701b2f4809c036684008c2174d4008208004cf01723881ec08022b7000870803608007bb14d5c4803808001c904bfdc80164667b8003c087c2a30000308038c9fe6000180800aa9005ab080c41448b80002080d7b1000fdc8372080470f010a008028020d30025a163fc400940815a2100033c80380b09a4004608083d5001878804a0801ac900160c800a0991500060080321d02aa50804810536000268134c4003c347734000c080011904310c808e32bc680074081434b000200825e0800c6d0114d48028032e2c003015e6dc0096080062f03b1a8811a08d5e63000024800e0800fd1053de880cc080009708002ef017f810082,
  0x1e3e40004401e6f800480801949026ab880300204c8004e39aabc0028a8573c002020dbb400066b11300066024a7c00942b6dac003808192010001c480a80809929000764806a0804bb302ab88803608122ad0039b4807825fee4049208014a100a63881d608044c90199e4802802883c00300803b5300dee4801406393400660800925070b588084a3d4d0002e02888400320800de7036290800a08000ad0800557047d9d00a2080014b07de0880985a3ec8013608006ad16a844801e08021b30051c08074027ad8003c1b2420005407ee48001008014bd05c418800219b8b4005a0800d1f009260803c0430b800e8080079f0123a8803808091ed0043588018080013702c108803a82419c024202030000de08b549f00002c800a08137c3004050800602742c00360800757037518804808001fd08002bd05b0090060080033b00b65880fc30c5700024,
  0x551b800140433a0003c0805cc9015e7880460803a4b05ae4c805a080150b000e8880080800269033a48807859700800280645a8012657e0dc0062023ca800120802af1004784802415b8f400460801a890129f0827209331403a0ad89d4005a0804e1d005da88084143bb0003e081e50b0001e4807824dc9400ba2206100016059b140008080d88f000a1c800a3557400018082ebe5000b1081f208004e15b863c8032080013708001c10b0ab9002a4a5da4006a08000ef00fae0803e0800d79300124801e080cfa9006e78801e080036d33c7dc800408030fb002e8c80240802e370004ec802c081d4490003a480ba03f7f000cac0e2ec01e00c74c404e008078d301a964801eb9dfc00032025904000c040d2c000608035090008c8801e0caff4002a06b5580078024068000a0800e75011364802607ec3800344e2cd00018,
  0x800329025dd0803c76d1d8001e05655c00188fc25c005a0800b15076578803218eedc00100800a57001a94811408202390000e4805a080014b2423e88032080785300ccbc806a08000d30f3480801e08026cb01a07c802608000e92b7d0881d828f0c800800235e805380808e7900a8188014080031d006cb0802298a57c001a5f18c8003aaa6184001e080022d031a5880740803611041da0807e08019ed01a96c80dc069354000808006df37a16480460801849142f50808a01ce6c001e84e400004808024d90660f080b00800ed10033d080100811d650014708014080076129c0d880a00631080008053218000a080016f05b5248002aa5e200040135d20011c0800595040618802e0810c03001e9c807240eeb8005c080010f08002bd0bd77104725e54bc015e08087a10011b0802448741800ca04ee1c00180a06ec00180804fcf0103d4805a08089090047a0800c,
  0x80010d12102c80020800443aa0878801e081fdf90012048078ca7a0400120802135013928802a08003591b7774804e5c5a9800c61a8e34004605d84000c008007453ddac082642107f800680cf118014408000e303eba0801e081758d0001e480480816ed70001ac8042080275f00b590806408009eb005d488054081c08b00012082104143c002960800823002cd480100801357129d14806246ccd0000c080103d000de8801e08017b908f9e4801c080413b00156c800c0800119012ad480200bd46c0034080830b015f3c802608001d300c0c880704b1f08001a6053ec00461703b80030033a9800fe0800fb50c214c85500647ac000c0773c4000e0801edd004c48802408002dd02368080240615f800fc0475c0015008083cb0006a080ae080f4850007f480d20802f4d000ca0802808032a70009f0805001bc7000160800bc3001c8c80d208011f50860a0800608165ef0025448012,
  0x80cca3000bd0800c03130800207b0c68001cdb65a0005c041228002a080327500050c800408017b3002afc805a0809bcb004db88050080003d08001a35fbca9002e03a26c000e08005ab016780806a44e07400d2080006104156880561f88bc004e081e34f0004408016b2b54c00080b443c0036081e1cd0007b88082080064101f314807e0806ca100217880485480580078058f98041c50bbe00048080003d0ac1308022644b2c001a0800aed43b8a8802802c328002cd654f000062f9674000408011d70134c480180823f530004a4805c148dbc003a0800e57010ec080204cb70000100800f95003de0803e365d5c00f6080045500de688226cb5b0c026c0736c4005e08002331d9d78806008a90a30000a880d408005150086b080280c0c6001b008120d3002e80822e0812f35000744801e0802f6f021e58800c0826a3d00009080380456200022,
  0x800d8703582080600452a0004e080c6cb0041348098080799101163c8018083806f00014c8016081806b000348802a0801d2304242c81be10f118002e080947b0004d48008080238301f1b4806c08f7dc007c08217ab0000848026d907e0007008000b301c8c0808a1c7664000c1d88cc00740800cb52a8014810c09d8d6b00000c811c080107b03f7f4802e080319f0067808006080033d03261c8078111474001408007bb00baac808a080f86500026881d2080bd5900036c81d00800e7100994480d80800f4f00261480160800a7b03e418802611ac8c004607df10001a0201f400060800a85013c9080400800017080002f0ee771001e080178d0010448060159744000c081662b002c34801a0804c5701346880700b13780084080157d01d1608134c961480004080143b12a170800808000c708d2608046118efc001e08085a9004728824e03ca8403f09c1cc4023e088f2000080800445270c508010,
  0x631fc000a081d15b000d0880140800a7b304f0080a6080010768aabc81ee1a3d9800180802683001c58806c0802fd1001270811808003fd56c520815c1ae878002a080357102925c83aa0a0540022064d400002602f7c4002a08003d1288da0800609a0840052255b70000e1ca5e4000a092e80002c0800515010b88800a08053f501893c800208014e7014870803a0be2b40108082cc8d000084805c08079d5007c54815a02e0e0004407ade8000a080169f0028748020052d14001c08010a3106d94800c0318e4004a030aa0001206a684024689e570002e070404006c080d1ff002124802a328368001801ca28003c0804fb7000a808014b08d480060080a6c100084880a808b085500005880f404b360003808013450010f08438081c6db000880800c21ad1800dc0800dc700a2308030209df0000e0dec8c006a,
  0x1df98007e09847c0022af53a800740800b2d29f2c0800a08039e50003fc8036080008b02ba40801e0802d7100bd6c82060802b3107aac8800a7b51cc002a08000a702313080800800043080006109e831000a01a154002622b73000ca0800c5f0bc94c804e0800223794a0080e030364000040801537002658801e2dd734001a0801ca5008008802408008ad00488080640800049bf67d880ae080279b04451480444b4c4c015008936b900004480040d095c00120800bcb079518805008011ef028ac880365753fc061808001a5103f0c801e0846ce700013080360ce4c670000048022274e6000240825087000198800c080f42500168080361f7d0c00d816ac4c00b427405c0002225ae8000a0802a0100e2ec8024022e9c00069ebb90004a02efe4002e0800827008760805a099634500000c801a020be800660800a7f0108ac80a04eb43c001e080015d05ac90801a,
  0x80109100fa608004080b82b000888800c4c8600003008024b5000c6080781401f0000e08053f302018c801e4a6b28008a08053830006f4801e080183b001b5880b44a9de000366fd054004201ef50003608000f101a0848024080c7ff0011e480461af310006e08017e9043bac80120822225000070808408008e10ceb58806c2fe7b0008808001e738d480828a080109301219481724a64780050080103f02ab68808a03bbf40184080048b0663b480020800d0168c76880160ac2e4004a0803a6d0310a880662a443c008a02250803ac618b70005c0911f85000028801c13e960001e0808d2900b37c802008001d30b28a4801c0800065080020b0e49cd00360800829160d4080200828f79000080802e080032902de4c80300800b3f59b3a48048080280d08003480142a295c005e08004bd0596d080547c9a88007e080f223001ecc8344605edc00e4080481300f38c80240800133080028309fae50096,
  0x800d0f21401481c2081407500399080c80877f3f00002081ba085a301000084836c08022ed07263c804e02f86800240803bcb01af10804a4707f4002208b71eb000018805c,
]

theorem S0 : RSFrame.seg 52999867000000 52999867997182 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414014500104514014110510404510414104500104514404144540545100055144500505514405114151145414400144101104411455114151401414415144510504511404154411444114414514550551514114044154505115454514415550504545150540514015015154514504504415114555554500414454511115514554140551514515555400510104114054114510550504545514515505114455144504505505011050415504515515114510500515454144551515515415554514514510515514555554514514554555514115514515555555555515555514544555555554555555555554555555555515555555555555555514555554515515551555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999866991808 0x0 D0 7556 = true := by decide +kernel

theorem F : RSFrame.finOK 52999867000000 52999868000000 52999867997182 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414014500104514014110510404510414104500104514404144540545100055144500505514405114151145414400144101104411455114151401414415144510504511404154411444114414514550551514114044154505115454514415550504545150540514015015154514504504415114555554500414454511115514554140551514515555400510104114054114510550504545514515505114455144504505505011050415504515515114510500515454144551515515415554514514510515514555554514514554555514115514515555555555515555514544555555554555555555554555555555515555555555555555514555554515515551555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999867 * 1000000 ≤ n → n < 52999868 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999867000000 52999866991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999867 <= b) (hhi : b < 52999868) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999867 52999868 RSData.cov b hb hlo hhi
