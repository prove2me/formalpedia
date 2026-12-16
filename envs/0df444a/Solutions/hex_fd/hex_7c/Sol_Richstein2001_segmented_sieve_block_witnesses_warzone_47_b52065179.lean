-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065179
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:34.535889+00:00
-- url     : https://prove2.me/submissions/dd8ae2ee-9f38-415c-a85c-d12052b416cf

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065179. Every even n in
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
  0x84ebf5000154800c080179b021d4c80a007fb9c00080804aef00aa148004080090500368480444b886c0046023e50001e3b7a1400141a3504002e08001c1023850800c042e280048080142f064c68800c0801f51000db0800808004a3053e00800a01a04c006e064ed0000a0225e400065bc230001a08001f303d3ac8018d8652400d2080158f1e90c883de05542c04ba080002b2a2c288020655c48007808078fb0002f8800a0513240032083e3cf000230800a24fb1c001208b86390000a8800c080653f00b040807808008bd0186f080180801ad5135a20806e087a2eb000134801c080007f099414802015e8f4000a08027af0398b88044080f90002a0802029013b748030063c7400280b3c4c00b4087f075000054805008010a3000d94800a584bb0001210d0c400203a213c001e080af43003d10803408019a3099108804a0816217001304953e,
  0x812e9f0032a480220dd4180032080629b000284803a08007dba125c0806e080388f00094c810c087e90b000024800e62503000a2083e6dd0000d480220273d8006e0802263000674800a2daae80066080035500b61c8012706c9800480803d43008b38805c03790000dc1a0da80032383554003005cd14002208008ad0f3540808a83eb9c01460801613047d208474081fa6b000248807e2a6a64003003c46400600325fc00180ed61c000a06d0c8003008005c9aa4498800c08018c7079260800608f04c001801df04008a0842a670000f0801213a874008c0837b0700016c800680a4880004080022d08002a50348c10078081c73b0002708024438f18003008000e3029a4880301fb7380018232d580006080566b000a148030081131d000144806878434c001c088d4c005c02e664012497740c05ea08083ed0003b080de,
  0x806341007f2080803ef1e0000c2318080010019cf80008080011907805880e8080020b0bf29880a408006230053808036080247f00d67c80b84c125c017c9c30f4004c27b22c001e0a60c80048080006108000718dfa6900269ae7ac00fc3c341c023808000b541bc74816e080c4c9003f78808c5323a00076080065b0029dc81aa17d5a0002a01ce6c000e0e2c900036080be5d0036dc80160801639000bb88032080a1a50051a4803046ac840016c7fb78005a080017b080027703b7cd000277171000240800a3d08d6e8802e054edc004a8d0aa80022080062f01497c802608028d901b3c8828c12873000963150b400e608193fd0013b88070080085d008e3880680abce4f000008800a080002f0a5edc80b60801f7b0953a882e860dbb80202036f54002a5cc880000c080045d05062880300803c9702c2688002080014b080017b01120500c6035818004e,
  0x2b96800e4127e60006208001a3029d2c817e080001f1a4d20820a0800053080007105435500320800283033bd880522ba0f4000808013d5002aa4801039bb2c0014080029300cc5c805408140210026cc808a080807700feb0821c082588b000a78801e087b6370000dc81080c568c002408030d70028dc8070080425b020a848024080060d043dac800601ff5000e41cb5b800fc08003590048f0804a08004ff25386480ae0803f7d0004408240080040fcb1dc0816c0800e57001848803e01b26c00580801c45010ddc80420d5768000c0802f51007260800c08006f7006fa880380800a9305e738804606542400181faf34000608003130165f080380801c4f03e7a0805402838800283297a8006008000b301f218815c6f4890001401d9a800dc0e0070007a0863ded00003481542b38b400c808471c003a08129af0002708098081fae9000740819608003b301c76480e608005db002c3880f4,
  0x81002d000b88801408006cd011ce080a608141110003b480e488083c00c608000171da9c0801ed0e4a4001408007db017e6c80161037d00080053e30002274c5ec00aa080013308001eb060359006cb2864000460803c0d00081c8012080015196dc50816a01e00400ee06a0e000440813e8b000308804208086390090d4807e0802353001f18817a21b8fc02e608000c501597880207f76180030bc94b8000a019c440030081444f0002ac8024083cd8100014480308a54cc008c07f18c003008009a3b2433c821a17f4f000503413b0001007e9300038114b80005e08017e10057fc803c0800c8900207c806c07c884007a08008f902de808094080103f0011b88074042290029e08001a5164a3c80380800e2f01cab48004086a8fd000024800e69be60004e080007f0ed094800a080051b026430800e08009ef003f7c805808002cf252954802a02943001d4,
  0x80016700eda8803201d7a40028080023b14ff64803c0800d4f34083c803008006bb08007f7002d6d0084098bd4007208000c7029ac0807208042430013d48344080f17500020c82ac7553d400060804ce700c5f08036030b8400060817a370001288060081fc4f0003e88064080024b246b70803009a41000cc1800013684d0880de1a883c00e608dc679000010801008000df03bf10808a0800dd301f92c8020080b37d006cd4801e080080f002440804008003b34c5840807e0803aa5000a148008080161b006a3c80342d3d2c00b463fd4400a8196d7c01800c61a40026080026b0297e8808e08004c1008c4c80b657a0400010d9e360005c048cc80006118354011808033730076ec800e0809b95000890844a10000534e7a1481841f587c00380801fbb039604801c0800a9f017fdc80260801433263900801e082d34900049c803a080025f019710808408016ed022b78804487644000a20806bff00a334803a,
  0x8001a30d0ef080360800059080031305976d007e04eb28001ebb566c001e0803a67008df0809c0ec5680054080014b0120f08042080046900d05c817a03f0a800fe0838099000314800a1bfdf800121025ac001208005bf4ee52080060803d85040794801e0802a89000dc88012080094d312ffc800208a9efd0000b0802e087d97d00012c80125f94f0002a0800527037104800e0800065039dc08022080314b0116f4808c0808a0b00131c8052427d4000d40afd32900000880de0bae5c00300800ad9163574839002b36c0180080c437000ed48204080511700b4d48204080120d09de04800c08004a3007304801608000e32925a88018c16e78006008006a1022e7880309c2a780032922c24002e080137b21c6a8805a0800ffd001cec8048080019903519c800208003373e1eb0803a42c9e4000c08100ab00039c804208017f50b53e08054319f380038082b0730004b88048080028d01763880222191bc007e,
  0x28b6f0008612704c0046080206900b328809c306840006c08051a30247f880020801c4500541c80101c2b7c00722b1fa000140c9ad80064080037100e2508258030cc000500813b8b001ba08018569e7000900440b00024080005903acd8803c0803cdd00c110803408033d300bb08804808017ff001368807a082a67300083c823e0801aa70ecbc8801ebcf48400aa080070902cd2880640800d3f01c650807a080042701ae6483282ecbb400180800557179fc4803e1a7760019e0801d7b00329c80a60835c8000e088d21d0000ac805e080207d156900800c0411d800620800e090ef314800608005170481a8807c0802027024de0800814a9b0001605ff34001e7759f80042080eacb00068480181f0e5400380b82d40024b4eaa4001c2e2e4c009208003cb08008ad003c2101ec0800551005668810208114350010ac802a74c39000220800e350bed4c801e,
  0x368d0000500800b89217d20803004be0000665ec9b4004e0372380156069dfc005e0800c91003d50807e119bbc00080801a21000e6c802e080074511245880180801bd101e85880320800d8100416c805a080064d016b8082d408088cf00058880b601bb9c002408021c1005b5480281efe4c001e0801c2b002aa8801408011d74486d080460800e8f01f20c80f8bfd7c400fc08000e316c9fc8036238490001c23cb38001e0816957000a5c80080803e1d001cac80460800dd500618080e603424c0082080295d01a13080360800ad92956a480860857f650003088046080017f080032b00d8b5006623b0e00018137df0016208011fb27b57480c20802507008df880706bbd88002c08118bb0002908174abdad800cc096a9ab00001081de08002e70c68c48044080026508002d7023745001e0803f9100041080e808089b90056a0805a0800407004e548066080491f00756080141df33800e2084614700003c8072,
  0x6aa10007e01ee9400c6081133300028880d225587c002a0800259006ff0804205607c05660801a6b0bed8080649e6bf8005c080cb87001d00801216caa400240815b470006c480b80802e930050f48008082aab500008c805408024cb007754801c0c1bcc007a080008b080015145154100060801cf9087e9c800a082058b0001e0802a0358d4003008017b310728c805c089b92d00002c802a08fe0170000208010080002b13fec080d20831a390001a4802001e1e4004808b3cc00fa0805ed90229688078080ae8b0008b8806208054190114ec80120800029080031d3b150100acaea608007a1da124009003d2a400402ab2d4012c080072707e3cc80780940bc0366080035f080051b00990100260ac594003c1ad25400461394d00026090644009c5cfa14005e08000b307bc30800e3052cc002a080b263009500807e8893fc002a082eccd000110803a08035a104239c801e,
  0x800265014b508024080109d002c2880920809941006134801e0837c430002d88180525e38002a03f05c041a080b4e5000140800a72b42400360800191009840802c08002f52fedc880428606bc004c21f00c0032080097101e2f8801e02383400c012fbd4001002223c003213b0f8000c0800cb92fef9080345b1bc8003c08040f901539080b49cf408006c080ea350031b0808c2c3918001c4fd4600006149cac00060da2c8002a0801367004dac8042080048119a250801434c56800540de56000100ae3c0000e08005c9051bcc80e208015c5000f60806008052eb001260801e08000bf04bd44801e23c7780026021ed4001c0802c8701467c800c0a775bf00000c80387f56dc0052087e479000168802a0de3840012878e8000200801bef003dc0800a1cd7240048080429d0416c48056080074560fd1080280802a6b019e6080a8,
  0x801e8f027084806c23382c00120328e0003c0ae43800aa0801d3900e17483f60c74d8000ab7612c006208001eb1ad290807c0801169366b2880120801a05002034806003d2cc003c0806cc700150c800208033eb00eb7880be080093516766480267be6b0015008001c9009670821c08009430b2708801c08073ab0004e08026080044900bdc4800a080033d052bc0801e080002f0800047090895001208009d9011820800c08000fb0823988002080064900b56c8058160c740050294f8c010e97f3d8005e08117f7000234803c083c6e900009c80380c96440228083ddef000554819008016f900132c804e02938800720800fa100630c809e0801073023278801208001fd097aa4801c1f63d400240803b45012234805008004a30041bc804c08b4a6700003c80260817d19001a6080040a38a801f2080091d0025bc81340802ce9007e8c80460808b21001500801e080132d005e5c800e071e78003c08007f70059f080a0,
  0x80594500253080280800577036d8080849ecfe800440800a49211ab0803436658800aa0a90f4000a080268f0068a080a8080035f75aad08002080c0910008cc802e0801c551d2e90819a08017d5004094820208a5347000018806608004c712210c8006082c13d0001e0800c0ec9580006479c6400182e677c003e080026507c5708028080079fc3d14080360804db3001164800e080010701f7c88046084545d0000fc801e9bae7000380800b8d00448080720290bc007e080094d0223a081ba1ca5d400f201d5b80184080003b05ba40800c082dfbf00010880025d2f440060080010708001d3088fcd001e0aa168000c042b5000162dac5c00180841cd700024c802a10002510475e0801405372800e415f4100066062d040228051cc4015608008cb0019e8803c020950000a1a4954003c585dbc006c0849a51000174800608001cd3e19c0801408095e30014d8805e,
  0x8196bb0005748034080045d34a6ac8086086f2030001d0809408002dd055c3881dc08016eb1eb570824a080008b08000d39b3acd001a08005ab006248801c0801319002250800e09cbd400828e7130005a08003ad032904804415f98c00180808321000214801808011e703fb54801808001a508002cf01108500160f7728009c08410d10001e082c608054d100033480ca080015b02dc00804208134270000fc802a15853800020803e090028e4800c080023b071014803a6ed7f8004803f978005608013f303e8dc803404deec00800e225c041a080004905654080180800e350a85b0800a080157f20ccac8024080201d001824808a080efb3000ea0802c0818527000328801c08000c10df6b0803e06d324000608010f3057ef8802e0df9d40090025554000e7d5d5000940800f6708f688803e080024b080060700a8a5005a0800a63003e68803c08020650018e0803408006a3009168808a0800dfd00728481ca080217d145c3081661d175c007a,
  0x230a4003c115f04003c0bdeee3000004804008009e3032a0c806843900c004e08005fbb2b808800c08005950050b08024d123e800460debdc003e080422300f8c08004080006508001910be279003202145400180812a4f002704804c4b4b5400a408002c501109c801e080076102cf08800a400cec001408019db00617c80243aa9240012086e70b0000e08048022f700096084024d00010c80a60802e190017e88032084d7bb0000dc801c0805f0900156c801808000431396bc80260801ec50229c0803c03c39802565b878c01ec02574c014008003a9011fbc8090102d0c0298081612300036c805055211c001e10c328000a0800c25001c8c8002080017f00b900803a08708400060800e8700c4808024100003b45a7b88032226b2c00040800bfb003dec806208040250073e880280803379014238802692642c0058080004f114774807a080219500098880fc0800dd30031f08006,
  0x310b18006e0800d8106e2648028d0e57c001e0803eb90048c0806c297dc8010a080052f09eeb4805208005c90be230807827bdc000e60801cc9003afc804e08000e504844880060800df302acbc800a0804e9b000648801808ca703000018801804d92800ba080036d08423480d205afc00054080cbdd0053b882940814e610009f0830e18eddc025802bb04000608063e90011a880160802f51000d7480121fbaf8003e086bcb700007c802a0891d05000068805802f898003014d8b800201e117800760805449000f3c80360808eb1000930800e1546c40034085214700021c8030219624003201b448000a0801511013b2480c202d290001002ee30003c80eea800d808003b30090488114080b1070007808414029958003803fe08002855f2a800cc080002508000b50e8e0142d639851400024355b00024022a48000c15a4500036,
  0xf1bc000440801511046c788042080155f000cdc803408013ff00a884804a411a88003c0803edb002140807c0800ad900493880720849ab70000fc81640bab42100000481ba0e0268003c0df4d0000e08499400460805419009378806008004b100ca0880180802f050016c8817c06cfe0015407021800c682065c006208003590041c88012022124003434d2bc004a080919d00767881500acb98003008011ef0017f88070dc3188014a080e02700030c8014080006d031a24804e068a70000602159c000a628f50003211b10c0046080006b080050b0252c10120080161301e3008156080529d01cf8c8050081ac1d000d1c80180215cc004015812400b405406c01640808495008e2481c80801f0100803c80f6063f38014408152210011f0800608000c5080017f0a3535004609fd0800080815a430002d8808469712000220800463080047f00adc5002c759764002e,
  0x806415000e8c802a0352480060080010d5ef628805a02060c000c4b8704002863ab54009c3ce3040272080363102dc70809008046e5001850805e08001cf041d6c80020cfe50001e080042506df54804608066b5000e2880ec0bd5b000700800125013710801e06bb8c006c0801f49000f3c801e08000ef0320a0805a0800d3f00ef4c804413daec02e6081ba3900052880180800751004e1880540803c35031e00802c08043e7012cb8801e02b51402e63c9a200014080150b0027c880b8083d313000288802c080d8370008508010c00bd0001808023450019208008044750002808001cf01d100812c1eee98020008031c70047a8808a081eb51000f1480525c89500096080033d01025480121e9ba000020261bc000a70aa1800b0080065300ac48802215768c01be080036d1b284880042276a0005a08050ed00e544809e08970df00005080a208001670800371014ced01f6,
  0xc533ac001408006d3098d6480900c2c14004608003fb051cf0803c08000a3015b28807e0260ac022408110bd0029bc805e637ed8026c080186708a80080e803beb00014c241b8000a3dbcb40044c8555c0006080648500026080040802681060dc880380a6e58002808009f5002c5880de080031d0076d480120851b65000048808c02b0600066db4cb402d4080ac1500ac2c801a0815c130031d880de0806e170010b480be080f8cb000240805608007e100c94c801045f60c000e081dda1000268804208001af0235fc800a031d40001a080051101aaf4801602aea0006228e1b40108084dc5f0002b4807e080141b002ad080040804be900073880b414d4e001400800d01017620812646e824017208074e70003308002087bdeb0000dc800a0800071035868804808003f504fd2880b6080375d005674802e6da880002a08156bb00018c804208008290068288150826fc80116,
  0x479e4800a608a783d0000cc8026d563e0002e0c0a5c001e0800043094008805aceff6400a20860f010000f080b642c55401a223bfe003360804a8f02d9cc8008080215f083d4c801c269f640036152880001a08004090750ec80cc08018490168748052035c100018080016104fb60801a03742c000408000e508004d50376ed0050080860f00e00c802415da8c01e6080a4ed00023080ca06dcbc000607fa70000e7e6b2c00104e146400723a5810001a12193c002e080035b006d20800e0838ed50004dc81240b82cc0224706d8c001001b03c0008080006768952480f00817e97000af483700caf740128c9c7fc000a080010d06af20800c2c5d58003c0c12f00012080463d00c114806e08026ad0146f0807809792ed00002080840954980066291694004c328be4003205a5b000048a2bf80012,
  0x86420500005480480800f0d03f68480565bc6100034028908000c145290001448125800180803659003ec8808e087628300003c8002080091d9fe8e880787a9a38000601b82c004808001b1014d5c800a08011f5008e088026080438b004a5480d20800a67007b68805a08028bd0021a48028080038b030aec800c082daa30001a4806c0835a1f00027c802c0801bbf01987c803a0812ddf002418811c090f39f000010801c081b01f001f08804208002e3008a24800c080114701020c830608020a100c570803808000e508001a50c1c0104323eac44003a08003010800515007039003e08019a9041ee4802404f9ac000a08002cf0310b08014087ff15000028805ebbb4a40014080085130e0b4805e19d7a8006e0d24dc00280800d810760bc802008002650c7c7c802a080b62900081880341b5fa000060800a811d8ecc80540a9914001e0825cf9000570800608002dd1c6ca480d208000e302bd40802008162d1000380808a074a04017a,
  0x80006b0948b8800a6207b4003e7cb088004ed784e4005808003d703300c80480800191500c948048080035f004284803e0213d0008808001a3388ec0817408016db005358813408103bb0036b0802a080047f799804806006d3c4005408035dd031bf4801ed439680538254448001a081de8700185c800a0802047000fc0801e093a44100000c808a61ac700038080a021006c80800c0bd9e8000c080085f00c9708010080a2b300ced08032080246b00a21480600800233007c7c804c080cad9006e64802a08002510082e080324a4a240076080d7a10011d0805408c8f8100001880240a60e0003204345400040808f230007a481467c0f88019008000e519291881b808276fb000668807016cfc8005a0800b15013f8c808c74f50c00de095c2dd00001081f8080475d003400808813437000180800905962640800201dd44005eaa220000140369f8001c0d0ce0014a,
  0x2893c004002abf40006089d5f70000c0803608006bb1c51d480200804f2d02f42c809a0801d690020a0806808006fd0128508024080993b0006e8800a038904001208006d300ccf0809e01b6d400b292e830041a5e4c3400fc081bdc0032067160019c0802e0700c888820a022fd4003048e724007a0808d23000f4080120800ceb03877c800cb698940010080044f036f9c801e080031d0234d880143509800022080045d13200c802c12b6cc001e080096b0f98788018399d78000c065560001808025f7005e708090080013d08001f7019751007e07426400340801445001b6c802608e1e003a6084978300006c80480801f75097b5483480582fc027c0800167080017f178915001202f9e8002a575ea4000e080157f001ca880180805c09000538800a11b164003208000b3080031d020b410006081609f0000a480ba08010f106f2c08018171eb00018b8e220000c,
  0x35452c000c05014400780802a9d0c1694802803525c00ce08003b903978880fa379d1c005a08030d7004470801e08006075b3bb481a60804bdd0005d88060c849380024080004910dc20802e0812b230006cc800e043748005808cc27b0000488078080052f07b558801208008a501613480aa10bc10014208477b900006c808c043444020e0804207008bc8801a08013d52f0a64804e080042d0202a880e8080032b00925880180800ceb001bd88050029dc8001808003b3025d18802408019ab0022308048023e6000540a9ac800c40804ac5004290801e02360400720810747004e9080121d6d5400080802cb700143c801e672460036401a26800a2080002b080002f20ca25001801fc1400b00827b830002bc80fa08266a50004b081fe0800c8900594c806cd2f1d400e00684bc00120211d8000c1e9a00003c021068002e224b5c00320807c730009e8807e,
  0x82156f000e80822c08000fb0118388164080006508003a10572610028020a30000c2741e800380802d9d017b28801e0800095552c5c80101e1974007e08000bf0eec508036080089f03dbcc8008080521b00048480a00f92dc003208011fb002c90800608008270a8f2c801002762400da13a270007e3818d400460801307017028804805e4e800a4080262900295081f2b4f63403a8214fac0006106b50002e2f7eac000c080091da3c13481280806ebd004654800a0248e80042078b340018298d34008c080621d00ab4c805424fc140042080c56b0002c080240801bf70083c880283441d80078083dac90003d8803008027ef024828800c0819e910020408120266280007e084578700009c803e0812dbb00039882ac0835c53000070816e080029500c314800a080ffd9000b4080300c8ca0005a2e45ec002a0800d8b0425b8803e107c840118081d429000f9c8050,
  0x800cc700562c800a080d0690001688008080011b08004a3027cf90042535c840012202af0001202de740022602aa800240dd7c0002056e48000bedc326c00060463c8075208004810084c4803c0802e0301574c8016080154102ead08060080163d005eb0802a23f5bc006603c3300012080027742fc6c8020080222111619480240401b40046a5c288002c080135d06fec080240288980018081435d0035a88018621c580028080368f003f18801e047a0c002408002690834fc804424e53400300800aed00f17c805408000b504c90c801ed7e558004608002f5005f3480500800191d9822c800406ec64012e08085a9005cf8805a08008293fc58c81fe02c30802b621d79400ae08007db00fb70800291e5ec005861ca34000e188720002822fcb0001208001f708002570785dd000e0807ba90004f0806a080002908007ed056a550096080026503ca508008,
  0x80015d0b04088012dc328c00700801fe700ba3c815c0800a3d413bec80c80803c1f00cb5c81300800aa900cdbc80060852f0003609ec4c00920808b91000280800a08000b5281d248008081093d00016c80520801f0f0971588008019b980016080003b08000530407f5002c0802f45004954802408164f5002a9481740430fc00e818bdb4001295af00002401a7780018083693b000048810e08006fb40fdc482fa8b80180044b0921000120bf2fc000c1023d40082083f4ed0001b082a0080d235006690808a08006bb0111cc8026449710001e13a524000c30466400520446580008218b88008808000b5080010102629900020800d13002d8c8018636fd400b208832670000608138080004f871c5080aa0edf5c006001e85c018a2aacf8007e080107303b13c802c080006508002f90b56fd00108c71d4000e0aa548004e68d14c002e0800e950770408002,
  0x9c9ff000080801a2f0d23a08004080010d08002dd02aa6900320b9fec004c080022310259480f01aa06c007a080f517001928800c022e50003c4e99c800280802d71004788802a08010fd00b22c806e0800ddb010c58804c080a3510001e0819e0835dad0000e482903406fc00b814811c00140802a2500280c800a80f0b8001401f730007c080ae9d0036a8801e4d66040038080616f000f4481084800c40126080b9f90001d082b864e7c0002a11b3f4000408003b96e304c80061a7048001e08021e5000b04804a2af178005808010211043288020286c580010029478003c080556301158080442cd36800c4171b700042080030500e1b48048084420700041480120800ab51d6d4882d207dbb400f6061d180010ac26d8001a08031ed0088f4802a08006b9012500800a08055d9029c6480300adc64002a074628003c01a340017c,
  0x22800004208003e504671c81e202f1c80052ab549c01f432322402f41463ec00641c283400540493ec001208030df016a108026061454003a0801d7112e370801a084a9290001fc8036543250000aaccb9c002a080038b018df880200a8b98001c6d8990002c0b548b3000008801c08363af0004e080240c1ed8009c080026920d4e08068b3bf9000b40833f5b00012880a6081d6330000fc813a0806c59000da8806601ac0c009a02e5d80014080024108008bf0061c1001c3f1698004208184df0001d48020080d2f10006f4800a6f4050006ebc726c003a08039eb0620a0803e080433904a72c8070144a14015c082a6ad00047483921cbd780022080a1410008f4802008cc3190000648034080065503b16c803e198640005ed432140068080006b05d88c80fa0802e3702ebc080082b52f00030080efc30033b0801e0512b40052,
  0x803b9b000d4c804e0803c0d0016888012083575b00015480169c1608000c080033703d290803001d43000420806c5f0004a48078080bc5d0049a4800c0803d0d000ce480621b54a000dc080c3470001f8818cd613d000500f3a9000120801e2501aeac801ec2fb30009608003e5063c5c807055353c0122bd6680003a08004430be2b48026064dc00078162290000c021508003a21a944024c080019912db24802c492a54008a0800ae50df0c0801e051004008201fe000020074440001240917400282021640072160b7800f8086ca8011a0222bc01f21defa0001008142630027c0802c080028d05ae08800c0802bfd0005908022080115910e234800c080080f6a46f4801223139000140804f0901d66880520800095308a54c14432b14c009e0800d8700944080a80b6d500036671e6c00220802b690110408060,
  0x801625011640802a08de293000054800e08092570027d08178080074f0136e0800807a590005a08003470f901c802e08017e907f5c0808c09e11f90000088144082f4290002208186079fb401b6080007102b9a880de08039fb0177a4804e080246b05a55080ee057d44002a0801f1b00186080320807c69001d248028080013900c774800c40ae7400600b640c0090c7122c0084024f24001208242e90000a88012080008303bde4800c08016550f56c4801e02b59000bc01c5980058080177b024228803608032290375fc801208002f90a7e6880120c55d400d2825b70003209546e100001c8022dc3308003e0800ac10432bc803a080156702e398803008000a702e518808a72717c0068034e1c0034080c1cd00071480060800125034f80800e14a07c00220881127000060807e0c6aec01f208014e30018c0806e0a4794022c18e8ec01d6100003508000710c9be1000409dc680002,
  0xfbc9400ba080317f081378803c08204bb0000c0803e52b46c000a01ac700012c0314400020815d85000208805208003f10062dc8056a67ff800f40806863000c90803e02a2e4001cd6233c002408031db003f3c805c049bec0016154710001a2330bc03900dd6e403d2080013308001f7020c69005401e6b0012008013ed1ed7f0805e08023ad00db84802cae4244001825686400100800985179bbc800c090d44004e0f655800063904bc00780833631000624804e08000250f2a6080aa080240b0da074803a0800d2d126678801899ad8800060b0f04003608063170024f08018080083f00d740801e467a2400660660a8006c6c1e600050434d40009a1374cc006608e5c0008a0853f9b00024c806c080107b001284808603060800360822a6b0002a48052080077317c028808a0800e2700a7348048080003b07f0bc802a,
  0x800fef0259748014775a0c00040800dd5008ff4805a080035f2fd21081281499600108080157f00577085fa85822400a208000b53f4328801c08001910edba0803605b77c001208000bf339ff0809008005cfbf1db080060836c5f000294800e0b91880028080082736b08880240800071054ab08032080004708002b324ad75003a0802795000738803e89775400762f6f10002c080c5a1000508801c08163c7000d208030081883b002640803c29e6c800787f30980042466d7c00ba0800199079fe08002035594001608003c70c4f5080140802d61000c38800a0324cc00ba0a7d00003021e9a000980606d0000420e1b800120aed5c000c0800a6100324c808602c9e001f81ece30064c0800f4736d1b8804a084f1ab0003748016057af8004e33519c0050034ffc000404839c000802a184005a08006a13ffc508040088633b0000308012,
  0x9da78004c29c9d00230080083f0052d0802209a96ff00000c80084e1f34003009bdb970000148028145f8c004a46277800f002142801201fd04804f6049eb4001208000a70a23788014cd12c0002804191000480806b93020220801a01af6c0024080715d0002b480400800199022914800ecce518006a0800821005c34807408077b900052c800a08003b30989e8800e08006a11ba8d48010081dcd50001148042080020b0447788012086b69900018c80500801a11126cdc80ac0817233002ae480320a6ec800700800d0106034881740801247002af0835c0800db7069ef88268080006d14011880da188e3c004248cdf0003003b7d000580802b5500ae608026080146b073ea48024081370b000214802ebfc070006c0803b2d01a2088018080026b21eb088012080001d08002590cd2e5003e080c51b0031288088025ea80002020e040034080006508001a32510650092040828006a,
  0x800685021e8080d03b8e60001a0af9b4077465d02c001e08001190170d8801623d0540012080a49300217880660801f0f02dc54806812896c002a313198001223cb1c002e080535d008f58800627c66c002a080035b08006d9006739004e080b76d000e4c802608012af055880800c7c143800542bfe40003008023e307f7208006088e0e70000948034087e7a900003c805a0800f531adee880a2165474000c5c7f540038080316d057e5480160903c000743dc108016e08043e70072ac808a080306700d988802407fca000100dd100003836b41000f40d2c4800680800755013528802a4d34c4019088a52c002a08f01330000308348080061f623e80802409133350000488098080029343b1d880229b8d1c005465b014002a081333d000bb8800e8c9ce401260803a8706c460802e0806a9100c354800e0246b800220814db5000abc803e,
  0x174a540052080028101bd8080960dbc3c005a02be60001a023794005426ed6c00429363400004022c380042080b26d00065480ea0803d2100b0a080440878457000038800a27762c006207cd800202473f0402fc0abee40066080003b209338800a080f3670004ec80364f5558007e080164510f5cc801e220b000012081836d00105c80380261940240144e5c0084080127102186c801c080285d012ffc802a0402d80020080045d02a3e8803a080dea700192c802a24be5000502821d000360882ccd00013c8016080006d07a418803c080380b0014a0801e080006737ca94804808173210000fc800208008410515f0802e080161b00963c8030082fe61000084803608004c70358c8801e08030a90356dc801a0802903002f18802e0a121400426cb35800aa0801ab1076c3c80665ef648003a1e387c003208bbba30000a080d663db6c001a,
  0x424a40066080016f08001fd029d61004a11d68c0060080642b0006a4800a08019490036d8809e0804b3b001264800a080045d044d788006098fc4006013a2a40054834954008a08007790a58a0824208004a3282d6483be08000c108000fb067e6100180808edb004890808a6cbde4000e62ea0000a008008e9006fc08038064730000408087c500d158805008046c70010e8806a0800593004f74803608f8dd9000048802616ad4400060a4f307000010809a0808ebd0019bc80b60bf0f0004c08001850fe0888012088d935000054800e01fd78006c0801597000dc08054a16b8800b808016150d06c88068026878019813dd2800126914fc00640800049080f64801453d6f4004810b1ac000a17f430001e03276c003ea48478014a8a259401b40408240096028a70007808068d7001da080ae081f6c000208003352b33c0800a022b840044,
  0xc25698003e04aac4005a202da8001835a3c80018026a58004008001fd04ab3883440302b000cc0436a800640a4fd00140657c1000e424e84802ac35821000280805c09000a8080380806efb016d50800474c8080014080010d0a19608004080051b01b1c8800e0800679002434801c08005c9184b9c804a0a589000d008532b1000030805c08000f10b9d68805e342234000c08003290052bc801806c42c003c08006f1009924801a01cf48004e04a2ac00040800115056904802a14d4b0001e0805297002c04801a0359800346080035f1e4b9c80983b464c002a088aea7000110804c2367d801ee2ece8c01fe08010c117f60080060306bc00100940ec700002480060800fef00e44880120b7fcc00b4028fec003e0800a1301b1c080340b2a280020080d7150001d8804e08001d3b1244c804c7002fc003c,
  0x19ff5c00ba08004eb145a1080d408022bd000d488352080032b13ffec822a080069d050110806a0821e590000b480780866cd900003c80121466e8000cc1c5f0000e08068ff007f348012080106900eb708034513be80044032ec00172acc6d400320804d51000598803c08006a100d10080e40afb68001676c11c000c100002f20b0bcc00806295c00161ab6c8000e027734001008039b30084cc80d2080009708001c103b1d900628cee6400120800071086830810808001c90161e0811208003970207cc802c0810a2d000a9c80100805a11004cbc8024046b6c002608090df00365080e401b878001c08077a70007508162080a5c100098484862e6da000f00d4d0000140800269081358800c0813ef1001c40804608031c7002784801a08010fd14f2008022080035939f90c800884b23c00763aecc00014057478006491b3f0000206d9ac009657efe0001c,
  0xb74000030080032b014d208040082869d00006082ca0803ee70007748408080bf9300012c80084da44c00480800d3f007db48022d56dc80026025d2c003a0806e150055c8808a080295d022ecc828408a60ab00001c80101cdea40002081400b0001b8802a0804e5f005344801c08001b706543c800e2591b000360197240034ca68cc000805138c0096080042507b0e080240802c9f026dc8801008006a3003318800e0874dbb0000bc804608001372a4a108060081de790000f0805408002594aa2588122486d3c04060805afb002e98800e12a1bc005e0800eef6a0d40804e0d60ec00c00800d0f1294d480d4133d6c00ea280858025280a5a4006004fbd4001008016db04c77c803808018df008674803a08007b57557c08060830580000808010f1001790802408842ff000098801608003c7566bd48012080016f01c518800202605c001613af58000c081741d000ab080c6,
  0x80c18100a1688184063de000ce151a9c00040801bf7001ac480900b0b5c000809caaf10000148046080069d002940801808001cf0679b0802c080175d002438808808021b30037688054080025f7a478081460200ec02f808000a7068d84813a0813c0f0001d08004122fe8005c08e02f1000010803a10000b3382914800c08005db02fd0c8008c3915400a2080d96f004570807808008ef31570082262140d40054091a4c0020080051b1b59a4803002509c00c409e946900000c8050080152921c1e4801e019778003a08001eb00d4dc8006085e129000048801e080067f010a1c80f02fe614003c0d6ecc0032109970004c62e2a8001208038e3001e0c801417171c001003e7e400b4ad54dc008c08009d9005e1c8036080110b001b20817a025c4c008a02e598004c0800035080003dae5701000e4a0e3c000a0800a61095370801ac14ffc00280816a2d00045c8026,
  0x8004eb00a214801009643a500002480320fb74000820800e7504d484807231e768003207d36c00340feae4013a08004c100396881545fd2d0002008003970041f0801218175400c008031c305300c801e053b100004080093500748880782589480024091f500018080b22d0002a0801a087a27500017c801e1e3d90000434b73800080801fff0d1458801e081365b0001dc8006597730000a0800b2300153c8020058ebc001c824334018808008415cd2e4816c0806b0f00027c80060832f1b0000f080205311d000d253831c0132045bd8027a086a00f0001bc802a080028300978080065d5ebc001e080025106c9a880322f07ec007c0488c4001a042068000c79b650005a0817065002b0481060a707000860801d710090d480060813e310003c8801e08003710b18bc801019ef24000c02ab94006e03f5f80120,
  0x804c4b0011f8808405c890003408121750017b8803008003350131e880120800b037cba1480023a30a0000c080010100f3f8801e0808ad70001e4800a080dc3f005b388072a47ec4003602d13800665c29bc012c0800e3500bed4815008133e7000b04804a080010d01efb0801e153d7c003a0800b470775e0805a07f674008c27330401b43f228c001e083f87100015080720801f97006e4c80f0080293f04c2cc812093d17c018810b19400060806e95016750807808008e90026e080360813d9b003b3c80ba97d000006608010510084bc80961aebb80048078e4800a22ff52400d60f0cd800420801a110018b48096048ca80036034be40018080046300dadc813e0828687000b40819e0c6384000e08103ed0001e8806408000c703de6080cc080055d009258833c12bf10004a080aeb90023d480780cb71c003c08014210b6c54807827389c0030,
  0x2c294003c0586e4001e0805a85007ff0804e080af4300349480300808ee7000bd48084081c45f000adc805a0802905000d48801e267a3c0022b22a68008007d6a80006081db15000704807008136bd0002948276a2e5e0000848287000660808ef70001f4800a0564f0001802d18000860ea91c008e0354a8001e0250440384080bc230002948026147278002e2f0b4400080beb3f100000480ca080021d1301b880c619d8ec000c01c6d400260800e1d00c908800c0896a27000040809c0732f800180800fb53c5b28805e080037117d3fc80320800bc301a588804c5b12e00044082baf5000838810c0800b8d04920080e4bdc318010408327e300017081ba0df41c006e080003d08002510ddea1004e085662900003480360b2dadf000008802a02e88c00601708f400d2080005308001990a2b2101560724e401480800ac100a71c804473c14400a2,
  0x80035f025d8c801e1bb72800c604947400c4062f7c00a402fb6c026e01e2d002100800065080008b02871100fe0800e71001c2480640800fb50058a48008bf3d1c000c08467ff000044805808003a9003cb48014080067f003e448028080150518072c80261271f00028080025720004081b8a10050006a18e9dc001a1551080066b7fa4c001c0802e0d00e754808c08003711633ac80181612ac00120801b3b0129b8800a0803b9f000b4c80a203ff0000080801c1301def0806053087000cc08007d30090b8813e273ea400a0203514000e080092f008e40802e0ddf04006603d128003c08012bf042d2082722d307c029e9fcf00007208000fb0337ec803e0800e5700ec60805a0f557c001c08008f908a1a480840804d3300c00c8018b9bf8c001a0805921003b08804c0807303015810802c0814def0009088042080136918accc80d008335d70002f48068,
  0x80293f014ff8800657e8c4000c04b77c006a08001192080b080a20801a930033cc8008080078d1343e4803c08000fb0800209038f5d004014df5400241cbf54001e0a05600036080283d0d0eb48056080115f0061e880249fe8000072080b5ab00091c809c08039a700ab9480f4080bd0d00570c8138080028d00e40c8066174cc0010a5629dc002a0802a6b0008988174080152b05923081965cf13c0002d6c040002202339400620800503010468800634ff3c004612c72000060804e67000fcc805aa255e000623ae944004e08389c50002808034265a28003c0810d630011a08048520b9001220812f4900376c840c30942c00480801d6900b304802a08011ab1e3ab080563ea31400765c1438002c081a9030000e0800a080345502456480323b4f580052079f74004a09ebe9d0000108004080da71000a388032080183b19214c801c0a83540104,
  0x801b55001bb4808470bf0c01b208003290118d880f6080bdd10001cc80cc080257300406482d6080029505fc08800407e6c0003608000c70a2b1c80064f6ff8005a083c1c90000e480325fbaf000180804ffd0062808022080141b0092dc8012bab9b8009608002a53c1cd4801e08001370220b0803e02e18c00dc0815f290007748434080276d000efc802a08002410ae740803a080172311d8dc8024080038f01ee1c80240d0c14004401d50c0130081dee700177c80c80810c3d00069481fc081acdd002184803608001b10ead20801e10488c006e02b918002449e080001e08001cd67c7bc80046a85dc007e08000b30adac080180801c8d0ada9080140461780076080161b0031a480140832e0900023c803a08008f952a76080120810213000354801e08001cf34f2008078080236b018c3080140800a852b6978800c1024d00424080184901132880e00800e090052b8827a0802ba5058eb4802a080015b0800371013381002c,
  0x800ffb00137480da080119b000d58821616d4f4024082bc74016e08029ed0011b08030082bb07000bb080ba080ce7b003dfc80040808c1d00050480060801dc5002c2880f008003370276a8802ac08fdc001e129be8002a08000c705099481380802c0f00180c80120800bb745ec7080066753e400182f4bdc00081779c4000a0800c73009e70803c08006df020418801408009d9005ff0800408106af0001088044080043f09140080a0122ac000120801709000bf4805408005930032048054080b7c1000204801e1c533001dc033e1801a8d755d8008601bb2c0064080dbcb0009b480480800185080020b013a0500964d48e8002c0e1a60007001fa40007808005bf005af08050080068325eef0801e384eec001e3ea1e8001608000c11e60e48002289348003a0dba14001e0809ba1000a38804204c65c00020f9bf0005a0800fd10a12fc800408003130b9d248018,
  0x819c3700011880340800e3b0b91c08012080183b0092048066625530002a01d364006078fbf4024208b7865000058803619a0bc0262be2318012c08005290046b081b808038cf00044080067404a4001608000ad128b08801208000ef7c3f74801409ff5c000a0805b4b001788801a2c96b40030cedb2c00460ed3a8011611b80400ae080326b0061008010080010d09a1a0814408001d3044f28800e0811aa100307482a412e2bc015ed4f5d800100800167047748801451abd0006608017d500460480be2159b8026c18b330002e0800bc30ad724803805801c001ca6713c0060052c2c00200a715c004e0800185028630800608018d901a5b4808808038a700263480122493900050c4bf50002a07ea540036080086901f250807c06eb080006080146f0053dc8044080080f03bfbc80dcac161c0020497c0c0100,
  0x80bee50076ec807e781938003c0801997000cf080920815f53001f34810e08001af329710807c2e51c80020080064d197558807c0f516000080814801000df0803c3d4f18002e0800ddb018444806e080008927e6e080660751fc00ca0803a13002ac0804e08063050005dc8140298204032e0801b370090a88182084dae300008c80dc03348c000e1ae8d0002e08000ad4e79748062080032b091fd0808e033c0c00c2022c10000608010c10288ac802a080074b0025f0805a08c0953000044802e024e40000e02dbfc001e08917150000e8806408001af64d6a0803208009f5103ec4800c3eed6c009adaded0004a08062dd006a0c80420800445d3a2188036080417705a20c80765c8c80001e0801543152ebc800c2b31ac00500854da900031480de2fdf1001ea099526300000c802c080050303631480640800419032d6c801404150c0054026ca401ba08027350020288038,
  0x16083c000c08000e32e1d9c8006080064d3d4f40802008011ab000c80803c0803e810039f8801808290cf0000f88012080028312314c800a0802fed0293a08056042ab4004c18486c00440ab584002e0823545000108803c0802a5f01050080e6081a95d0002cc809a0800679023400802a73230c015c188f340138080052702060481a4059a6c00380800a1f001f5480481a4b2401063b53b000ba08045bb0024cc80321ae98800221e6c9c0062080176300ad50805a0802f45000694803c0800dc7156dc4801e0e3bd80064033a20007408030d1000788802208017b9002c7c80ba08011d7000d8080200843a5f0001408072080b567000ddc807e2e982000be085038300003c80de0800841008d7881c20ad34c02a008285350000e480500dbbbc00124ddfe000160800647556404803808017a501a48c80903176b400880800043080038f05f76d0012146c10002401eaf80012,
  0x8001df0402a08016080253d0295a4806808040bd01e69480a00802aeb0170f4803608006f75e2198801e444e34000e047920000c080259d004ce8809a099aa9500000c800c08019311dc7fc805a03df6800c801c77800b2081a165000144866e1e1d68009a0801a6b0b3d5481100562840016080067f028a5880120800d69011ae48080188e94000408011a718bfac8032119c08003a065acc001209349470000308002259c8400220805c1d00a338801a080935500062c8090a00ffc001c06c29400840804bad005afc800e01abd8007242d8ec00100800a3100a89c80aa08079af00068080be54d9ec010404a564018626fb90019c047ce8021e121294012a0803f0b007b48801207f20c00b40800a67330b6480b408001c101dbec80c8080156500461c80c0b697340016046338000208037f700a5f4804008014b11f680c801e01a118002a,
  0x1d770004c01ed680032bd8984000608046e500cb988012062cec004606502800a4701f30008a08012470817f480120801ef7014158809c08cf80016c1f855805a29fd724007808004810036ec8016a6b6d8000c02cfd000120806d73001794806608001af0800269023f4100a4081e9910012c880e8080025102c80880540801c27011b80803c0800061080006d72faf9000608021d7127bcc8026080075500575080160404ac0044080fe270042ec8046133650000e08006410dc72c805a0855927000160802a03c8240006080027700d840802aafa3a40096027ac0002e15a14c005c1faaa4009a08002e70792a8851808186530019d8821c08004e1003e908004030348015608007c969f954800808000fb08003fd0142ad0024080079d00ec3c800608002f9018a48804008001d3057d68802a08017e101494c80023b2b2000103d65000018833e50001a03fbcc001e,
  0xadfb80012081bfef000a5c80600800d8103a4dc803e019ca8003c081a2810000a0813e019f94000a4bafb000200802ba90a7030800a0819907000654800e0801e010071e0801ea12364000a0800133080044902b8f100d20309fc000623226000cc08019b10d2738800e4f76fc000a01a8c800d809a750b000018824025ca88032a0eaf2401b008004d506e1b4801e1fc7e800260803ff1024d24801208035510004b880361bab74003c0802351001f2480d208002f5266300804208008e916feac807020000077d4f9c80841a297400920809a4f00fd90807e03376c001e0800e27281948803608062d700109c800c080118d081344801c0800abd327e34803e080010102d500802a01c7e4000c203dc4002e068718000c029ee000080801c09001270809608004933c46b4802a08016c306ddf0806c080052f0184e880521c7b44003802ddcc00041cf71c0056,
  0xb180a400ba049670002e080022dc1d4b4802a080009508006cd01c8c10006082bd4d0002dc803c02bb84001e0800071092a008024be4c88001870930800020805617009efc80c60805d6d01043880180810f0d000128800c080032900a330803a2c7f0c001e08076c300030080300385e000a8080211310557080f20dada4042608001cf045fe080ba3e2e0400104ce11400320b57f800360557b40022024c18002001c4680042080023b10fe8c8058042e1c0122080189d003740808808006179454b0800689edc40018085781d000054803c68196c00e08bbca40016db64b00012027ad4000e030850008e08136b10000cc80c6082cc170006d88032080018d04a1bc81d2067fe005220c9b7c0050080089b004334801e0800b11bed5008058080004732b95080260800251007a9c80520800241009f60802c08085db00e5e8800608046c70093448022,
  0x1c1b9c011208007f7ac70a0800c26c3e800121000065b065ec80020812f310019a0805e08000950936e4804abe0c900018417c2004ba08542dd00006c8014081fdf3000074803a111930000218a0040064080029303b43c800208024cb04a800806c080465d0089d880120259f4000c02985400700800425061884802c0800a1f006574811e080f067000198801a0801367001b9480160800607005bf8803008183f5000258802a2b9d34006c02e5cc00320b62d801360801693136d3480480aab1400a84f9e6c008409e88c0026045038012a070c8c005601ee480060080009d058d1884060483b4003645261000263852ec002a050450001e06c9dc00b201aeb0001e0803f65000aec800242b09000101a4e10001e080815f0057e4803e224858002a08024fb000704803c0284fc003608017b3084f4082ee,
  0x8074b9001440821034e72004505eb480000608174fb0000b480328892d0001e499684006c0804e2b0090a4807eae1c000028080023b2f3f1080080800a9700ad6080a87409f000840568280024432d0000a203dd9c000c08008bf00d1cc804c08013c000e0802b4f000b50800c080944f00be18806c133a0000e8082b8f10000908042081c9f90001a480c00faecc002408018d70031d481aa08000c712a950817008c929900007081cc080490d0004c8800808004cfc4f83881060801319005ea4801a081f2cb00137880360cca3c000608001b700c290805e08002770086dc80620802b8d001c70800a0d7fdc0030af35cc0098080025700a15481bc0f00f401bc0814b850006c48018389df400780c94e4000a0e4ac8003034ad780078875208004e05c24400ea01b2e8003008009f7014c5880440bd620000a08003977abbcc8344,
  0x8032b7092298808a0801c2b00708c802a264c600018019bf0002c04f7c800b8080158f16a9e8809e08001a30414ec802acd9d38002a08003a9131c8480a6080008901f7e8800c080156b0031e08006080013700faec8194080346d012d6c80a606c0600002254d74002207cde8001803bb38005a025e6c000619e70800ce0805b1f00238c801c0561240020080f11b000154802208359ff000330807408087dd00543880820800529021624821208000350a190080d008000470e62e08140080023900f8e080660801327000c1c805203d710002025b5b0006ca32e78008e0217ec00126114180026080247f002e5480360801d3f01076080123f547400b2080024b635268800c08000e50216c0806608019cf0a703480fe0807dcb001958806a4c50fc0008080035900ef148012554650003408007d30e5c0880145466a000a00804ad501afa0804e0803a2b00065480a2,
  0x120f3804f208123dd00035c8004082f4dd0000cc8024080077300a794802a080046900fcc0803808011450094d080164ef8f4000c0800427041214803c0802735019c2c8074081cb710001e48010038994000608000670800107029401002c08001190234c8800a080092304236c80240867b1900003c8012041bf800740802203001640804608000bf0800481014e8d00600800371074e1480fc045a1400de019ec00026ad7db4003a3d4280001e0800cbb007e54800e080ac5b00081880280805dd30012a8804a0800097121c1c80720803acd00176080947c2e280066080162500609c80380801d5d00444482d602e210018a084d04500015c8248117f64000608008ef002660800c0805d5b004f8880d603ea5400180bf544007225fb780002054e14002e0800595c2b1b8801408004c1472340801e047c84001c08005cb00333c8048080227f01a874809e0847f8900010080d80800977006530807c17c1780048,
  0x800b1566e574808c3044d4009422bd44010a01e9e801742e757000340800d1f003708804e080009d01926c805a052788001808b9f800541734c0003e0958a19000014804616ae680080080aae9000818802808008f9003e88802a0803d73033edc803001a85c001e0801025024708803208017cb0259e48010080526d001e9c802405baf400269d2da0000625def4001e08008270466588076031cbc000635f6a0052a08319c70000648018080027722d264801208113ef002d08806008064c10005a883900800f43009538802232de7c00180a787a900000c800e08c9480052644814001808002579f7a4c803c08011c500159c800c710dcc00260cc2d8001e1b1d4400182a0ed4008e022770002408191dd000ac880680272f800040800b89002790802a10e294001208000610598c8802403441000063aa46c000e,
  0x80694f000384801811b3d400b0080c29300044c801c0719ac0018080481300720c80020e545000240b73680058acfe78009c01e48000964caf64009208005f3cfb2f080180803ee102780080e208001c12845ec802a0801a2d024fd8807e0801d87001254810808a737b000024809c17c01c047a0800e351fe8d08132080010d08001190177b5001e08000c5017bb080504082b0001e08009f70148ac802a080020b0bc4a0805ad035940012a5bf680030081c2c7000088806608000a30ac684800a080416b001158800c1516500038c313c0002208006d9004f2c810a079f88002a1bbc3c0084033544001c08004c16b64e4801208001f35ca6f0803808006f70356c08060080005908000a7236901000a180204005c3bd22c008a2595e00120080057700ce6081c608010c900153c806e0800e09221a888028055b78005c080303b01bd1080cc08b0fff00003880484da8c8005e,
  0x80715d0022c080ae08113810005d4806404197c00600392dc0006025410008008004193b1170801c08000c708002e3076f99000e0800f2900ad748022080160f000e5880840e0b50004408000fb080015104952901300aebe802a808024bb0010488016080c6230077f4801a0800871018a8880120e9fcc00180803f3d001354803004dbfc000a080138b39bbb0801289b29c00ea08000adc185e881a602c82400460800445289080801e7f995c008c08034450398cc82ce08008ef5bbdb08014080039701827880120800ffb00f94c801c2e4fc4005c08002cf080040f011135005a11c56000ee0801ad700200480a23e9b80018810925001e6368aa4005ad625b000480802cad0064a0801c5a433800483eabe80066033384006c0800f590066e480120800a9f2387d0801812f42000620d9ae4003ad94c8800140208c0002a37a30c004e0867700052,
  0x80074b006eb88006089d3c00200829c0f00038c808a39a3280018080009d080010710d369001c08010e7022b30802a0f2a0c000e080d1950009a0803408018430025f8801e4d6e44000c080267b019ee4801ebe954800fc08008412199308008081481300092080d89d6810007208a8ec017e080099b005df0800e08000ad0210bc848c01f91c0028024c6c002607ee000018082853d0000b08082083439f000054800634a1c0004e0ebb240156080002908000e31251d900783a0cc8002603f6bc00060765b000100800557122370800cd8ade8001e0800565062d2480080800f6b2e46cc808a08000b3080031301e249002e100000d1f92b4806e0805189002ea081f2081a5eb00011c802a019df8001c0800fd301269080064cef84003c0803bcb000714801a0be76800d60802d710062f4801a044788002407ed1000ac08001af036ac882ba089b0c008208002950099c08080,
  0x8000e90800449031a8101cc08299801e80800ad9007eb88154080001d110c10808c0802f0b061468805215b004002a4e92a00054080afcf00082880240493b0004a08002dd080030100fe5d002220aee800201d51d8002408050c9001c7080120804ce701c5c48028081b4330005348048080134f001b6c806c63498c002a14dde00314080913d000238802a88fe140232080395b000c008060055ec0000608009c72c2dac8038c00224003408149a50002c4801408006a1006184801e0840297000038804201d9a40010080062b26bfbc803002b794001a08020e7001240801608000c548eb448026c6df2800465c63dc001408000e3032fe48016080164513f5d88018080947b002b38800808116f3003b98808e08008050028a480386965a4008e02568000980800bb7046bb083c60b85ec03cccb91bc00161e9c000030387ba00030080018504e840801e01d9ac0036,
  0x80153729c9e08034080cb090004c88104480230001259560400c608a200000403d1b8003c080004f4225808042236e8c02d83a5b3c00fa080f82d005c88807a0811e7300042480220801feb002a60804e080166d09b61c809c04b054000e068690000cbd320800420370dc00ea2705c0004234fae40052b32a8801280834580040101a48006063bd180014080065308db6080460342fc007e08080ad0005b880ce0283340036029e10000a08006a10064bc803601b39002ac7bfdc8021c082f7cb0000c080c008008f900ad408060080090713bf00800e0800a7537a47c802408005ad004fc48018083fd0d0003a48046177ba000420800167053b748020045674000c075b54012608002f9badf1880ae08d1b9d00004482040805293000f44804208012410031708004080069d036f7880063dc8b400060804b1f0044708098,
  0x153d6400400800821a1baf48042080007102307080900778b0006e61f99400dc33396c00fc08c5bc9000024827c2e179c000e041db0000a080042d0461dc806e34d80000a00f4140004e1fff8c00b6b37bd8004c1c7be000446ef3080016023eec003e081fe49000950801e080eaeb00019c800c05bf0c003c08b0bbd0000bc81500815677000104813808001af7c682c80dc7fcaac00440803373003ebc826e0800301009d38832008001c120b108803a0714e400ae080555100040880244592a0003e0802d3b001364800a0800161127830801a356054000a0800db7005568800e080136d000ca480240b023c002a08b6789000050801c0800167016578800608004ff6dc5e4804a0804c8d0110c8802ec45ec4006021663c009e08001b707c96080be0dba8c015e08003b9013b38804c08046e50029d080ba080033b037a64801208000e901c428802c,
  0x7037ac0062cf26b0012c0b07c8004c08050a1004680803608023c9005bbc8006080cee70008b88054087c921000060804e08020ef00146480200818011000674803a080ae8f0002d0803c8c1e2800cc0815c8b0015008248080024100b7d081f002a330002c08308ab0000b880480e2f18000a0800a970c30b4803601b078001ecd587c009e078130006c1fe66800700803e290004f8800c080050b01722081b6080a86d002bec80600d47840056c4f198009c06c7f000580803c89033d20802a08011a100963c802022f954002a0814e090025d8804c080074b0045608020144b6003520810409001aac818e2e81a0018608002b3091ba4800a080303700ca80800e0b9aec0024081d5d50003d4801c10f95c0066126588000e081cb19001654801808002a5080a8c801012579c000806193400b2080f35b0008e880440800f6b00e410815a0802c41030f3c80a4,
  0x801a05000f1480160806b23006750804e080af4f0083f480e0099de401ae080b705008478824c08022ed0009c080240800175080061f01a179002a080214f002db48026044ab800045dbfd0000878dfc001560806109009fac803c02be14003c97427c001c08003b30223bc80a2080004309d728800616e1d4000e0800b65a68680804c0803c170395e880322ee34c000c08008e1056cfc80120803c35014e28806608000bf0afba4808e0200a000625f24cc01440800047447704848c080046900881c81ec79cb4c00520801c3d09eb80806e0db4dc00ee79a658005a080060d008afc805c0801b4104b10c801e0800409052e20801c0801aff1e8958800c0d5090001208006d915b88c8008082a69100041c801647a09000122eca1c001e02d3f0005a4f26cc000c0425f40002080ded1002a40801e080a74500089c80160800281263958801e188ebc0038080078b011c74807c,
  0x253c180004080048100d4a0801e2ac42c0008081695700044c803c081a25d00008c801c08004450a3194800e083f431000188808e080189d014c34800e0805a2f003f508004084086d00019880620e6f14002208199370006c08056082ceab00008c8028081975f0000b4804e0808f59002b688066080004f08000a309a77d00780c2d6c00860807aa5000ce0809008000d3113a408016086774500003c81040820a01000dfc81c060275401da080023304ccc881280812adf00056881cc0226b001763d71d4001c0444e4004a0800611002fd8802e76005c000c08001a508001af0211d500082c38b400125152f000343be458007208007e1b32854801409d6040090081ef770001648006676910004e0805a1100adb4802a053000002408009fd0e99f88034896850009808012cd31f76081721c5e340152080010f08002ab040839004e01b83c009a080144500ab4880900891a090000488014085e1bf00008080a2,
  0xc81380030080032ba8ff6880d20802285000a1c80120854af9000050800a0229d40032080017f080038b00b7e901022629dc00180801bc5001a74818c080119b072dfc81e401cf7404160801e490042288168080013702e2f8800c080002f08000b5daf6b1001e081bef3001cac807806269c004008021d7066d5c8050218c74007e02f3c8003a0971c4002a0803a4b06c0c0800c02bed80020029f380028224bc8001808010f3344e38800c081e75700087080320823737000104801609dec0003c211488003c08001d3381f9080060589a400060805a17000a088060080002f07e018801e0e51dc000e080008b08002e7042f21005e080062b00dadc80420800e7d00132080c609c474001221363000020340cc002a0338980076a18a0400260806b590091a0813008001390e994080e018bd800804080067f797318800a0800647074acc806c888714000c08c2bc0026,
  0x80063d0800761002719001e0ab2d5500000c801408006df02e36c80100812d7300410480560954f80036b780240024082faef0003a4801881f05c007208002394d3900801c08001f30800241046b19007a20016401560d9df802620800c6d00174c803c080253d038ab4803208010a321c5688046b900c4009e0800d1f003c4080e2ccad640006080102b092a30839c08072d70096a8801e0f0714000e0275e00024a546b800c048aa08003c080422900082080180805c4b023e30800a080319f03f5dc8014020054003a0806c970002408012080146b001b6c8066081cdf30001508038aff42000960887b350000748172061410015008246430002708026083ba6d0000948030cea0f400fa08001df03fcf0801e08004250853a4801418865c00820800c891243c880362a848400063a287000b408028750262c8804a08185ef00022c802208004bd967110809205efb40024080eab9001e8c8036,
  0xa03b8007808001b101b848804c0f19e0013a1711cc0418080012506d34480120801a1700b0e8802c080144d00cc80814a01a6140028081ecaf0001d4801a0801b3b030788801e056c5400040802cff00638480020e0da0006a1184c4008a08108230016c8801817eed8001a1b9184000a0680400020083527f000280804e081374b000184806a08006df087270802408001fd197148802602684c01600845c3500021c81048f0354019008259e10008348450080121d0098dc80aa1c7620000406c618003892d50800060bd704006c08064db000e5c805a0832d950000b0801e08003010b170c800a2f3c40000202c25400220c40980068080179500dd48808204a964000208002570687e08094056c280072080d3fd00060c800208229c700007080104e95d0006c081d527001908803e044ad4003a08063b300649880140800517038c008004,
  0x35fda0002a080899500f8848018080121f001abc801c1daa8c0032080044581350080280805917000b10801a11197c002808004635f9e74800c0800eef001dc48036083bdb30005b880060800d4f002544801e08009a305f8208030231300009c0231a8000669bbbc007808000719648e4808c19768400280804025000d5c8050080052f012994800403a2fc001e08022f70b3e80804e498fe400600801feb02055c802a0800bf509e2508030080188504edb0808c1000065b9a62880cc62bac00492bd72a4028c07e2c400687dc0b4006a0802d1d0022e08054080dd17001578801808016c300d7b88066036624000e083f6490001608082162414000608001070134d0803630f21c009008005f30a5624802408128cb00185480140dc7240024528afc00361487e0000408078590007388080a00028008a020504023e080089b1dec688020297f880030,
  0x800f47007f8c80a2080069d00465080720879e402ae02dcd0005803ae0001c20264cc02b8020cf4006034713c00200804c67000394800c24833c00043010d4001a0326480010080179b063b28806808008e903e1f8806408000c5239a00800e89e58c002e081449d0003a8806e080045d02682480120ad788000c080145932bed08022035e8c0078201474007a08000619b3d688030024aa8000c0800edb0025d08016080048b064e6c80560800b650157a8800604631c00120a41e80024295e8000420803acd0013cc802e080736100a3208032032f8c00720803d6f05204881b601ca140192038c780144080011b08006cd00c7c1040295fb040046080055710b9f0801a08023090395bc804608003df0eb5f080ae084193f00027c80060802ed3057a08801211d444005412420c0024cf480c002001e53c007c080041b003894800e,
  0x8007ed71c5c883904c7478001e028bfc00140838e1b0000bc804e08001610f6068800408fd04f000030801a08a854005808004e1014ea4803e0819e0d0005f0800c080b61b000ba8801c083488f0001e0805c08029ab0c2818800a081acef0006e48014080510700a41480120ab5680076045edc00208694bc000c02935c00fcd77e84000a1640e8003c23184000680250f0003408117ad0007f88008080010f080040f02691900520667ec00fe059278016e2a3b54013e08a088300008084c809e395b0000108010080305500aad0803608009fd05cd0c803202bf00004e036a24003608095890005488054080551b0140308010080ba25000810800808041ab001b2080460801c451b2b44801e01e8b800b608002c502c3148004080034700917480200800d6901052c80820801e07045ba0803c0fd3680036081962b0005c48042080cb99003048803e02309c004c0c3a440078,
  0x89498d00011480d20802db5010ff88030083fe6b000078800829705800160800ce50021fc804e08009eb0027308032032fd4002a08002d79fc068801c0800293006120800c08000ad08006d901df890014080a2b3000be0802a09974c005a0818307001058804601d5a400060e49c000660800d010302dc803c4462a4003208005f3016058803a080120d49d574800e08018ad01338881560690d4007c09af11d00000c823008145450002fc81ce4ff448019e0800265080089f0075dd026805a30c000808013d929c1ac802299ec28003008017270062e8801208009a30d7ae4806e07a618006608032ed000ab4801608018f5013590804e080030101fcd4802a13adc0001e048714002a019e9000320761e4003c0800e2f2f458c8024080041900689c80220800d6900904880d80800c0b1b02888012086f7cd0000fc809c081918d0005f481a402e1dc004a08001eb01d020800ca0ba18006c0809ba7000310837c,
  0x1bdc7c013e93b3380028080058f214d588062080003b10340c801e36c56800285411b8005a08008bd017fac801808006530037d48060080004708bc2c80181653cc00120835cbf0002a080c02b05600024080033716339880140812f8f000910805415f8f80022083231500045c80020800829096dc0801c0808747000a3880140800779003860800a079f440042080026b0195d8806c1d5a70018809a960024008000e326f2a082940802fab052468803c0800be10026c0802261c794000608057b5017bb0801e1cd70c002608001e700824880040d87e00006080445900147c800c08287570007bc800208009ef001dc88010032928002c023bc00028080082154d89080065e274400fcaeea84000c022dc40030080a9d9005b2c801812b8740012bfe4a001020804ad50265d480b6a24bb000fa08015650014ac80743cf0c4029a0801ec500d220821a,
  0x8005d100db24807201fd580012080049308004d500330d0080080009d08000c70aafb500460d7988011a8e9e6c007a0667d0003a069edc006208009490036888064080564d000a5080080808215003fe08064080fb0f00037880360800a7b034854804427ce8c003a46cef000020c5bfc00120800b1506f39880de093be7b00001480281b1b9c017602a9d003482af4c00186080083f001bf48012044710001008006f10036f0800c0812f2b001d88803007846800602d6078000896de9800a60806bff005f4c80180803f6700138c8012080139f1bebf8803c50edd0001806c420007427e8b8001c080023b0174c0801e0801e1307d5448002234b00003a0813607002f4c800e080b1bf0001f080120f440c00040f70ec00062fbae800a203c3b40012080031d011c10809808054fd000560803c0e39d8012c0268f003a2080074b02702c81ec,
  0x2b20c0006743d78000624cd44005a06f9d800260800f7f001f9c8064029b740074080016701300c8414025dd4004c0834af500006c8068157b140012080014b106468803a6058a40018080263b01842c8026889208003006f3e8004008002c502df4880081c9918019888a3f80052059a2400b60800ce301e268804c032b8000243ad35800140800757006f50803c4ca1b801f00800c9142376880bc0800199017b408004c60e2800020800b2d2622ac80f4a583dc001e0808fad00207080c2318b240058080029510737c800c01d304000c6e34b4004a0800cb30024f8801819ded8036606013c0208080b43d0068ac80204487ec0064bc7054001a08c46ed000050800c08010031d41e880522d8754005608004fd09e548802a08003f1216d0c802425e2ec002e0800c25053eb0803c08009070033a88006,
  0x8004c102c278804c080007f08000c50ab181002c34116800a634982401d009cc2c006c0801c13090bd48012080083377f240801809035000a60800067076a348048082710100020480ce301ce80028080e4a90032e88006081494b00036c801203ad28007e08002e7d3e1148074137bc400ae08040b10004e883ea0b1454000a7f5b70004e080018518095480a41db45400120381f8000a02e644002a080245f00948080200800ab50406c0801c08193df000498803c080410b059a3080420806845001b3c804a08070c301686881681170e80102080205105f7bc810809de4400220801ef70008d0802a1db53c007ac4f718001c08003d10872d080181a2ce0005008008212cb6008036081cdcb00037c805e0800419016ba8800c7af4c0000608000e95ab8ec807ab9c3c0003408055790002b883140800133080013909f171002e09de9c005c068164002a1cf198000a,
  0x828df5000cfc8012508b6000361a19b4005a0805d670010808008080049d0105d0801e1ae8c400580800065d62c84807201ba2000140802c2f08571880300801bf716a3f880460805c3302b974803801af8c001003f6b4003c090f0c00540af89c00481a8524006802457400461a8c50002c08010fd03d41880661eace404aa080103f00be88809c08005d10850c0804008016390180c0805a080303b004f2c8054080332b00183c80603d3e24007402119c000c095af4003a080002f14cdf080325fa8d40052562ff8003e0802921001dcc8028021dbc000643689000bc1691180064080187d00abf0815e08014450b392c802a9d3a0000700839e110002a0802a575a0c008068bbd4000a080f7e7000198805a13116c003208072710076a081f00800581c66e4080840800a67bca31880186ed468013e03f12c007a,
  0x19d2400be080078b0075608060080023b01bc60801408013273d1c388046080457f00e5ec8012080017f42fdc880aa0c467c000c0ea3bc0058034e2400320838d07000238802a1234dc001c03737400060daeb00060931a700002081aaf10001ac80100a827c0006080042d004f80803c080014b080088300aea9006e28ddd400b808055f300048c83b608012230287f083580800c0b00d86081080a00b0001e72477c000c0f873c002a08001eb023508803804c8580010809808008c0846a65000040803a11d9e4002675a580005a325ab4000c05b02400060ceca800420803bf5004fac802408014330df804801c080015100d4f480020801fa502d0a0806408023f9001248802606394400068b6880002e4b5604000e04a5e802ee0800641754bdc81c80ace2c005408002a505d4648040082ae5300033c814cb50784028c,
  0x800b7b025bc880420800d2d002bdc807009a86c0096080014b12397880800287d8006408003fb2b78b0801412ecc80040019b78003c0803f0b01551080d443e2a8001c0276300024082ef970000a88014bbd9e00018080af4f000f70808e0ab1d400a4080059f02959c807082a76c02f00806631005edc8196117ae0009008019a9005940846208203d10002648060080069d2712e4801408104990042a480180802f27001de4802e08001bb1e00788008111ff8002251669c00500800acf08a97c801c019dac002c080a397001b8c8022080092531cec08086080082703d6cc8042080089b002d1080902c0e10004803c40000a0080013700c84080ae080115f000cb481a02c05e4007e08004930cbc78803608028bd0015bc80400804cc002a08010a30515b880ea09d17c01280c66ec0034080003b0d451480200804681000fd480d832c0e402467f306000a2,
  0x235230000808019b118f700803412be98006640c1dc001a71a0880006080035500c2d4801c4074fc001a0800bcb1edfa0800cc4f29800ea4b1bf400121cd7b0001e080051bc36aac80b21844d001340a2670f000008843e0ced4401a80843e4700018c814c022574004e3255080010080084100247880565530fc003408351d900063c802002bde4005a08005fb0b99e0800a08005cf01758c8038a5ce54000c08032ad00b4f4804e0805d19000fc88028024d3800023fdc24001c043bfc00140800119080014b00cced005e080127d0297788012080203300f174804e1263a8011a02e14c062c02159c014a139e2800240670f0004608091d900fcfc800c080bdb30002948044077e240022085ae57000060804208007d3010b0c8002080028d324a888052080018d02bb6c80126d4430000802614000060813ddb00020c80c6,
  0x73305c002abdf840005601a6840042da2e7000240800acf00d2c8802a08015970011cc800660aa38000608012df0e607480ea0bfdf8003c4502300052080049d1a1d8c813a056de803d218556c017408049ab01ac24804c08042b5001374801e8dc8b8000c03e88000081706b000ae1a6ce400a608006c5016f08801808001b10d7a4880442d88d0001608014a100129c80560241a80046080014b15b63480082c15a4005e080316705b3e0803239469c006c716b3c002a0812efb000a108084084077b0000f8801c03e7f000060548ac000c0803fe900111c801808068e10087fc8096177990013e19b5ac034e0800259046db8836c0a57e0003c08012cd2d5418805408067bd005b80801ed4cfdc001a08117370045708024080008b03ee18801c080024b02a0908002081276300346c803c080018d08002590216ed0048089124f00002c803a,
  0x8075bb00751880b4081ec47000ed0808c0800943017e48801e027bbc0006080ad530014b0800a084a51b0000fc8006081710d00027080240f3d68002c09266bb000010802401c138003c08005bf167290800408157190001c88026a6781c00642ce404002008590d10001c480582a67a4000208002ab4f4f00803c1447e8002e04d81400545fbb0c004e080038b012018805a080183b00269480060846e8f0000488066080269b078384803208043e70023c880b206ee140162083106700051086c010f95000a89f960000500800aab001660801e08051250079848082855960002a08004d5a4112c8018080b8f9000984801a059038001e080019956c584803c1d5f9c000c080f8ff001bec800ca6535c001e029398000a0804729000fcc803c05ea34001a08002f90f8e58800407bd80000e080b68300241480541bfdcc00240ebc64001e08028070331e88052,
  0xafa468000a080f96d00156c803818a484001c0800ed500a89c8006080035b053a60801a0e28ec001c08271fd00009c804a0826c5300062080ee080b73500155480360c4f98003c08038cf002e2080740519c8002a8c238407680cd34c01240803055003ad48020026f54003c51cc4c00d20800de50079f0800a08000d3063864800608000b3192c90801a48695c000a085dc8f0001f880061c90bc001208009f7009c788042080bd670058bc8032080089f002450801008000f141b950805414fec800240802047002ee0800e036cbc0006134138000a0800e9b384ec48048080552b004bcc8042081357d000210803c8b18c80014080aa710003b0802267725c003e0800b3f004db08120086140500029080ac02f0e800e052731806600800f53104cf88004c831300080203810001e080eacb00412c808e08008db01e9a8802420af3000020801afb005e94800a,
  0x80002f06a884805c8363b4000c30c1e40012080031d12c1908058087d9810000c0804808000a712c2d0805a100000b080009db4a5b540302d5cc4005a080bbed0001988002a9fed4002a641f50003c080c2210003c8802808029d500631880482de958003c08141b90009c080120806a9100066c803c08002410e0bec800208016e1013720801008000530e3d0080aa08037c90756ac80040800dc718a28480ae0803c2900e5f8804209bf1c000608075d101a56880ea037a340036bf1528000c080be9f0005a080480e5f50007e080017f018564807e330588042808bd78042679bf440004080dd6f001d348042080011b24171080120800139b48184800c0f66e4005c0516a4000a0800a610022f8802640638400365741b00004080027705d798800e08014b713ba9c801c0801a8903dd4c807a05afe00010080510d00d680803c1f95180066080010d083bbc800c174c84003e,
  0x80091d27c9cc802a08005e70082c8801e234114009e080a651000220804608070f9000d2c808408014e7023b2c800218e128001008007cd0fd6f88020464498001c08001c1080036d00cb11000608006550037a4802c080c6a900022c800c0803c5b00085c80460802273009498808c08027e30b0bd080180da1a000a60815745000744806e0861f9d0000288040bb70b8007e07fc7400260802ff9003a9085c40802a6b0014088180080c03b006458801630cc6c00147f6e9400160b0ef80030449aa8006c0800565016e30802a081683d000b7c806e03ea8000a00802345016440803e99d82c0034081e30d0000e48006044070000208000e931f8d48046080201103a14080a858c5f000120800d81001a34800208004450a84a8805808000a30800407016ab940180303a8007a01997c00281ae464000e5ad6a8002a19ace4003608004fd015208868a0806e7b00082c8024080023308003b300cf7d0004,
  0x80022d080042d00d7b500ae080560b001930802e080002508001a30ae81d00180800665007584801e0401b800260809e6f007034801c0814765002cc4802a82bd500006080253d002e74800c080017f03b5ec803c080010f0800581017cdd006c073cec00ae080074f29622080500d9ac002740801cb7039a0880f802c13803f6083d3d9000274800a080108700df0880560801945026d9480460800779007770807a02f74c0040080003533a88480540801b7f004b6c800c0800b990094d4800c08002dd0090b48062059f600070080013901164080ec6c9038000c08009a3941830801c36f8e80020081f373000118800a0801807105a2c8014080e1ad0012d4803a08020c30011e8807e20aeac001408005771c309c802408002931f4dac8034080139300bb5c800601ce18000608003730165cc80380805c5100026c801c0806b2d00033c803c0804061055e6c8020086d3f90001cc803c52c0c4021a068d9000ec0231f8042c080283f000d00806a,
  0xa1656b000008803c0800f470b5120802808510b500009080ba0803d7301092c804a1b7b98006012d9e8005208073df000b04802a08fabb90000308012080046300db9c8032021f98001c08000fb50b410801408325b70008788034080005936ccc0813e2fa7d401560816add000bb881fe083e41f00021c822a080035908003a900867902c22f268c00660817071002bf8808002942800181b5258006008c0d3f00002880121783ac00364d58b8001611de3400120803d9d000468807ec1209c000608000890800199040e6100262e180c000c0801dc51055e480060800ab5021f70800c0805bfd0134388006024a1c00a20807cdb00057880041ceb40002625730c001208002e7be4650802803390000181cfbf0009c0825f1500034880de3e8074005a08560ff00004882241f342000120bde6c01ce0258a0019e0be8c400180cf03400100749c40074,
  0x806bbd00061c8072080026508006a100a48107aa02c18c001608001cd080029301ad01005608053e9003e9c806408004c16c69248006080312105d180807844733000261ff9c4005824893400360801e4f0019f8800608000fb014dfc80080800481037c3480400801b310c6b64802601b1c0005e08001a309edb4805402e85400062eb450000611e284001e04cc9800440800dfd0184008022080051103e604800202ab780078100003b768718802e2229b400721a1c48001e080032b1941e48006080018d04c2c08062047c140070080a53500099c8036080f2ed0036f080260800a85023a7c80a008009f50a1b748002080258d054b608148092206b00003082f01480f0032e08376c002a080003b08000970778810050080008908000b30c03a10030087a219000080806008091450002c080280a3a100024083a11b000258801e26c9c4002c0800b0332803c80b4080032900a52c80300acbf400529bafa80008,
  0x6eff040002084371b0000b880941cecc00174125748037e6443ac0110080a039006d24801e01f18000580809a9d00225080aa3c3874012c080bd8f002b948034b657c400180801fff010224804403155c006002abcc001005199c0012454800010a0809b1d004e4c801e1a537000042c848800120cf06c000202d980000a026cc40062131de8003c080029512809080ee0802527000c548182080011b0b13d080763f501c00c8098da402e608006fd1468c880180805c39000b588048080092f0a0de881e8080889300a9e8804802f5580052324864000c60003c00140808411001b7c8094080c8dd0080f4801eafc7a000423cfb940002080092300d3188028080189b002508804408057d30002c08082643c5c00140800665009e3c80240801093036e9c800a5a79f80030080835300187880560802c2f000a248024,
  0x8000e50269c480480800d8d0770c48276044e80001e0808d2900684c802042f34400520804253033660801409b0f800122bb5d4001201d830003408000d3017bf880480806d7f003eb8800e24c16401e60196f001c03cce7001343662a800040800151011820800e452224009605e348001e08011d14436b4802204b3d8002641bb44000a0872de5000078802c0828b0d0000e080d8085ec3f00005081a4878db801740800577009140802e0801a7d00e4e480180816a23000e1c807e04f338001e57a14c00420a7a48002c4e8aa0000a26a05404f20803e810165d88036080036d00ebec80600775bc001408079570007f4804c08006653e621480141db6cc009481984c00140801849001954806008131cb0006ac8054080d1990039348004028644000608004552eee2880681d52e800120800223064d5c80120806db100a5708022,
  0x8069710115c480220802a2500a8d8812e0801b4100250480cc100003b1e2794809a080003d3243c0808c0817580264452ba0005a08241cf000194805808007cd26b734800689d75000de50c6ac0030080139d0105fc80546a3cd40060080ee490000fc801401cd0c00544d52340042080a3e500a5888028080021d080025f05e4b9000e0800d6909b404800c0806485001e1c8040080017b009e6482120a680c100001082d0863ff0002208111790020c4801213ec780054080067fce0c4080060800c910042cc800c59fa540020d08fbc00100430bc000e0801c8d000fe0804001c6e0005a040bcc00720806e9300100881220342dc032a08006fb01c870801c0b66e8002c3037a00006080055103b77c803c07a22400040800035080010fbc753500180c836400421783e000304f4640000601ae740072254af0000c06985801140800b3f590790808a,
  0x476b0802300801d5d000928800a90c024003e0800ed502f878805a03b68c003a2ebe10002a080e4eb0001a480440834c5500004c8022080386f0006308056942c14000401fb3c003c020ff4006209b5000052080191501fefc80200800e71001334802408000e30800301021a85004e021f88003608854ef00007480280d5c0c003c0803d2d00069c8084080003b061734807408024cd05e2a480180805eb701384c800a0800b0337869080da0804eb30006ac82d6084b04d00029082463600ec029e0804f4901e43880080a517800240803b230012508024080008b08000f105b8890004080167519da0080420801bbf0898148012086ec470000488042045fe4001208004c121f3f0800202a23c004008001c90fb28c80060800ceb064ce0809e1164ec00121cf34000700802519004c20801408008055eff4880840803457069a90803c08015c10054f88058197bf8018c423f9000680800115aef8e080ba,
  0x8019ab002e68802008006650036b8801e0806a4b0023e4800c0287a40040029f4c001a08032350011c080100e7ae000260800151047a5c801e08005e7002908803629ddc4003c08032750040ac802408014cb001544806a08006d92e91e880cc08000d389fa00801a2693fc024447a59402580a6d640162080385700aa7081640a1cf80024080042703584080040804c610099d880144541f000100397b00026080124100c17c80fc01c78c00301efa84000c0806251027fc480d0020124004a10000357ee980800c5e1fd8000678215c002a0801e6d00a80880eeb3a72c0002122c78003010bff8000a081ab010004ec803c0802ac505ab04800c0801a2f00a58480b4080039715c48c806e0804bad0012e080247c034800b404d63000704db89003aa54ff5c002a0800595024158800a53901c001408003f17a14e4805210000176a70588150,
  0x8001b72cf9e8802a0544ec002ab03fd0012c0595c80096cb1a8c00c66d8f60001a0c842c001e0803c6500065080165eab8c0066024e5800243fea90004a0808ad10001dc800a0802965088848801425532000120800ce50129bc835e080068300a80080f8080e537000b9081e008036e30036b080e40f050800d202ed3c00840906c37000014802a080657d0002c88030ccf6c8001c080ae8b006c308054080b14d000318801208015252eb06c804e1c1298000e0804ccd007bec801e252cd000100803d21005310801a5bb34c000408037a300cb4c8024080040700dadc80300800f470085748104080553d0289cc80640806c9100f9548042080139f01987880240800a93004b308018080016700d9208090080128f07764086b608002a10a01cc801c080d2bf0002ac80fc0569dc001e4c6b480014143fc0001208000f1021224802e188f400030031fe0006c,
  0x10689800161df34c001a0801f7514fbb880400800ffd21ecb8801808168ef0001988020419c18007685c3a4003208001bbc69c08800a033c6c008601fdf80102080494500088480120800e5d37b500801608098f90004ec800c195b3400240806c83001b8482b408012b30b6fbc801c07bfe400483ba204002c032254001c0800209080033d0172ed0008cb03a4001201df80002e0cb7cc00540800b2906ae548110040de40148100013d04bad482fc080049d04643c805a0800e2101b3208016080afd50007a48012080013708001850a83f10048c9eac000120828a090005ac8024082642f00078c8066080004f080006505d9a90116089e3c0082335508006e08021a10087ac807c0ff054002001f40c0030019a6c005a028970009407591800620807e5500028c80b8080035b36fd8c807a0805491001060805a0ca054900000481e40338640038080213500155c802e,
  0x3302800ae08003ad005f6c8028080185500324c80380800c9d595aa4800608016550076108012065e04000ad51638000608009a3001bfc80240800a49021c24809e2dd198005a159bfc02e20801951152c50813e080a05b006bec811a0d8040006c2352880004080073702c2208042020eec007805e73400020803f590011f880580800a13060b88801808297190008b8801a0801ec5087484803408002dd06a55480e403defc0038080148d040e74813c0802f05001dc4819a0915c8000a385b6c00a86732e400240801bd90018b480060d3590002008032f30204d0801cd91868004408cbd0007c0985c8000c8a8940000609282c900003c800216d53000160814077000144803c16d5d400320800e870276e8801c08005ad00d4708050037130008408041bf01de8882c2080078b0e39f481d61889180216080033b0264d480e2080021d0120488020,
  0x8003a90049b0807a08002390ca1d4801c09a5e4000e080014b00b4588094112560000c6a3818002664030c0012080187d0018c880520807ced0178a48036080177700ece881d40802c5709e2e080b408005e700643883aa0804ac300044c8078080024102885c8028035994000e08038a700437880ae08259370007cc800a08000c50bd228800209e8f4001e083c8bd0002f881f20c1204001608000d308006490253c900781b3ac800080801a7b0029788016080051b19e90c8026080121d000f10804608015bb00f9fc8014083802100034480360800af10a495080104558b00036082bdc9000054806603244800360406440036080d36900054080980e573000464fe8ac00140c8e62d000004814808013f302edac822816b09c0038080cd630010cc80e46bb2040022033000026a8ac47402d008090070005dc801408013812618e48012087f9190000408048175070002808010af0286e08044,
  0x388ff40052080042700a68080321290dc00060eab5000040803f8b008298801a0801bf700d26480047b4734004208027d100ebc880140e7c20075a10113c002a0824679000a9880240800a7b0af0508008080026b006d4080242c1b98009a24011400380374540040948a14004a74b84000240806e170009288052080067916deec806c3594b400783c33b4003608f9a6d000060802001dc60000a36327c00240808321003d2c803208008e10438a0800c08003c700e878804602154c003808068170002d4802a01b0f8004645996c0126080c10100036083200804207014f2083780c425000240800a61acc8c8805e080cb1700018c8024aefc8400500800107017c84802e0800b5d00c76881b20400dc0042080012500cb00801c913e78000608040a300db6c801aa4f918002401f7c00022080458f001d6480180800593005454801e,
  0x80011508005c9022381000c024ac800a8085de23000078807a22d6e4003c78b26c0136080047f31044082dc0802047000c48801e45147c00c65c94c0004e10f374002c0d7c0c004e08007c90073d0801671a2c4002608004270b0ca88006081456f0001248004098cf4007a080394d000a90800a0815b890033248042142e180020080015d05fc7880dc0858b0700006081280bb55001144e37d800a82fae3800c03c8b48029a5250bc02e80472c4000a084f4ad000240803601d424003c08000495b81d480060804fa5000330806c080052f235d8880320800c2f06e584801c08000c70212dc8032080030502a3c8801e081da9d000244800a080020900c6488098080033518fab880c4099f90003c17cc88000c1780e0002a080103d12bcc4801e0365d0004ecb154c00ae0809b35002e38804208002e327827480720800b9b0125d0800e86b64c0018,
  0x3212440046085b1801be0805e8500052c801e0f7630004008065ff004ef0818e0802a010006f4831812ddfc004e082491f0003e8805a0263cc001e6db6680076084058f00006c80540803e3302daa48032080a6930010a080420475340064080025f03dadc801425f6c40126069ce0001c0801b73026b38808a0847d910000e4803c1de74c00060b67f0000802914000b20800397762fb4802a080164f0f95e880ba08034a500084c800e15e33800580807c93008ef8801e08000890549fc8012a61b6800024d515c00644b300c0032080005908000b3066e19007c080e0f9001140801203ff3c053008006495f918c80122d6de80048033d88002808002dd006e2880181c2b88002c08002a508f8f080162d8cdc0030080cac300027c8018080026b014de48008ba4a1400540ba86c004e0800d5500a3a0808a52498c000c01b5fc003a,
  0x73f8c01e0080044900bacc81ce3305e8001e08000e3080024102610d00200802af1078ae4804e080c6dd0008308042102e2400361fce40001008000c715b520800e08015050113bc80660800dab0026f880180800883020a28808e1ebc34006202b9b8005e6f1ee4009803e374004202037800303b1718000c4ccac0002a0c71d4300000480a2c6c718006cd80470003403136800ae08049550016d480860864a35000080804e0800c6d0023b480a008001fd05b02c82961be6d80268080115f0140e8827208000d30648f48006080079d02da7880cc080924100022080ea62a9c4000a052248000e0800de50033648010105c24000c08d7fed00003c8054090384001a08004e1007dc880340802e250579608030080613900a8c080189d53300030034b30000808016bd038fe0800c08003590777988096081753d0006bc800c080094f00b314803a047cd0006e,
  0x3a5480054080017b016290815e35df44048619631801241e48c000060d229400960800e27010c98802a08006830c73ec803c0823cab0003b48012084149b0000788032080315d0099ac80120f9d90008464da9800180803145000a8880ea0800e6b08b9dc80d6080476f0008288050082e59d0004e88012084c0f300035c801c091cd4003c1f54bc0054080065300428480500374e40078080175d09014c80348ef10402e8039174008c01abb400b8065bd4033e0801bc504b6b0800c49116800401becb8002401f290000e0a5ebc003408003b30128f4800e08033a302d790803a081063100204c80da0801e13013df8801208000fb072d6480224b78600008b10670003a085597b00006c8002415348001c02016000680429d000820800e5901e69c80380806e890039dc80de08000b308001df02dfa100a00801471011ee08198080011b08004c700d5910246,
  0x2a4a800030051e20007e080082709326c82fe58eee80126080c487000714803613611000140809f61001058806c0803055001270801e080015b06ca84807c59f7240074080201b007684812408001af0e63dc8012034878004808a6f0d000018804e06e6f400800800251033ab4803c084f2370003948024081a6c9000134803c024cf4004e0daf38001204e3f4001e04c65800460821d5500012c808a08176b90012a8814008006d3005128838a0800871008414827a08000e50800125266161000c0804997000528801408004c13a976080945283a800060b3a84001e14871000267a87b4001208003ad044fc080841444d8001c0800a67001e008012080050b00a32c807808822c50000e4807a08070510048f88004d0b5700006d13ae400360801d95098208801e06ba9c001a0801525036128811a061b64006658bc9800060800ac1006c34801c0801f91000d148066,
  0x1e650001c0800dfd00679880140815eb7001130800a08009c7007bfc80120f1968000294befc0022080015d0ae870801eb81c4c0024087d84b0000b48078080065b01f464805a1a0928002a1e3fcc002608005c900395882ac080602f001ab08028138fc0003008003f5179160800c0800175016cf8802c1e2db00034090948000208062db004eec8010081155700177c810a0804df9001d908096080006508001d3050ead00d89a3d8c000411c5d40072083e29f000108803c080dca9001050803835c0200028080006d0a5f30803008070bb001830818e4935a4022812a43c029a12085000ae04393c001c080016f0168b4801e02c100000c307b7800422ca1a4000c96c9cc00360481e00018080ff07000cf0803c080119b135f18803e03b43400160807b3b000ab0806c0806467002b9880501d5c180028080010f7523588072080266901f3a48032,
  0x1f804007e4458580090289ec801d201c314000e0859999000298801208001150c4a54801c08013d90059f4803e90d8a0001c080040f229b78803c03579000ce923cbc008871dc0c005a1455f0008435062800840800107080010f1cd70100500809ebd00cce081a40803e29022dc8810c0800089080020b06cf010198062430002002417002c8032400007e080f13700012c8062577640001808002a5007690805a080044300da7480162ea3d0007e08004c10111fc802608715490000f880460802ec1001ac480380e179c005408b57a500002c80ca08008c305e8308048454ce0001a084515d00004c802e45c930003008002f57324b0807e08001bb08004ff022f8d008601f82800ba080504701580c83e456b09c001008029210d7a3c80180801525001a34803c08001a30557f4803c0800985002ed480383783f40022080059f00658880120931a400de0803c6504b6a88044,
  0x80f931002bf4814401a45c02f80801db3005544800616d2e000540448c8003c0800de500db00805001fca000dc0825c7b000fa8801a2eb164007208075d90004f0801003f3f0002a08001159364bc801408000e9071174800a03eee0002a080c01900042c800802ae2c010c080686b000abc80721d6880005008050b700b06081985a9fb0001e089875300008c808a026ce0009a081f29b0001d480440800e350017fc80a008001c1ad68bc808a683f1002a0022dd0000e092910900001c8058453b4c002a02ee30000e0800335015164807e62a478001002cad800300199c80048080006103bad880720800a39075cb480420448e000b404855802520800d03536fac812202489000603c8c50000a08017e90176c4809e151400000608017f304ff548018081b7bb0004648048063164016c06b70c001208046df00fa688032,
  0x80191b0b8c78802210cf44000608008ef00feb88048080138b065a1880200800527256e3881481a1198001208e14c003217b5e0002e1d73cc006c08052b1007dac804408018a70098e4805a466e50006c0800c95063a78800a487fd4001e0ff31802700807897000b5882580801e490822d8816e051bf4001a08001fd0930e880600407180046080052757f9548026080296f001210802e080227f000684805608104f9000208806c0866af7000070804c082d485000a9881f205df24006c08000ef011cc4802004a99c0048080b8eb00065c8024336a940018081d8e70000ac804e08034630036e8804c036720003c43c60801ec3dbd50001406e2a800dc07b75000144076f8000c03c530006c0806aa3000578802240026c004a064b8000ac080006508000e90244c90044a87ba000b408194e30004b8808408019b110c3908064080050b0051188062,
  0x80041b003b48800408001a517a720800c08033d300ba48802c080164500abd080160801e07022ac48080ad344c00220800071c2b20080a20800d8700c5dc806e0c3fe0025e080024108003c701354d0190292584004e080097100b418811443b240010208231bf00006c80da0813e0100011880b408004d500eba0800c7aed78006608046f9032714801225bcf8006a021b340032080095f00bce080360802b4f002ca480b404e3140118080e963000f24803c0256ec000608a8535000018802a41feec003605afd8007e08032e901692c826c297994011a081370b000110808e080c011001d94800808049df00221c8016694428004a03c0f4002e080015d266dd883140801d950855e080300800dd30134c0801c3f1bd80032080062b00ffbc8054083c3530003a4801c080002f08005e704f525006c08012b30c2f7c807408000fb1e780481660800293b3f8c880020800125156bbc80900800de51c647480160803ad50043f88008,
  0x2a1dc0064a6d1e4002a130128015812ec48005a0283cc0058080022313041c800c03345c00628ff01800160801b9d011d548006080023900bb8080b401f9c803c2080040791361c81180825367000204800608005fb3b5c9880240820a0100045081200806be1004350808c537c280058101328003208141110000dc802a05ac7000420804dc000c080011b407914803a080001d08000350d98c1003c0802a830052c88114080009508001e70dd52101462b0ffc002a415240001e0841d4900022c800c0800cb500367c804008012b50b1eac8006080030104e7e08018080653900093080141cc08802b60818247000a2c80260800acf00a0f0800a080017f0b4ec4803e0ae14002b00800443009060806808037f30004f0805e0807d1d01445480020800773070b70808a064ed401ae0800a7b05b1a080c203b194001008db991000024803e08000b3014b408016080337f001b9c80026877f00054,
  0x80738500e8a48014080113900142480be08002b38eefd88020c14dc800340801391005a9080c8081e8a500008080fc0b3908012c0800f7f076090800a80c7cc000804e35c000c231fec003a0800c4105dd8080120807d0900209480f00802773004ca480e41300440050023e84000c414c0400168e7eb004e0080e1c100483080140b61e800580802d65037a5880ae0803ffd012b64800c08007270238a4809208001b708002830807a101240873f2b0000488104080012511d1308048080006708000891348c1003c2d2608003008004190c8e28804e080401b004b14803008055c90052ac801604ac400008cd0cf0005a080248500082c8022080006b0800137028069005a024b6400248ae64c00f60801357359a9080d208065c50023ac80da0a969b7000008805208000b502372482a8051f940060080da7700026c80343d4b5c00842ca5f400180800f072f6f94806e080577d001c7880d8081795900078880ea,
  0x40a90000a08004fd2f5e84804429b024017203cb1000062478fc00d440478c00ee319ec00086097427d00002c822e28d278001c08ea4bd000060800606e034004e080bd1d000d0880d4060df001e0080453100047080ae0dae040004080002b1219ec80260800053031ba0806c3d43a8004802b8b8000a08002bd0800493006f550080083932f0001248040080033d00f7a480080801c8100a6cc801c0805c870012b4800c03d4640012080713300606080020d4e04014210c4e8005aa676ac0006086b50f0000d8828e095b5c01560801915149a30800e2b3cc40010148fbc003634a8980110080007f08000df03fbd900ac08004490425d08114080074b0267a8827209305c004e083e8db000268801c0803ec3000690802608009ad1721448018d37dbc002a0801039024c80802402f82800126679dc005402458400640787740024,
  0x60e16c0174080332f012f0c80840800c11034674801201d53800023441a4003c0800e21003f0480120c591800042eed5000a8048060002608006c50a1be4803a0a2f60003e0803cf701fb94804e0803095000b4880640801a2f0579c0801a0802737012d9c804688ec00002c08038b7006938802a08001f71a1b5c82920c66f0003801da40003a0808335008c7c80020338f80040080026b774bb88024ba3180004a04d3a4010008005270ec10c840408489a100031c810208007e12454a080be0801ad711d564800caa66f4000c08032cf00054c801a3fb600000c0802e85000728804608001853df44c800c0810805002b74801408000595a287c801e05fda0004e39aa14003c084ad29000044801e04b8f0007e0803eff06134c8028086544000c0800f7f00189c800c080443b0004bc805a02e26000564af20c000a07e5a0011408014710018188014,
  0x91bc7f00003080c808030fb000e0080182c9a100010080077301389080540800fa1002c58808a0800a1306e9c4818e73d608008e08087c7004e0c806cc5c16c00024182a0000445a758003208008e100197c800a11e56000741127680108b6f398009a085709d00008480a2aea2900036161b1400da080ddcb0009708390080010d13511080ba08002a100dcb48064080001f0816b480545d461400c820034400c4080d187002bd48002068570005808003cb011d008002080da0500022c80280800827007a3480121c86a8003608000b33a04f480421ada3800180b91d800f08abef800ba081631f00012c80c00818151000624803e08002dd0062188054021bf0005e12f2ac000208289070001308042185eac000c080048100a9fc8058080010f010eb483b022333400ee3a2df8009e08001f307105c801208005ab047ae88124019c80008a,
  0x46e1802e40800ed5161e60802a314d04003c08010250055dc803cd33cf400ee080fff1001200800c080036d00ecb8800c089e50005010451000423c0bd4000a74e81800021548ac000c080b867000d7c8012126628000a02c22c006e01e028000c084c7e9000110807007eff00060aacfd0023a08012d10307148108080079f0225b48078022bcc001a10000830a412880124695f400d808005cf456cf481080802fc305441c805e08019b511674883fe0d117400102091e40012080669500edd880062cbdc4000e858b00000603eb64004e0867c01000098801609c22ed00000c80122ce878002002d1a800360bc05630000048060080018521ae74827c59356c007802ddfc001208003ad9613f080280aecc0004808001cf039d50809010b4b0000659f0c40050080175d00c5bc80dc0800aed306024804e,
  0x8059e9000294802c08008ef0187b48028080060d003f3c804e080685d002a90804808013f90725a0800e082ed39000674804c0827d970006fc801a0800209058e0880700805827004b48803008005ad09c01880ea0fcf5400c806e7dc031e024f2802be0ce92c001c086ee6700002480740df064001e080051b091100801e4956a400a208001bb769a80800a60df74002a0f3bb80048a4e5d8004408017f528e200804608082bd0081b480300801a69002f1c80a8080022d0451a48050080020b02b564816201bb60004640a4cc0002019b7000108cd390003c080023982d95880120801525005454804212a1d000c60800577064d4c80a20d65c0004203348c00da08032cb000478800a08015290a99748032053f900022081258d0025ec80ec0800de7015fd481b40800a31005f94806e183ef000060977fc0012d25080004608001cd008acc80b608005b3041b1880d0,
  0x804801024978809808021e9003938803a34e6e400321131e000580859e6700003080c008004a3a2dd70815c08005b30de8888158afa548003c080015b0588708094080010d033d38808c04df3001840803a5b010638801a7216fc001c08058a300537c807a080006d129f38812a0313a40006ad1f4801a0080bf39000418809408002ab201ae0807e02688c002c08068e100cf5c8060082190b0000c4803c8dbe3c00a60445380072aba3bc009808010b11e026c801608273890000d880c6124fbc000e080413f0003e080902845c000b8080219700747082d85d5de000c008003376b9f20805a2f087c00120800199061918803a16ad9c00240867af500009c80320802d1f015d58804c0800d1f0681f080b408014cb10f608801e08001fd7c0434806608004c71147e080aa080179b0f95bc80e40231f4005e08159ad0000d880c8148978004e29617c008808346cd0005c4800c,
  0x80012506093080141dcf08003c08010c10efe30814208000c5116ed480f02f5bcc0146080008b364c0080fc246cb8002808014a108ad08800660df8c0084088044300003c821032612402ea081515100257080360806c5f010f94800c15c14c001608006d919920080780800e3b2383b0801e08109e7000d448056069298001008008e1082548801a08016b502bdcc805a08013910506e0802a0808a5f00ea0480b20800427080060d008869000c047b50001a0800f5308b01c801808012fd00289c80a60280e00444080080f0048a880a23b2d7c004808074fb01b09c800e084646b0000f88018080e7d700119880640f0db0006eb3e894000c080062b0043b48018080420500194c80220809ac7000288803208013df054a0c803002cccc004608016ed000ac8800c08000bf0f49e0801a7f58540066722ae0000a053bec0002081c84300026880420f685c003c0803d85002204802e08009d9043b308024,
  0x8000fb1eab908030080071f03f8d0808c0800047425cf880fa08020ff0026f48174080af33000e4c83d85feddc024e082ca6700071080460226d4000e08004079d14e88028080233503c6a880202bf1d80040061338000e0a995400040837c9f00008480620a39d0000c080413b00c7b880300800f7f00f898802abe0aec00122c25e0001208b750900001c804808013450f8bc4806608111ad0005e0804e08056890003d4801c08111fb0000fc803c43fc4400180800ae50030e48026080b3f90001b8808208004d535d054802003e57c01480476940176020cf800760816505000204855a98c39800460a99d1f00000c800808012bf0397c4804e0802e01005540801608000e508002390c8eed0012d093b00014082ab51000088804215f5d4003c01fd140004107b140050085bbbf000034808e06c318001e081d843001824803008005152b91c4805aaed9f8001e533a3c0036,
  0x8009230bd96c80209886dc000a08000e5bd1ad0801808001bb143d00802005a64000640f87780228080016708001cd0766f903260800f1758b3d4805208023530050288012ca3284004a0807e9b00040080c02ffc8002f8065d9000620837db90000748034114f24003c09491400080800407bb820c80420800377140e48806049acf800047266f000320802e5b002a4c80041815cc005a08001fd00ee50805c023498006498a9f000540f22f800500801d870027f88066080122b03c60480580800fe9009b4c800c08a8040030080043f490be480f63bb7b801ca0224bc01c0080107900189c819a0805e9f00028080c6080d5c7001a8c805e0332b800080802b4f050168806c62f71000420800101080018d0c2355006c4f2424004608000670800329073429005a20724c00840d27a400bc081545d0017cc803a2e89c0000e0804b770373f480400aa528100000c802a,
  0x85f85100008480060800269005e0880f62025fc007201fae8004a023a740012080002f04b2808040170d000038082641f000230807208e355100003480ba0d38880124080015d037e3082be0aea8c0054080025702804481e008043f1008f7c80ae08b087b000030805c9bf4e800400800b1b01660880026d9bc400900801d4b035bfc802e1dc65800260801fe10026ec80480fa12c00720805213000f88800a0800943063bc480060800445053c2880da28b0bc00ac0802813000b7c802c08835870000d4806c082711f0003f4802e08003df4b55808002080015b01b47c808408008dd00aafc8066d03e0800c6080417b009ee4825eb5e7a003540212c800541b1850005e07ee1c002c87cfd400820d85880012080406d01a16c808604533800104ae278006608d54c00060803199018210801a67646c006c08008270fdf94801e1c1d380082,
  0x2c06c004241788000300802eb106eb6080a0082dc1100006080060806ee90005c480380845887000094802208008e1001e6080a4080083300a798814250394c0044ce284c004e080005910000bf027bf10016080004f342924801a08095750004308054080006d08000fb032e59002e080005908000b542108d001e4d8290001a08017e9001da4800408017f3001ac4800e036a78004204a504009008053810045448106080337f024f48801a080aa5900283c801631c21800240d22a0001a08132f1000e0c800407b1a40038c4213c00a80800eed002c6c82d608001bb173ff883fc3ef9c00004080ffc70003788024080d3fd0010b08056080276b0238b4801e08003f104e92880061267f40046080290300087080120803ec9021bdc80500801d9902effc804c0347dc001e489d9800ae08016b50759fc803c1376dc00020800f5313ab0080de19f6ac0046151f6800480806c91000e2880060d24740084,
  0x80010701379c800603fca0000c1a468800061819b400420f437801180820e1900037880080800985059668808a080d973002a4480e4080919d0001848004082948500008480302c77d400022096b000460831633000054801e099ca80044072920005419be4801aa08a9d4500006482a008030a3094b8c8156080033d08004190045b9002e0276b400662344500042080340f00672c800c0800139080029302dd5d000cce6eec008c0bc783b00000480ac08ed9400c64cf3e000a8080081510f770802c07eb7800180a7628d000008800a08034570056ac803c082247b000e7c805608004fd15de508060aff550000a0802fc306bae480bc080c8dd00581c80be025308014408634000ec08080bd006ed8805408623cf00004080ca05acfc03d208003130973088002199654003030274c00880801433000e0480200f2954008e27ef28000c08016db001b60800e,
  0x2b154400500888c2d00011c802237993800ce08005d5014204808a080079d020458818c080496d007af0800c08021e500da4880580800137165a68803c088f9cf00009080240801ab10d012880a80801d9f043398800229f67400460231d8001205e974001414b99c00480800e4b0028248018034a8c001648b250008a02d1bc001e0805aa300420080180800827001e3080060801b41006c24807e08034ff0785b880243310800072c3054c00328229c8003a0803fad00086480240800577175c2c80380800ad9005674807c08387d30001bc800604543800140816fd9000220805e0800b5d035c7c83624fbd6001120a63ef100000c80540c41c400240809947001ecc806e08002690342708024814aa8003a0808663005de4804e080018d00ade8800219a314002a14eac0004008011c5000e40820a03af5c001408f8df10000148034080a625000aec80968eb4b00002,
  0x28e380126995324002e08009ef0030c0806205e30c0010083299900018c814a0803581006a3880ec08001af1303d080640803d21053688803e0800b8908c87c802a08005a700d20880608054a80028080560f01b46880120800a9f07944c8144149ebc007e8b512000060833ded0001bc80060807321002e68802c08000d302fbd0807808012530016c0806c0805fe3005788803a08eecc013408099f100070c818a080039734f57880e60b783fb000004806a08015bb0a0158800c07a1c000bc080052900423880f63a389401ea08d957d000048801e0842e17000054806c080193300152480020801835014650804008002dd08002ef01ecf1000e033314000a080244d00a74080383aa9b0000c01bf58005a178edc00120801b551a14a080a0080429d008d60815e02fdec000a08018fd000b10800608018a7002de4809c080009508001a5149395012e0809e8f008650810e08000c718bf6c82e202b57000760832140024,
  0x805975006bf4802005d6340028153b7c00c609003000b40804fa900370880ba0bbf740050a1de44001e04d258002a08006bb43603480d208001d308003a900b18100163cbde4004e03ee68014a08460c02660800c25001dc8803c0800e2f00e9e0807204c0ac0040078c0c00120d68a80008084d3890000b8801002b69800120800eb96619a4801a71a5500064080f6970001c880900a44a8008c080063d004490802a0800b3f016cb4804e0822b1f0000e08028080131902907080d2156edc01b85d10fc02aa080013d0800223019f6900b4080006508004cf07e24100ae08005814f6e54807804d19c01aa085bc190001208008101d1000241ee33800547605e0000c05f5b8004c2190300014166138000a0809b1700056480080c9067b000004807e08095bd000448801803060800660df8a4004601e96000860800641013a3c82d6,
  0x8013df001894805a50d29800d801d5b8013e08003352b2964844a07e56800ae08ac0400f40802da1001c14800c6d8abc00c61273500048114ae0002608005d5003a0480160ecec8001208000950340748036024138003810000670b6cc880100800151080016103a1e90080bc35e800520ea3840068516a04002e080051b02ab5880060802905000ce4803c0819f2700021c800c02e05c00e6080178d003af0801c1eff7800840801c99003bd0808a0801169188364800c04b8c4009e0807e79001d3880b402648001fe081562500053c80a28b5d400052164ae404e2085296f00012880420806899000cbc809a080044300d6e080300804423007ec0800608003b301d544802c080d93900131c800619a650000621c46c004c39149400180812e2700011480300800cbb173cc48014051bb4000608065f3005bd8809c085aba10001708094292848001e,
  0x42dcbc0018080111510c62c800e418e10004c0803a2704d4d8815e080f01f00027482aa08072e300a2a880b67249c404680802e2501cf848046020ee0001208006530224f4800e767a200010080349d001d408050040360003c0800b65103408803c0ae370004c0804705003df880540e55300002080f689005fb48004124f5c00183645240018083511100045c80080800abd0089bc800a08001010f88e080620802c2301b644800a527a48000208006fb056054805234ff2000c848bff00472080040900c8648018028df4003c11a84c01aa080016fb40690817c0802773003bd88022828e64001808003f507a73c803608011fb0031f880600803a630035b880207a7628000a0800be902358c802c08001bb08001d305ebed003c47bf3400420800fef047770806408024d70479288072a8df44003208008ef00632080540801f750b32288024086b23100011080300800599005a108042,
  0xcf944000c080009773789c801001cc8c00c0b6390400120800301027c188036a540bc00180802f7d006954803e667100009a0952c93000024801a045218001c085a4bb000120800602ab1c000608000a70376688032096e1d9000014801e1a42a80016080078d956cdc806c08003d100495c801808031db0004bc809eac5868000a10212c005c080208906ca04801c5c7924002608010fd012a48805e06d224004e08001510b7b7080060807d3f00081c803e080011900f5c8803a01af34003e08654ad0000288612ab35fc00d20800d69010eb08028080012500ea0080960f2d6c005a01a52000ec080065317b2b88012d5afcc00ae080023301a878804c080287500525080204a64100016080b6e10050ac801e0426d8000201b874007258d1a000281807b000200800455080047f00d571001c0801b4f0a2c18800c01af40000c43b4380066,
  0x70f67c014e08a5f47000030816a4d8edc036c02c8e4003a1cf170000c0800e7101f8d880180800fef00ee68807415dc400016111e4c0048080dc3900408c801808003a90fb31c809089bd6401be0d08880072080472900133c803415a2e400440fab1c00340801343002a0c8038080040f3b854480340f1404001208003fd008700811008146b70005e0807005a6000038080055d32bdb0803c0802b3d000c58800408006d32f79f0802404909800a4a94c800220080011b682bc08072080224f09ec04801a08046df0005d881e41727a000200801efd006020800608068d700b20c8016026bf8007e081741d001ca480a2080087125b13881103240f802dc03faf000a6080069d102f0c80023f6c80001c080023b080043f00f619002a0683dc006208003d700ea1080040801f39034e488006080029302e3748032052148009645bcbc037808004e10090d48054,
  0x68ad8004408002cf008a40806661006c000cd237f4001008b6669000024808608157030006708012080455504d33c801e080468b02fe908046080065303753c804802aa7402720233b0000a06f69c003808021dd000e6c81e44935fc0096080064703dcc8803208387370001e4801601e9d8002c08007c9551350800a0800737032d9c8032080def5000458808801aa18001208025f70036fc839c080429102a7d4803c0843bad000054801a0803c97001c608072134efc001c08013df0a0e248014229994004087eff40026055d300030030070008a0801a7b0022ac800408003ad01349480440aa8fc00120809b59005728800c3cc71000780910a0002a1930b4021404aa3c00ec06dd6c001208625eb00018881140847f0300008080400805d6d009f008002020e7c001c735dec000c08000670e9dcc802c80d9ac00040802e39065a248050,
  0x80003d070ba8806eae779c00101fe6cc004a0801e13002a98813c1d2c20002a08011d104965c805008054eb000e448042080051706ee188006082075300038c8094ad552400a26991b00134167338005a0804855001e5c800a0800a6f01c2c08494080c8b70005a8810e0ad45c00107441a4003208009a904c3d8802a0824e8100061c800608165c70000e88022089d94300009c800608005c90bcce8801e18e88c000608012af000d8080061e3f0c008c080346900123481360801bd10e8710802c0a9738004c0800833002d00802a0c8124000c080b435007cbc80bc01c33c00420800e5d005e2880f60800f4d00235c83fa3e3e080192b8d76c0008037d8c00248b6f84002808033c100681c802c080163923db8480120802e2d025210807608d4ecd00008480180cf03c007e08065a5014928802408016090abb10818cbb0a5801ac092705d000020807208059e9003d94803a,
  0x8005170083cc803c08044f9007684805208033f1000f608012318954008608003e5080049d006eb100d808001af070d0081747ca158002a02761c000a215e50004208005277b159c8260046dcc01740800949003c6482880b8f2eb00000480160807a1b003408801e080002b4c773c800c084911700008480080800d2d00148c803a08000bf080041b01dc710074082e9970001a880be08cb98700002480e60551c000400c2ac0000c0802669007a5880d208051c100030c80202e45340132c86a2000060801e25017dbc80302667940058081a1cd000b7c8018080118d1a8404802608001370ada8880c408af6d30000c0801a0804f070138ac805e0800e6b001110801e0800ce34853f4806608007cd03fa9883fe288644002eb9af30009c25f368004adc1704002a0800139394130801e1245bc0028080028702f274803608009430a4058805a13b45c01a408008230d565481e808003fb024ac4803a0467580018,
  0xb3634400a808056ad000ea4801e08f0d8b000010803008025bd0056908034038cb8004208003ad005f4c80020800241443a4080b2080061f1a945480de0811e57003de0809e08bd9c001808048590311748024080085d42478c800a08001c100bf58802a0800e2f66b28c8072345960005611fe7c000a38d42000080abcb0006608000971bb5848022080165500f240811c42c8a8003c080016700e230805a0802c8700682c800c373bc4000a08000df0a3a7080180800647193f808062d274fc004614f310003005c2b000207d28700088080090705958080d419a528015c0800b99006ce085c20800e0900615c810e01db80001208031b1002904806e080346307be808022080050b0056ac80420800139549b8880680801bef002c78800a08003cb825b1c80320c5270001208007b51e649c802e080253d00df50800e08061ff0205b480100a8a31500000c80320801307000d90801008043bd01fa10801a,
  0x19ab80024c0801e2510ed98800c07ce9000aa0800d85373d14804608a1500060080b1dd0002708084a002a8002c08179db000e5080720813fcd00037c80342e2f84005c08ba09100002c806c0801f7500229c800a0574e00002080019900efb480420800aed077888804815362800729085cc011e08007795caaf8805a023eec00440800b4721512c8096bce9c000160f300c02f09b5ccc00c44cb69c019a02d03800520800af10026348002036ad0003408019ed052ba880900806bef00889880b60810505001b4480d008051cb000b4c80860802fb301d210800601ba64003408001eb03e01c80440388fc0004080253105cf648014080064900622480ac08df6c000e080082703c0b0802a0c5b8400580800089038214800c151d64002c080d95700369480a0080055100324c8012080014b0e4df8867417b0d00010080088308ead080206b0e10002a,
  0x80022d17dee0804271df1c025c3a8bdc01321b6900000e08003e5029854806a042d50010416d678001e080227f010834800408030df000eac802025da1400703e1414004208d8a0008408012230250f880020801f670013b4803a0801b31008520838c086aed900005880060745fc003c08298b7000d3c8028080768500b6f4809ea17848005208006ad2ecc2c803c2aa59c02940273cc009208400bb000050800c0e8978006403ef10005c08024790009e8803c0803e650010008042082aaa90003ac80541d552c011208001f308004a300fd51000205f5dc0016aa478000060837775000114804213035000380801bd70809808072080116f000d0480220337f8025a080abd7000ab4800c08b8dc004e07a99000541687780004086f3130000c080562aa64c00060800139010b5880460801c81008304802a0808461001c6880480585d8024c,
  0x422fa000360bd534002a0823b490006608014b3c0c800e4080047f84bfb08076080c88f001dc4806e6f52e80022080160700224480a8080010d00d86c8012081aa070013b0803017ea1000de0807e550007bc801e08004eb0151088018080154334dfb8808a080151f18b34c804401d36c000c17fcbc0064630d8c003c080007108000fb053b2d00f201a05000d208012bf0052fc801204b8f80016080e2d900417c8056080016f2fadf080040802905024d088072022c8c002a080094d0d5930805406562800720801cb7054d7484d00279d4000c8a6f1c001e080139f01a390803408018fd000fa8800e5178c402640360740022060120000608001e75b21ec805008007c90229fc800a0b36a000301256400002081990300035c824c0346b4005e021ac80002090eec001c0800e217382c4801e080406d000c90804e080adf3000384800c0a244400ce,
  0x80f583000ee880ae080e0f30001bc802008016f700f7e4801608000ad080011b03ec41002a0907bc001408011450010e4803a30a7d000268b76bc003a080470f0008108066bd789c002a05ce50005a96afec008c1ec80c007608012d102b81881e80800151029eb882e848b3a8033c080049d1c4c60805201d34c005a0803f5f004c38802442eb8000560808d29000554804618ee38001a2a2bb4000c08002391918ac800c233c440012603bc0004c0801025133338801805f1480042081ffab000684802409ea6e700000c809608000fb084c00805408d82ef00001880500384680214080607300159080023b2ffc00b208010c10037c88050083343f0003e88126080013904a31480e411e9fc01b065aa6c00fa0800af1019ce081a00800985143660800a08654a900003c8048080392f03009c800c0c23dc00180800a570073ec808c0805363006bd480ae0800f250774808010,
  0x80ca25000ad481e6080199903c078820a5519340030080010d01098c8054080e053006f9c800e0801eef002810800c06ef78009602f9cc0072231cb800cc54247000183e9f8000520a36abf00000c831e331f2000aa028414001c08028070f120c8036080010708005e70118f9003680975400200800a3108915c802a08023dd016c78800a0801e07003684803802b42c004808000a302c3e4804690ca6800500838fbf000118800c0803b2d002ab080601c6670002406ff880018062ab8000ac14e5c00060f184800aa04f19c001c0804807030b94802a08011a1002a4881be0806ae10006a480d608002a5080060d007dd10134080bd6b000ec880c408004bd275a0084d0846f2000160e93c4001a083acbd00040080048ed658004e0820bf10000b4800e080109d052b4080100871e0000e0803455007a54801c080de290001d48002080178d008768808a032ac40016,
  0x82600f00081c8018314fdc007e4920a8007e0800301023154806608001c10daa0080240800bfb0117a880060a124400360828ec5000540800210d4340096693e30001e08003e506a0f480042f8554002464968c00120800d4f0020a0800203b2f4005418e68c00280801d95008fdc804a0800fbb00cbf08054080aaef005098809608026d501321c801e080094d0316408034080067f6c1818806208002bda79ccc807e13e75800220f8e14009e080281f03fe088046080016f455cf48260080528100188c82580800c0b17f29481621644b800f002594800c44d2e30000e081af9b00031c800a080266f01adc0806008001910800611018f01003c01c788003e080314501b5bc80e43cccd4005e1f11780026085a6550000dc8070080157f000bc48008080277f0912948028080570b002db4800808006f7002114800c020f6c003a08117910004e0802008067270024e080162cb4dc00c0,
  0x8086d700128880060808e750008bc807e08006f706bf808390395de002ee3e009c0034080349d0081fc800e0800dc700440080163fde3c008a48d5c0000c0801c990bad3880480801039007488800846f168000a99413400120800f9502bef080205bd0b00034080402100a03880263321c400d6570e10004a6c8c24003c0ccf8c0016080687100c918805a100006b11745c800e0800125041068802208011fb04614c809c08020ab0060fc80ae02e29000980846e730000a0805e09484ff00000c808c130684005408016bd0d463c80a0261294002a135150005a080031d22e354814a237198003e08026c302636c84f20803857000838800a9054cc001a08016e500b2a0800a08004e122a79c800ea57430005e08003b907e7bc80d24f71f00078321960003e029f6c0042080009d08001fd0231e1000407fba800181c35a80056080974900182c8064,
  0x27e35c005408008050045ac840c087437b0000fc805a02f178003e03396400a20803d4301a8588042c4df4400040300b4005a08001910570d88008080006d023a28800c05d3a00016080e593000a748074081e05b00026c8028214e54002c08002b3080031300a91d004689ae2800b008000df04607880180e2118008208017e90a1d0c80da080232f0334308030a88bd0000a10be7c000878f0040004cd9aac005608003ad0e6878800c0733c0004e0804a03008eac81ea08003fd0ed570823c8e0468014208001af080073700ed5500bc08001c909194c80d01d0ba400022acf38013008024a1108108803009737bf0000188096080031308c8a48020086447b0001c48042080018dbf9d98800a0615e4003c08043c7000ec4806203578800100802b7b025a88808a081ec590000fc803804e74c005e08004ff005c28805c08007c3007960803008003b30218c0803c0800bb9013b388060,
  0x9ba90005008043ed0059f0803c08010c104f32882a008006ad015298836002813801fea17af4000a0752e800184469b80084080dcd3000a5080080800c770086e080100264c0001a080755f00b2ac80220800c896ef17880540af1a0000c080008b075eb8802608031430211fc8088383f04001a08000830428d88028080081589e60880023e424400a047f55c00300800c6d05a99c804e082225f0001c8801808006c5040488840446a4b000760803cf100501c80020800ad91688c0801215e3ec000a0801c810219188006831eac000e080a3790002e08108040d900046086b8d9000024804217acc001620800125049b548048080013d08004490189b5000608000c1181320815808004d503cfb0813c0804787001158804e7c980c003e0411e0000c223e58008a08012b32850dc800c08010f135a9d4807e08023c501696080180800e6b0029f08006081a701000f2c8016080017b1d8968809e,
  0x502ca805d63cfcdc001045d98c005c080074505b07c802a0803235002470803c085cd830000b880100800e4b0684188072080103f058d1c8012080232704b2d0802604fc4c009a080024175867080020809bcf0034dc803a661668008a04958400120801a890a4be08036080c1970008048080080d65d000d8480125313100018092ab43000020807008015cd03bf40801808005d508f0d0807e168e3400180820a4d0000e4801a080120d003830803a100001d1042a48020b03134017a2710880124080086975924081f40801b2514c7e8812cd5a900000a11a0cc006e30efb0009a2bd6640018214f1400145ade7c021a955bf000483606c000a20fe27400549454ec003608002775707f8803e03a844000634a260002a08001c908002f5014c0d00120800935002648802208049ab0184ec809008017ff000bdc803c0812ee70000fc80062cec800018,
  0xaaf710001c228858001208004ff067fd4806e3b3eb8001208247090000a480a208009f700b9f0804808005771524a0801008162170000c0800625feb4001208003b9094b9080c60801393020f1c8002bd2c0000880353d00056552914006a688e90007808004c7014280800e26c02c013c0800bf50076d481a40802c9f03d5cc84bc0808ac100027c80501fc07c0052080032900a218801a31fbdc001c083345b00042c80020846cb5000118801e0801021001d24804e0878c91000020801808003d700a430800c080020900cfc880a008061130002e8801e01df94004a0f8dc800900809319001268803408004c1006240809c08001b1103b78802a080066500f93c8056080014b0371a880b4080063d045e60803402587800362d600c00680800593018374802828eb04004227031800140850233000080800608004090b97948022080039701263080180801087008400803edaba74013e,
  0xc93c0c000c0d3164006c043e0c004208065b9008418806840f568000608002b308003e50183ad0006161f30001e21537400120809cd90047b08088086f77b0000c080020803e410286f4800446f284008056108c0034077f7c000e080240501609080c408031b100a9c8801a08000592810a4807c0cfb4c00863f38f002340b4ea8028c081124f00021080060804633001cd480860805d13008d5880420800859041a8c808208007cf0022b080b40800f4d0291a8805c02ecf0001c080009730c8e88014a76ed0002a17f054006c08009431d7e8c804e080007103c998800a111bac001a080003b9e6540809c080034700908882025b1d0c0012084c79900012080022c06e4001c036c9c001e02fe98004e04ea5c000c18e2a4058408170150004948030305564003a08097d30035e88030080268f0006d8800204b8fc000c3bcddc0066,
  0x86191b0000308078085f2bb00012080de08047890006cc805c046e940406082626100006080260806a4b00268480460808551004998804a080122b03f7f4805e08139670004c880860802327019544801c084de8d0000b4804e085127b0001c880e608024410122ec8046077400004808001a5210ed081e80275e0002a023dd400180712ac004208044830051b880160804de1001c74804254e44800980f8bd8003a080010d00de54805a8080b0001a02ae1400240815fe900242c80e80a9028500000c8044080017b023d5c80162783d0006014bb90000e080c64f003e2c806621312800a8080563f001438813c08006470056a083060801f8502ea4c8006080040f0bd378802003c5c8001e0811aaf0001f4800a080045500cdc880842bddf0007a08002f50800883004ab5005a0801471000f58801808042800d208000fb047254802eb19618003c080cf4d0004e0825e08001e700ac4481d4789e4c0018,
  0x811cb900170480200801e0b001e1c80400823e550001148020020d8c000a08001f790a128806646fbe400660800ab501968080cc080049d9d7bf8801a08006d95466dc803c02ec3c00820b8ea800180800d01331e48801e080020b01b7a480480348b40036086fd00054086d58500010880480800067080026910240900180800bf547f6e8804a08042d30030bc8070031f74000c0447cc00b00800f6700c05c80f0083d8850000ec835408005bf09a4fc80cc0800b29235cc48118080143b002cdc80621dd838004c07cb90004808001370800167017ac1003664d40c001808b0bed000024806e08000fb0543c8801608079b1001a7c80c608018d70018f080b6cf17b4012cb4d1ec002808013bb00684c806e01ebe0000a08000e5277fa48030961944002a080024108003a90106f9001808004c702b1b8801a11c254009008184c9001174806a30750000200800af3065d40809c7201e800ac0d93500030,
  0x6241f4004c0a4a64f00000c8074056464001c0373ec0056125f78001e6aae9c007c85452c005408002f901fb54805c0e4d9c00a802fe6c0094640f140044080660700256485b80805d470017a480ba080590300698080640800ae51831388036a5df14001e0800cb509fa50801a5a6e0c001039609c005408003cb0800443009415002c080086902a4b480de3a87000094080a7d7000c18804e08007e14f2dec8002080047f35f5b8805808001e74a6028805a080029308006b900bf7d004e08005f3018828800c080009d0800281021de1000c080005318e2088032080021d006b2c802a0801091001af08022cb9844001a0b5e080076249f0c004e080020b08005b300be51000e080187700716c801c2b731c002644de50000a37ba2c00980808fc9000ddc8034070524007408094c300035c8034080026b143cc482ae080064d0ac7f8826401ced001bc08002810658e880460242940030,
  0x42a6c00400800bdd998f9481fa03fa28068a085db4500007c80a2080010f556d508010080029500ab90802c0800f7f03c268801c030180001a08046810098b480520800007080039764efd9400208000950365548010081c13500126c800c08025f708d14480120f92e800860cfdfc000cacfde40004097c0ef000024804a08004ff01b928801c08000950800641028b91004e080283f00969c808c479494002e08002650c384080080816abd0001f08028053e20001e06405c000c031d4c0006026e80001e082ef0700047480300818abb00033c80cc0420b4005a08003cb41bf0880260800ae50220c480780f062c00040d734c005a080183b034e6080cc106668010a154de400720812fb3000d1080d608018d10032f481c2080153d01956080c602081402f0080033b017bfc803ad02f0000801000061110200801e702e2c00040abcf9f00000c8042080191501bf18803608002cf03e28c8038,
  0x8004fd01ab20804816d670002608578cf0000c4800c0801f750048dc804c08061f100030c802c15c9f4001c6cbc3400262974580040033858004209200400440556c40070082561900012c805a0cb598004806df080002142b7c002808016db057dd480620800151011750801c08215f5000168800808001cf345d1880885395c800b40804b770003f080e008044f9018a3082c88e72e0010401fb08029291932c007e07c1e80008054ab8002a11b0e4001208179fb0002508010093160f0000308038080039700e5a08076081410d00027c8066080366b0009488012080118d1992848032080031d0cfc2080120801349000c44802808000df08001390885cd006e08001fd799eb0800a157c14003c08006d97b55d480140800f296877848016080003d0b5350806c2984e8002a0800b9906f29480080803f3700b02c8046cc94f80096080580d0156e4801e080026b08002e701fa410062,
  0x6b2e38000608004c100446c802808074dd00885c8014080718300725c8034080509f00461480200801723000bbc803a08002a10b5c98806e3134a400120801b65001898809608029bf0169e4817e1c5570013a0a2b54000608007e104f51080700802d9d001710801e08001910098348044080011530988c8016081afcf000300809808007f70034908130080392f001a7083cc08007ed7e5388802008ba14b0000988052080002b0a4e7480c20800175026e10818c08039eb00851880640810391001f5080380800161012f20803408097b1001ae8806008004e105d7f8800208003fd343dd4800c0c1a1cf000004802e0800773587580804a9fa64c001c0801b9d0388ec80180801db30013bc8008037f6c0006080503500087880180851f49000158802a080078b0132ec80ba046ff000189c7540001203df840016080568d001470802c5fb2c80028080864d000cd882d208117370001cc81ba080254f069810801a0834f5700070c834250244801cc,
  0x6b110c0010080017506ffcc805c0800f3100257c810208000470ad63880e414bff0008808014e3079da081fa41b8c40046080044522a6a080b408007c9015018802a4ca064000208003e504f8e0801e143894001c05df9c002408c6401000054801859fa3c009c3489e402b4081eb7500058c81ae08005d50044e8802067f1c8004c08045610022e08014080038b388d688024282190001e0806a7500109c8040080004f08003ad050995001a059bc0003a080038f717444805a080033500fb2880440800bc3002cb08030034af0007c0801525007578806e14d2bc00de0801307013d2081c8080007f3371b080b80800577024de0801a08077ef00afb480168568c0001a6bbaa4000a081c50b0012d8804a0284bc002e275778001abdeb94003a0c9a2000480801fa5026730819e05d9fc0420120dec002408000d306d614801e080a9310004b0802c7a18f80030,
  0x8007c94afe0081900aeea003560294c400602bb314000c082152100008c801208078950006088052340bfc0008079c240042aefa0000400800e7d001f80835c029a08007008039a705a9d8804e55a84400180806449000bdc8030086924700003c8020076cf4001c05ab04002628f598001e0f6ac4002408000c70448248004080059301f014800c0800af316245c800e17cf0800d8204478000a0802e03000c6c802c0fc6dc002408cdd400940b4cfc0032080055100ef1880c4286bc003f0070b60014650ef54006441397c006e01df3000420812ec900013480060810e8f000820800a08003290129e4809e080010701aed0804208029e3002ce4801e04bb50007808003a16e0da081da080e8930005e48024033e6c004c0801fd300326480660800b23197dc0803e08093dd01004c8022045000003e01cda40018,
  0x8018eb1347c886ac10fdd0000e0a4f44002808000b5080015b1f455d001208000e9080013907b0c1006808004930083508036d0a15c008e0afed800b60d7494002a08054b301008880c4080065300b9a080621775bc00220806c9b001de8801a028f34002208000d301c920800212d73c00060804db100bbd0802208008dd0515348012080043f005148803c0898b87000030800608002f5005184806008060ad001e8480182df42c002008001850ddedc80de0914f800300800a6f0097b880a20881a0300002c80de128ac801660d0a640386b2eb80000a08005ad004554800802a21400ac08000710ba4d4800e0a2ce2b000008801e08002ab2f03e4804c1f7d6c0032080d32b004550800a0da9c400440d4d2c01180810cff00039c80c608236ad00052880180771a8002c023930000c080143301812880220800d0f073194800e0753e8003408000470582f0803e0801c5500c7e480ba,
  0x1639740078080014b00cc24826024b27c00485fb52c04fe0800a637152e8800c0800fbb067a20800402f3b8001a080399b00619480580a1afc001a4fbf4000a008003fb00a08080300816a09000f60801a08003132c34448114080030107a41c80121e45e0001c080746b000348800e081e4db0000c48082080004f131d18801a08051a10094fc80168193d800121310dc00180801297001cec8024025b0c0018070c5c0014155ccc0040080080f01914c810808393d900017484f416132c008a08003f5008f08805e0801c8b0097ec80920801a4d1e948882440801c9905f1008060080260f00d8c0802c0aa9371000008800c08038c5021f70804e31f4ec000a0be26000060800f070907148008080038b04399c802a082ba4500007080100800a67b4dc5080080800a1305858080049253680020080743f000538805408001af025a90808e08000594aeb9c809808366c100004c802808116a10001448026,
  0xb94a800901faef80104b59510055001f89001500800a810c9c90807408008db00522880300855b8000c139630001009ed90000801f0c000164bd5fc001e08006bb0108d880120801159001314808408000ad0a1f04801208002cf015918801403c86000240800b03002e4881181ee958000623b554003ec03f20004e080358f005b04800c081d8bd00007c80ac08009a93bc034801859832c00ae1189980074020420036a0df01400a803a32c00de08008f5065a008260080025108003fd0085c1002a080352d00343c800c0800f0d00151c803cb582e40042080025700ca5880840807fed0012508006080170901d08c800c0804b65037eec800401d58c007201ca4000360800d8703c6fc801a080ae4d0002208072d3fb64000a08004e11017188030097d8800120804eb5000c54802a555c30003608006f1179afc80300abd4400a8,
  0x8003ad08004c70118bd02880805273001f2c800c0800fd1035f94811608061ff008a98800a080121f1d3b5c8014c3134c000c08078970024ac8024080023900d1fc801e08022bd005210800c56ef780018693218006408009e303a4a0804a080ea7100679c801640f560006802dd90000a0806869000e64800897cf1c00480b917030000048006084193f00005080640800043034ff88068049d48007208016d301d74c81b00800e2f3adf2c821c0cddfc028e9f7ca0003c0801d4b0009c88004080030102e7a080060812e230000cc8018028a3400662141e80036080064701aed48006080166d107ca080260804109001ae48040080ded1000ffc8026081806b001dd88016205104003c620664007a08001a303d0f0805e080063d00374480e664a648000c0b3c9000ca0800ffb002f4c802a08043cf03eb3880060800053baccb4800808725c00822b53a8004808002dd00d72880840818365000570809c,
  0x80008901de14802608009f51777e88010029c58000c02a5d0001408000e50ed2d8801615ea540038284b9c00340801e95038e148008080ca07002824800a08004a30454808054081f7db0003a880480ed88801d606616c00428d173800365b9b34003c0ca98400107cf4ac003c0800d8d00a71c809008008f5020ff48060080127303cb7c82a61e92d001ec01975800208df1e8003a08005290116ac80020c32e000660802f410051148006080078d00a8e8803c080058f00ea108036081c373000d9c801008001332720048036060a08001e08442b50000548014080065306f29c800402a90c004a08001190291c880600800bc3004738807c82ad600240080422f000ae0813208717400320801b050012c880a608004450241bc8026022d0000a2080284902f4a48036948d90000608002b3080074b009b8d005e0931c8008608038d500874c80a6086bde3000030808a,
  0x9ed58001c0800c410021c08020080020b012400802e0805ae501158c8192080c49d002580807a506b9c0724080007105f94c800808009adca6b0480be1ae1e800484340b8006808025e1004b6880426babd4002a043e80001288778c001608001fd208fb08006038b5c00204d9d4c001c08142bb00027c800e0804a8903f9b08010d01d9000060f636c000e08002a508004e100fea90040080dd7d000288800c08060bb003b7080d247f6640078080006508000d3159e0500320c31e80006080e8e500051480161a7a80000c080079d167b38804a18da74008e0809887003f4880020808d850001ac80f608013f90053f8811a0e77fc040e08180950000f880d27cd5dc003608009710068c88058080b23f001338808a02346c00540801bef00c39c80500802cad0024148012081eeff001108800c9f7e20007e08c2d7700001c802a0801ef704367080660809505001ad4813c0802af101680c809c,
  0x2cb5c045c0820a3b000f9c800e0800bfb005fd880100809b6f008928803608014b7023ea480549f560400661e2fe80036080222505afe48060181aac005a0b62c8002c08115930004708078080193317fb00800c0805617025dc8800c080013700be30802a08042cb0017b480245e36fc00460c95b80014080033d2ef18080661c9eec001e,
]

theorem S0 : RSFrame.seg 52065179000000 52065179997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104510504114514544154455514545054514515114515514555545514514154515514115451514555515514515154514504115514554515544514514514554555514514554554515515554554555555514555554554515515515554555555555555555555555555555555555555555555554555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065178991808 0x0 D0 8007 = true := by decide +kernel

theorem F : RSFrame.finOK 52065179000000 52065180000000 52065179997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104510504114514544154455514545054514515114515514555545514514154515514115451514555515514515154514504115514554515544514514514554555514514554554515515554554555555514555554554515515515554555555555555555555555555555555555555555555554555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065179 * 1000000 ≤ n → n < 52065180 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065179000000 52065178991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065179 <= b) (hhi : b < 52065180) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065179 52065180 RSData.cov b hb hlo hhi
