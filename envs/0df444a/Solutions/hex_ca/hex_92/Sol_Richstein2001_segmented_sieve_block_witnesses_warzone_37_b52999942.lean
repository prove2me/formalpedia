-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999942
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:33.378641+00:00
-- url     : https://prove2.me/submissions/21c27479-57e2-4a5d-a564-4787647dcc18

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999942. Every even n in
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
  0x540678002008008ef00b648802e053e8c001801c98c003c080084102ed3480240801e8902c004801e08001bb08001e701e6c10006080833300042c80309a2abc005c08017b90035bc801002c6640044080d0ff00029c804625eeb8004808004cf08006410044e900360800b1b24957c809238f42800480805ed901d97880e408030fb086e7080160802a6d01bc3c8260088d22d000064807008049e100a14c836803b2dc0346080146b030e2880660c0ec4001a0800089080051b02078900220800ac100366c800604a628003c881580002a09db3c00020cc388001e080aeb90006c480220804ecd0002e880f208c07ff000064801c3e0b14000c2edde400260820b9f000458800608156070000d4803a08005510064f8801a080983b000a7c803c080012505767c800c4a342c00405feaf4003c630aa400360800aed09cd80800208061f10015f480042bbc0c003808062d5000cbc80d6080e61b0011e895b0,
  0x80099b002d00802008000c52754408010487260001808000e3041b508056084a54b00011c809c08010fd0179548042081df27000118800408002cf011a00801e0f132c001a080020b154ff0803a04ec84002442036c0060080392502565c80c20a0179900001080d808263150000a082b20ac33c056808331c002696e4a00010b24dc0000c08013f9002418800e183194002e0800377220650801e0801c2d0266c480140801381001aa48004080f421000534804207d640000c09579ff000018803034852800f00548580030080025108006a300dba9003c0321f00002080221b00e81c8028362f7c003e08001670fd4c0802a0808f6900631c8022080120d004c088002080014b1bcc7c805408002770b456c803a080096b00de48805c08578bf0000d0803c080015b0164c883660803a27029c74804e0814669000430803004529005ac01d2d8001e0800407014d44802e05f8e00002bf309c000a,
  0x805999001320801a345104002a08018d101db78800a08220250008348080082e4ad0000ec800a089b5000ba08005b3002d84800e0800eb1016a20800c6a0568007c084c7db00027080120801ec10a254c80020800d3d0e0cf8812606033401f0205be4033c0800d690087e4804450fb04006c0346dc005ab24c90002a083e4f1000424805419d03c002e1065a80144081cc8b0012908056080009501bf1c805a0800acf0124308082080015d04fd94800217b598001073dc58008627e864003a08036f7029568802a080c499009da481200805323019cbc802003c5e4001c0800e2701640480500839ef50004c4801c0bd6cc003e080366b0675e8802a06292c00160603780080081539b000638848008001398c1718803605d5bc0022100002f74050880321966ac01fe0506480238225678002621d12c007008098f5000c6c8018685c8c0006,
  0x80824f00a6f0801220087c003008025310060a4803c02e7840016080518f01633880140805b1f0002c0800a3fda4c001e080e0d500015080485bb72000900801a7b0e2ec08018025b3001c80800287014400803808076db01b07081f808004936f98e0852808123eb0005b08022101214004e1d0b500002abbbdc003a5739d8008604f5dc00720801b3b0028e8809c0804dc90233508012915f7c00827f4a48000808001a5097978801c04ce60000c0a88b800660888cd500014480300800b151cff5c802cc6ec3c0022080022dbe2d80800c04e04800b631f65401780348e403420a6a880230085eaa5000068801003b028006808082d50003f8804802729800402b87c8001e08050c900474c801837d79c00080800c9d00cd3c809a08b17a9000018807e0800ce316ef5480d2080edf1001ab880c80801df90106a8801e080010d01462c8016,
  0x800a572307e48072080c81100303084fa078e2c0016080fe4b000c30844a1b7284005acd79280018d9f7280020080496d0008d8800608000c702eb1c801614ca00008c1a55280094a332c000440aea1cd000008800c0804ea100046080220800199080074500bcf500500610340010080017b41c18480020801f1b058dd880763e727c000c24810c00140800aa900448c802e0801597136e3080385c50a00004087636100013880a2080c8cf0008ac803008010fd0be5cc801808063410165b4804e080036d2028a8800c0d88d0003e2e45cc00720800d032a4930802ad6ee6c0018033a6c003c080a4ef00313c80780ce65c0060600d9c01360801ebb0886088554a1ea3002345a3328000ac3aefc001a08026b3000f40805e080337305520c807a08023dd0057d0809608002692e5f2c802208014a10067e08054080221b0012a8802438ded0003c91a1780014,
  0x8004a902463080c8080009553174080540800c91001bc880a0451f980030080004f08000b516432901708a4c8800ac1ee34001b008034c90202e081260805071000b3481880800cfb016c9c8238244e0c000e080e5070001488058083f03d00007880260348440124080009712ea6c804a3296e00010080001d0800067278d010080080d1e3002c0080180a5ad000060800241080038b0063bd002a0801a7d00feb08016640734001a147410005463d9580148024e2800320802f8300107c802808000350e4e1c801e9af5d800024f40bc001008039bf00291c8048080555b00738c800c0a4e44009e080008303b1a0807615b34c00480607d4004a11dfb000ee06222c00420800b290b0490806608001850d09bc80082bbba4014a08004cd0137008028080008301f9b0801a0808eeb00f7c4801e037c4000420800d3f00143c801c0800139019dc4801e0808461000798800c182c70001e,
  0x898a9b00002480021ce338000a080024b0076bc80180802635027744804a08f2d8b00001080fc0805a13007ac88028740538001208001eb01194c80022cb220002408000c5020558807209bc9c015a08000e997644080fc08639310000488008bb1ae8006c0802333004b2080420478fc00245f100402ac089d08d00005c82ac08040eb00442c81da034090000a03351c00800987740058081e0d3000bac800c10001b70160bc802a080002907a100802608002c50395bc8016112c08000c0b1810003c0803ae1003b2880360252540018071f64006e38308000100f00600072080052700683480243637d400240954c1b0000248024080001f0a02e4800c0416c4003021ac8c0090080034700ab3c80685a5c1400480e7b44009a0801da7010098806024b05800361b996c003c08000e50126fc802643664800160800a85039d5c8006,
  0x800e57007b088060dbd2f8010e0824a5100010c800c18000117afa9480700630e400020801f01050180801c0811f05002478804408001df122b4080366bb394001c73cd1c007e081544f0002a083e0b6a9e000840b34e7f000008805230f2040026080008304d8a8803a0800013080001d0dbf25009e1d06a8005408000a708001e702885100d808bc4e5000020812c0809e87000bf88154221220006816ed9000300fb45000306fefb00004080026b0194e880120802e5700fa14800207d420002808da0bd0000308014a05548003022a678002a0802773007a5c80346fff24005a08005cb0914b8802c080051701c60080be0800ad9141e9480180802a65001074819808025cd0302648660271ecc029a080115900459080060801b371cf53c800817b784001008046c900069c80200803c0d03d07c80120803df300bc5080400732900026080254b01e62c80120204a0000608002bd06aa748094,
  0x81088b0001f8803608002a135dd8c801ad12d08001c0800b2d024000804e52dab4003e06b13800160948fc000808f822500002c801c08689090000b4803c080018594553480625ceb3800822b2fcc00785d176400722135a0003c080063d2f0f888122080081503c6d4804601cd28014a05f73c00a208008230105c080a408442610000388126082261b000364806017bd5c0226080026901e720801a4c1f3c00ae08000670800647034a9100ca08002c5006f54802c28896400600646cc005a29167000a8080a76b000160801608002f908005bf0088a5003008003cb0219fc800c9675e400b4080727100675c80680809f430083bc820408007ed006cac81440801d75001d5c8028a0b864001808012b3011c7c80720801c2d059cd0800c08049df00da8881020805a17001b9c82d6024fd801e2dbed04002a08003f100701080f00800427a5559080160800935034bb480061053d80020,
  0x805e0d01a2f8837251fb1c0002080eab90056c08012080067f0029a4801c080166901ca4c804a080048b4f8c50800a09894c00740809ea100147480540801ab112281c80b208008c30051188014080183b026b608028080006196cf308048361d40000208000a308000e523333d003a08006d90387788038080115f0015c8802408001df0471108060080c3b5008c5080720800fa104807c800608002c5c68720805808001a50800265062371006804fbe0014a6f6c1c02a634238000d6023b5c03f608016a91473a88014080147500ddc0802a0800511008f5c801c5fb32c007e080095f01945880080800ec3001808803a08000fb0184d4802c808184002e1f77000008081690f0007708088aa8e60006201f7a4006a080130d00fa3880980801319010a18805208002a500c534801208003350069f0806c026ec8006603429c001408001b70382fc80120808a23001420806633ad9c000c080072703c5fc80280b973c002a,
  0xa1f4bb00001481360807af90002d083b6080ade7002c74814208003a900ace0801e080454100051c8014080313900f964801c3d1bd4000e17bfa8006a74609400904723bc004a08008150030e082ee081ce8b00158c803460363c000801e6340016080015ba12b60800e8d91dc006a9a35300014bd3a580004080003b10a10080080379f0002a0275b4019884844400f00fb5640052042ee800ae080934300fe1c81ce04f83000e688d27c003a10c9b000b4981ee800a401fd0000a2080c3c70025848012080015d020458804c08155d5000900803c088b52b0000a88006093084100000c813e0aec00000c43c69800180800175022b18802a3de12c01ee1774e8009c08000a705e8d08012080095503148c80220851ca10002e8803c147b100074404038002e0800e9511eb0c809e63e290002e03723c0276,
  0x80028d62376c80060800017379e48802a32fa9c00a809f54c007a080109d103d90801008021970441f0800e03a75c00520a5750001e082819b000234804e060168004208018490c2814800c080303702295c800808001671cf00480360808d0d00ec00803408d9d8004208020c501755c801208000b5017730807a080164f02aa6c801609e85000200607100022081307f00023480600800c95272904806e08009430045d0830c080655f003ff8811e09e19c008c054b14003408000c5058a7c8012165fa800a8030f18001e08cd6c300002480e608009eb003be0805208088fd00029480660803cdd000bd080ce081550300070c80ca082dca70003c08096bdf20401ee081df45000fe8803601e0440088080010101e9cc8030080215b0029dc80260af87000287c25400018080099b0017d080b0080ceed008e3080b8080229101b0c0808c0fbc7800040edd20005c08001b70800257015ce90096,
  0x8026c903e9f4800e08047bf0037e880540486e00028064d10001e15788400021310f0005e0802cef00078c800608003e512a368802a0800fd300195c80120800779269670801408019db07d57880b80800b23004878801a080012508001750273950036086c44b00003880120801163000f74806c08000f10800329044aad005808032f9000a44803e059dd0003c08002690067e8800c09cda000ba080416b00239c805202104802fa080061f01035c85ee080006534c03880200293080010094fc8001a3176b4004052bdbc003808014a1016a3c8018080025f01432c803c02326400660809b630008c08012152b54000c080044f026c3c807069e73c000c080028300d254804a036aa8001ea6dc4400d608053db00033080202cd4f0000a08004270292bc8006bb2150004a08eb96700004c803660df700258148a0005aa0800dff145fa48074080092b009974801208008bd0282208016,
  0x801e6d115f68801e08038650058148032080a58b0017f880e4080025f00682080600806943014420802e0800185080023b04880500380802a6b0009c483ba2d892000220ba36c00028a077800220227ac01400493b4007837a234004610d9b800065b0e3c003c0414240086029468001c08008e144cc7080120800269161cdc804e16fb90005608815404425cd4e0002cd9d158000c375370008e4edfd40074c3842c00960800959172580800c08106bd002738802a080050b00ea34801608074b10009a8801808019b108c6e8800c5d42600084080786d006738803e0e2fb4003a131da801b6080f377000a8c8002080044f003998800a08042530180b480380851b0b00029c800a080160f012420802c21b5e8006c0800139015e508094080033d03736885400800377558468825404a8600006336f0400d20801d7d004250809c0810f730001b8800a,
  0x801a3500193c80e408048b903457c80a004b96c0392c5ec2802fa0808b07006cc480400800293024924800608005270b5728808a08138010000fc8002080155f008d70800a08004c7016b548014080a511000224803a08000bf01cf80802a0800e6b005a84803c0471b4009c080014b03339c811608004ff1fe31081420801e4903b13c802004f70c00120cd8980036080690100a25c80103497ac005c080510b00e854801008991c3000054801446b94400be08007f71e7c20809c01c158005635049404cc0801d690036cc800641335800321f4314000a12126000507b04c000068aed14000408005cf053754801808003fd014844803c080008b08000c707d6dd00f62b831802a21d3b3c00a60dd7a8000865f19800605bccd8001008047fb0166088032080024b01613c804c1cde8c001e08000530376e08030080016f0800259016201005c080a463000988803455bf60000c,
  0x931bcc00200803cdd002e0480dc080018508002ef021175012e080b819000170841207635c02ee0801e4d001bf080124a037c002008007ed00f6dc806010daec0046080075720c6a0800e51088c00120800f43129fa080241f712800160800cbb018dbc81800da4cc000808014b700356c801608074fb001a108030339810001e080075503732c802008044d700502480420802b3300cc1080120801d2102b5a480640814a2b000114800e165ae8002a080038b0041d48024080095909bc4481ba0804bb501e4f881280805b0f02e2c88234081c63100178083cc080033d0d5d588150080019900a028803c1e109000340800a1f004068800615465c00481de50c005a081f745000528801e7fb804000c3b1324000c1bfe4c008c06369400400ced6c000c148c8c004e263b20002a0800eb91695cc802608118a3000440800c08383f90001b8801660402c001a14d238002a,
  0x95eea0003408000f103b35880c01bd9f8000297eb0c003608005d1003c88802a081392700049c80dc08001eb03f7148078040704002008055fd0002b4807e02be700088081c4bf0009c0804ac9df640006079e200094689418006c08082f90023a080360801d4b102f24801e10bb28008a0826261000fcc8024081d4ef001b8480560a7890004c0804c73000d98802a01df1c00380800b6505b094800609be305000008801208e94d100002c802a080095f021230806017863000120801a6b0056e4800c080005991b78480d00804d6500135c842e5ac7a800be080018d062d3c804208003770800649005ec90014080166f001e10801034cfb0000e0410240030255334004c080399b00e37c80600803eff0006e480120d7bc8005c08003d7003da0803c022a080012373a54003c083b6e90000d480062e70000010080017f07d3a0812008004fd014e208024034f68005a,
  0x80030502d5908024043fb80040080035f18cbe880ce083041300025c81e64bb9800150912760001252e76400825d7e180084081443b0000f0812208011a54028ec804e080096b31729080220800287007b3c801e08000b3080015d07ea510042080011508001d30374f50036080017500cba0802008018672092608010080328d029400805a0801949000dd48018081849f00177c803c0808bbb001b8480740800989002b3481ae37d8e0004a08018d900baec811e0800de5004a10806c0215280074080684d000c7081aa34cc54008e0800e351117e0819a05108c018408000ef0e52cc800c08001070188dc80060345000002080038b1722948018319f04007e0eecf0005e08118ed0001bc80fe08049b5004558800a1a38a4001e06517800f60800f07004b0c80260800e7d0105d0802e2cdfb40032080004f1d9210802e0807121003f3c810a0800b577b9ee080b403522800a208004a3005c5480ca0a902004a0,
  0x800fe90032d0804eac206c00c8080011508007f7013a3d00b21518000014097315f0000288004080102b036450800e08006f7a894fc80c0080045d00466480d624034800140800527005c2080248ad88801a20800377009d5c800e1c2bc80042080538f028a748034081cba7001af4802003babc0070080247901e9e480381256ec00840801a7b00447482aa076fe00248081a11f0001d08010080006507f3b0807e0804adb0004ec801808000830d0a1c80062ae7480080031298008e29a39c007808152050001a4800e0dd210004c08047e10048a8801817e66800a80802e570070c880b00e10f8003c0800a9933fda08130100015b0dd58080ba08004433592a480200822b59000e7480182ad75c0006080238f001f9080280800c5f01b6c0804e12956400380806745003c0480ba0800bf501234082be2553a4008408046c9000b8c8058080599f001a948006080044fb92c80802a08113cf002d3c803e,
  0x801d3500b478807208008bf09d6ec802428f26c000e08030e5000ef0811802b86000bcc8870800a208001bb34ccdc80a8b7da9c0094080154900297c806c9665dc003604951800c80806b9f009e0880dc085b579000060800836605000900800e1d005c90803047d1d0013821e92001fc080c1e700376880c808003ad004ef8805806e4d8001803ecb8001a1b0274001e0803d21000c08805e08020630018b48024271f8c000208002097f1f808058080263f023730800808058b5018bc0814208001fd4b047483f2080017b0234388058982728002c08371f500011080a00800abd00567080560816e5b0004948016509bc8001e080cdc002c080246700a28c806c0314b40052080385702a618804a0809ca3000644827a0800a7b005e20823c08142630000f880240802e6f09ef20803c0803c2903df188090020e280040080022d08003fd01f9f9001802ef08006c3cd5c00018,
  0x2d3bc8002a111274001008001b1026afc800e0816361002c988042080d6310001cc80040800d130022148030047ba4000c0800d0f004b9c80504fea1c00e408020e301a89483b808003290c1cd4824c080023902a0b48002047fc0004caff578008c0c93b000ee0804f870158948132080058f81f210801a0800095121cf4803c0aea24004808002ab99dd4480280800233080074f0076150062020800001c080010f2a81a8801a228dcc003c0bbf34004e211280001008020ed00b46080020801a3f12a0ac8048081c58b000094800a091f19b000018806c10b12000624bfb6c00b80804d0f0002f480600812ea7000234803e085b9f30001908432050704003008004e103bdd4800a24b0b8002408105430005d08048080003b27ccc080d40800067023dc8804297a1d400102ad584000830adbc0058080038b008f348086849cc8005e71586c000217e2880028,
  0x80d9450015548314068d7400180b942c000a732ed0003803c040001608bccfb00003c8044080538301394c8004080b03f001bcc8008081f6a500008c80a808025310093c480182c8aa4002e0804f1901de68800e4c1aa4002811576400da4b930800180580a8001e080869900050c804236e9f8012602ae8c001cb515d40014080136700cd5480a60800653009bd080062a1fa4004e080153d000b58801a477c4401420800185031650800e080101f028754800a08000ef87e4008080041300002e5cacb4001808394e7000054809808004a30498948082853bc003a808016d90089d080120809d0100219c8566080074f0e7e008012b7f0a400360805cdd000430802e0b6844003c0800f53001524800e0800eed00358080580919b000660800c7709605480263b2b580070080020b00b8688026080099b0129bc8034c36f3c001a0804a39013bb08054,
  0x80051548bb94802e080332f001c08803c080006d3151e080607dee6000800441e00100080201d002820802c107828002e0800d4f389a9c8074d264ac00220804609001d40803e01cebc0016b1478803a8614a78010a0d288c005a1a9a80002e0346d4003208051df03a84081a2a7db34002c0802da904e74c800608a66c9000058802e11766c0030080760f010d9480260365b00036081279f00014c800a08082cf0007b080120806b57015fe4804204153800ce023af4013c080133704d724801e080033d047478804876d7180044080026502288080840802ab9016c18828014b09800e408019b500159083fc05bd8800da0804133000d6c80040a1c94002608000430455b0807204853c0006c466c0001604bcb400023149f00018080019906a1e0803cd5e7e80028269868002008d095100002880340810b950030f0826a,
  0x8269f90003c0806c08008cb0019f880242843a000d890baf0003c08009f50028c881ac0802af10025a0813003ccc001504877a0003208006ad02d224804208f6ddf000038812c497c60013c10000293f54a8800e03124c003a08005a704eb288074037010017e0801ad70075e48120094c79100000c8024624a5c00bc08e4cd3000044805206e0d0010a0222f40004080cd9f00237c80867b62d80036080179b14bffc80a80ef8940028080946700f30c804a080d973000ff88102080078d002e3c801c03dc5c005c02117c002808025e1017ea480d41158f40064d4d68400360800eed22f69880c0080302309e4a882dc080878f00945080b608006c500587c80ea0805827003d108042af34cc006008065f300ad84805219e5b8028203cb94003808020ed0027ec8022077910006208000b502699c804608001cf1e9780808c0af958000616c3dc0054,
  0x614554001e49d770002a108c8c0016080a6f1003bd0801a0aebb4001c1ec80400240629dc006804a57c002a2cf768007008002770620b880120800a9f001be4803024603c001a080b4e50002c08028277a70002c4f0ec8000c0c4900006659b30400ca4c2720001a08011ab1d72fc80a230d35801f06d5eb80066080052f0a2864802a2e1e9800ce5de71c04f2080ddcb0004a8807207c2dc00220800251b3748080480884ae700009080060800fb5003b4c80360cbd4800262768bc002863e78400783a5ec40006080013707626080140800dbd0082a8807e08001b17f0cdc800a080004f080031d1935a90030080001da7638880a201f674009008086170058bc80f208088d3014500820a0805921001e2c809c080029583a5ec802a01d5600028788bb0001e080024b08006d900774d00a80830bb1000324803e08013430062988064,
  0x80d18700045880220800eb74be67c80022b0a000018085993b00013080220cf534000208023e3017558802208008a50146648002082369300014080aedd1f3400fa08000ad0a48508150080249b02a210802641491404620d91c002dc26f10800b2081eac0014080011527e6248022127b48003c027540004a08002a10679c4800a08026270bb368801804e6480002080793f001a24801808002ab0433c480247a3bb4005a080008b08002591971290010080836f004218800c080348101080080200f6340008808016e100ab9080d204fb3c006c0ed6cc0018080ca070018e48032373360001008022e1007680800208001cf08b02480ae087578100002080be01c3d4006c08038dd06e66480420314b80036083923b00015c80aa08011e70080f880463745d4021c1000167081a1483e00800bb922451c80f077d7940022158220003c080015100cbb88018081b9370003188026,
  0x256410003608008dd02c7fc80240800c5f163044819e080262900d4a0802c08007eb109da8853e15f7bc006208687a3000038801e0801b65001184800a031488000201e584003c341d1c003004eff40006cddc90003c01edd80016037e240012b9ca4800025a9f4c009018f91c003a336f9000200800805437230803a05334c00980800a9f00172480100800eef00792c806211f79800881444f80096093de7900000c800e08023ef08bdf08066080325d009ac4801e0acaa8010c08058ff0009f08024083cb800621819ac000c13ba1c00400800301bfadbc81ce080160900d2f0835029089000e2d8e25c023408003550589a480926bf3c00006311b5400542c002c005436664c002401b3ec0004027504000c0800af101b7ec8084080303b02313c802408001c108005290146ad0002080115951e6188030,
  0xb211400340819b9700011480061802b800de39587401a00800b1501550c818c0a1e2402e8080f2b9000724811a02ac10000408009770024a880506bf21800463b13cc000e0254200006112f0400c40287940012080010718e448800c080020b01905080d208007f70263f48036290100007404bed80012082d1f7000664802e08107db0014e88006020c4c000c08006f70029ac80501045ac008808011ab2570f482b8bf4e34038008002a507696c823408003b3007da4801c0df8b400780802ba901debc8038191bdc00701455b400660800a5703e958803201f7cc0016be05a800080801835000b98800a0807f3d002fc48048501f8400800a6994000c08be4f300007c800608002e7d0c640801e363904001808b84c006a0474000018080ac3700cab0801227609c005a0800b15005628826408222550007b080f0,
  0x880524001e0802ab906a5c0801808016e50bf010800c31ec78003c0800aa9106f80802a08000470df31483c608586003600800bfb0017a080120b778c00020cc4b8003408009fd00f930804a89d7ac002a08c6661000028800a080018d06113480540800097023ea4803cd7d324003ccce1fc002605f8f000465eb7ec00080800b030aa0b4803045ca24002e15427800aa080c0190032d480124b63a000240e55280042081641b0003948120080569b00430c80421c5c10000a0800b5d003b9480d80801ec7003cfc806026efbc00d47b6634004e8cf52800e408016d90ee18084d20800851007eb48128145934007022c11c0048096102100000c803c080103d3801fc8008053a34005845ffcc005604668800040dc830004219af34001a201688000c08ea200016045bc400380801bc500427c8084,
  0x8009ef0924e080600803b810006208004031608002ab49bdc001408047ed00669480a808007cd0ad024804627fa8000180855a1500009080b0080009701d8f0803c0800c910040a8801007060800241aaf90000e01e3c400ba01dd8002ca0800db71022e4801c9cbba4076ad854a000280b1b70000e01fa3c004202bed0002a0360a400164e9c9000181161c000149b52c8002a1124fc000403d7f40024080097147942480143d7d040016080028d00a020806c08024dd0f2f58801e128f0400a201ccf8003e27a2dc00b40298fc001005355c002ad9abb0006008082b1000630802a214314003e020720001002dcc000320cdffc00a2082de110000c88040080001f08000c7138a9900300de708003804f3480052daf64c001e08000893d9578802008001c90086a88016,
  0x8013eb01bd9880120f13440026082168004608001c9080020905b91500180888fc900006c800824135400d008000a308001610673a5006c0800287019d04807e080fb750008b880380805b1900048880760800e2f09684c800632a1200062d289fc0064080c641009bf4830e071d080004080038f3671708038080007f04ff40800610eb5401ae0800517076ea8800ecc3afc024a080085f004b788026161fcc008212688800380821d8002835cc88001a0e72d400640807a150026ac800e080060d02b100809414713800ce080121d0010c4816208281e1000ba8804608000e30111cc801a0800445019228804c08005570059a0801802ce50006e0ea71c00e808007cf01728c81b208000b5080015d11266100be03de0c00ec132a7c002208000e305ab58805612cf8c01560801c8b042d90831608015490050ac80120800265023460803c1c92d8001408009d902a8008022080028d2ec374800e,
  0x80b82b00017c803c05bcfc00e8080092b018234801208001bb0188d080080803be104f8e08010026640005608000e50187cc800a79c98000360803341005274800e0b29fcf0000088016b947a4012e08682c90001d080a8514460010e36043401ea0800283034ad080a208005178d54cc817c08065fb0007cc81b415116403b60886e4b000020802242b7cc001457778400840801369000cec801c0803847007dc48002468dd0001868fe4000540800da30180c88048088021b0000b8800a030f9c0012164250006648f7a4002418171c006847ff3c0090082d79300005c817e080157f01275080260800eb900c22c8018aec29c006c11f9cc00fa518808006c03951002c6168be4027061aa5c010e0834dbd000058810c03c0f0003e0800b2d00212c80460834e29000408800c0526500018b411400020080020b0507808004,
  0x92317c001e046a4800423da524005a03b59000481c052000220801b251dff9482843b523401f808024290166e48102035a20009a039a2c003236beb8004c080017501c2f0802a080682d0044f480200800a7f023bc4811208001d3080037100b08901dc10a8c00096081317b0027f4802e08000bf080023901a749009013b0d8002c0800d85055cc0802e0ba12c00120800287006e40807a08552d90000d4800408010af0012b48018080d91b000d2c80800802acd066544801601f1e8005c02f470007233eef400340803b390007bc80140800a7500aa8c80400870573000114801e080009d0670808072aaf394000c0806c770032dc81f40809c35001b1c82b00805ced0003e4833e1f0b4001960802bf300531c80080c58cc001e030208001e049a1400100b64840036332580000210781c004e21abe0003ab0a75c0072080b46b0018488056,
  0x800fe90852c0800208004e11ed0e4803c1f6f9c00062ae5180034050010005008054df0015508012080006b08001cf108c2d0034081a6bf0001d4807825785c00a212c390010a103894016608bf35900003081401a5cf0006a1ef9fc00180803161000a2c8006080f11b0001808014085ad99000058801e084661b0000c4801208002e30a80288094080f1370000f080020800e270296ec802a03317800c40801b3b003b10823a08000bf08000e908bd1d03180a7fc7100000c80260800053080018519b40100040b941800aa0801f390c60948012081f98b0008808010080064100cd20803c08014a10010f882ae249df400640c3864002608567d3000038803008006bb302ac8800c081a863000100806c08122b3000118809a29c9dc003008029bf0c468c8008440cb4001e080aa3b002468800a080065b0124bc8032082e139000050802212c8c4000601ba8000500809575000460800c080038b006b38801e5a8cd400b4,
  0x18af08000e0803c6500e32c802e5e32000024080269b0213188044177350007e0bf96d1000004800a01f6e000da1b581c0028074f34006208104e7001a68801e08071fb0019b4801cca629c008c5d08bc008209376803020da30c0010825f9c000e08fcf8007e01e1dc000408006170dc4f480d202d4e0000e0eb89400820510c0000208083ff0003a4845a2db028014a0e59a40050115d540052080017ba66cb0800cb5bf48006209097bf000014800a02cc40000e08028f70014ec802e0803f3705a8e880781eceb8017a080130700336c80480805e2b0021fc80da788aa0002a0800281013b8c80520815c79000198801e0aa5bc005008004c768de9c806c08273470002e480a2080095f01061080c008001bb008b70805e080098f17c4cc802a13f56000c80725b004364c60d400320800fd3500fc08040,
  0x8000b5081288809208007d30bc984807c080241700147c801a0509c8009c080bd6b000c20802808014330034b080120800ac1001524800669f2a0003e08006c512122c8034080029502841c801e080038b0376808074080141b000c38800c048f80003408000618567e880924537e4002208000d30bbd70816402e9d800540800b15006ec084686d7ef001662e1b1400060808b93001188805a080dcdf0034ec807e0415c8002a080a757004b6c801408001cd0b470480340cc06c001421a20400943402cc00b008038cf078cc48066080035b004a38800c080116f0268d0803a9c69540008080040f097b2c80220800107015168807a0801c4f00ced4804c0802ecd04f4ac80200db8ec007002601c030208054110084e8804c177960001e08006cd16515c801e5020f8003001dec8001e08003cb00de24807a70b09803e246dcf400802389f4006a080042505d5408024,
  0x6a08680010084a98001a6e4c44002418d4cc008e080015d01abe081142a40c8030605cebc004808003fd00480c804a42549800169c401400500211c400124c44f80054480050004608001c9bde7548044080c56f002ddc801e080017b377da080040a61b8008c080083302c080806a080224b0006cc80902f96640012083784700037880e6086fc590000f480120800f53007aa8827608006a106c64c804e08008bd991690805e08001af1be19c803c02d33c001402279c00581064f4000e080052f1c36b8800a09dc28d00000c802601ee18006a080026b7a0fc48042081a70d0001b0804e06518400240a9a34300000c8048c3378c006c080ee7b0012cc80a4a4c81c00780803ba5000f9480848f072c03e236324001d0675b2002140801d7d09406880181d0ce8002c08017412747b08012ba3754001c0800481015f3c8036,
  0x5f674c010c1f7c640446447628006008000c108001190ee3b9001c01afd0000608048070089dc8030095c9400ec048e9c01180801445026ed480148fcda40028089d97900005480e002494400660800107075a28801005e30800e60323fc004808219eb0000c4802e0d5960000c080033d0057a8801e296364002a080481901369880260805deb008a5c8028950b8c00c608145490001508066085aa7900003c808c4716d400300737d400961baca001fe08003f50437e4804815370400040e7e3400083b0d6400ca08001a308004ff0172390006083e15b00012c80aa074c48005203624c002407acdc000e080249b000b0080306535600082b9105400480ae44401a0080bfb90003a484f00804fcf010224804e1666b000081d2840000c78b6f8000c44ff30000c080350900789880100800e0900fca88020,
  0x804d3300fdc084960a93ec0044080127900100c80300802ee702883480662548a0003008000ad1dd080803008003df1260a08028836310000c08001010f57a8803c080010702e2c0803008050ef001e608024080059500283880540800053080032b0bd7b102e4095158002408151330034608018217150000408080a50069d8804e080006dab2124809887490400a8080189d000a3c803a0800427026118801818a9c8008a0824b810006cc806607585800d408000431249a084b00801ebb0038008054080bf4d004328800c080069d0085c0803a23c304002a080563f0237a880b408000970a8750803c0c87a80026131d2c002208014711a7828802408001910e67c08048080007f088950802a08015f700270c80144c3f1c0034080846500a7f480427483f8000e37a0a4006a577c68018e5e7c2400d608015d70010b080560c6f8c0036081ba7f000c6880460800251009684800c0801c19005b8c8044,
  0x80038f0072cc800c0800eb7002034801208003010831908006080013916ee94803c0801cc90a938c80b0082cf5d000344807201a038000c0b437000481ffac000100d66e00036081495d00255c8048abc3b4006e46b1480006080157f03de1480220806265000eb8804e08008291025f480a204b918005a0816b0d001b248060024b9400720801a2d012e4080780800bb71aac90803606701400149b48b4002e0df620006819fd30028208102ad00161c803a1f0a5801d00805e0d00a7c8800608004bd1a5354802e080022300ca5081020b25cc014a0802a1d023a18826c163a2000120801acf00c5bc804e56af20003c33f2f800041c75200020080a423000260801c0594180012081196b00083480300807e410003e4803e080e8a50030e8801c52a3d0001e85a5ec01380497dc006c031134000c08003373d5144802008087a9006afc808a,
  0x1bd78004e79f6c4004c086d3c0096cec5f800300802fd101f30880060806d7b004f8c80146a62140004081984f00057c800c144e640024080031303f5ac80360800b9b00435080080800bf50420a080241ce938010e08003d70050a4803608030d1004130814208139db0006e4838a1bdc08001e172dac00480800de70010bc80380818afd001b748072080e2d90015c8800c080026500d900803a14b104002663f740004808021e5005b708042080204700070c80660e10a0003043be0000161110fc0230080009d080010d016bad008e08023b100dc68800c0800be90078c0801408003f51d64688054080040f01201080fa0425dc001408017e1000be4802213f770006c9b953800200d650800fc080004f08001070c6e01028808020c500ee1080660617d4002e080bd8f0093a8803659a5940194137d640126199418001e019f0c001008003f116707c8090,
  0x2142000500542c000dc0802aeb006498804231ca9405b8084e67700036c835486aaec002c0800577007c0c80300764fc001e08058c7000ab8801c95664000182b5d5000240800cfb210f4880140800f2927b1e0801208014a120d9f48022080eab3003af8800c92a7e0005602fabc0030080501d00e35c800c08010f3134804805e08003730066c08042702eac005c1e6584008408021af04fdcc801008146a10004748002080043f028b28808808001d308001e7095869005008001f3109c8880540801a110335808136080023b00e9f4814c0820d2b00023c803a157f68003e0c8d1400301c2614008e022f50003213bff400ba080e7f1001a68827015372801322b7c6c004008005e7003a44803008252cb00042c804e0326b800d40801d991269d0801c080038b17b128801e080015b080019902e3ed00ea0800fad0103c880cc20e89001c80803ebf000ba0801a0801615270754805a,
  0x80d27f0009b4801a0b36f0015608018ad011cfc82920807dbf00870081c216865400fe08205c3000080806a08011a70cdcbc803c0800ffb001644803208135230007d0801e1eb66c002a08023d50fc8c0801008314a100012080201000053055460809463e0280002099f817000014804e01b308002208c2e37000084801a08614570000e08054080481300375880ca09db54016469440c00480806e810010848006056b00001601a25c002601d138001059d22801f8b323c801ee0e15240418080326f087dd4800e965590001c8109a80014099f5c100001080be080179b00f9b480302b410c00260803ee1000638802e02ab4c000808030370135dc80640801d69005cf480240800c0754afbc808c080763f0022fc8046080045500eb08802008194e9000118802a080078b0da35c802808537bf00006c808abd14100020080ddc50027d08006080056501137480240803a15000754805e,
  0xadf04002c16b08c001e08000df3f2e7880a2cd9d4400f408011590032f4812205a818004e0800dd5001f6c80ca0910903000048800803b968003406ff30006801cd000036979ea400940800df306e604801e0801c2b00a050804e72209402300802405039d6c825c0e1ad4011a266ec800260804a45000b4480481f52e4001026846400084bf00400a608003cb08005d10043b10158081095b000340801808000494a4fd0801e025534001c09969c003634b5d000120861ddb00006c801a02ca6800880804ee9003d9880620b9aec001e01ce38003c1a09b00048034dc00004062b0800240a7e50015c08001c90561d8803203652c008eae946801e022a1180042080c9e30003848086081503d000328802e08016db0481d4803242c27800ae08010f10faffc801e080cb99004db0803c04d2e8000a,
  0x408800022079e9c00140a3b1c001c080b1730094bc80660866acd00003081340808ec70054b8800c5f41d0002e080137b27674481b810780400a0241ecc0008080e6810032448006082adf1000178803a080d7cb001d6480780801efd1126ec8092080082300286080d808429a90004f080820832ce30008dc8122080189d1224688144086fcb9000020807221f68c015408018c70009548044085c38900017c80d09f8c04005a626a780042086555d00008480180801d4b049dc480f60809f530032b8804a12ce3c0078296dac0024023e0400060800ce54aa880800a083a62b0004ec80540800137080033b00e21500560800287005d9880b20514bc002a08305dd0009608170114280007eb974ac00a6081bc3b000348810208013f9000edc81bc0801e0705c49c806c08068870002948062d5bd20007e080156b0cb6a48024080052901c28c80be0800035080004339c7e1000e9d625c0004108d8c0060,
  0x28aeb4004203b668005a08002830c60dc80424000002d282fac01e0800a99001f04803405ff94004804c05c001a080056504715880280802fb3000f78802c080a04f00457080828a3e7c01940cff14015a592dd0000e04381c024405b4c402120800209080024100b7f900700800923016c38800e1df2340042080017514e53880160801b370130448024981b640054080058f0837cc808c0842317000164806a0813381004140808c0be50800ea2b3484006a08008691a5800802a08001af080062f00b785003c16380c00201873e4013202aa90020e710784000608017bf006a6880120812193000aec801a07ccf0009a0804177001ee4805c03af34005208002950a4280801e0802531013fa4800802065c00e409aa0c00ac08004194d20ec81f8080565d00dcd48236081036d000a7880340800871052290801a06a82c00909b54d400be0800cf700c1808080,
  0x396da402960800e4b008530815a7140cc005408493cf0000548026069cf8001c0803fbf003f3080241b77e800140802d65013b408088435030002660673c000a080089f0157508086080064d005ac4848a0800bc300ced0805002edf000180bbea00028080033b07c410801e0ed38400cc08005abc4257c810a0496b8012cc9ffb00028080135d1c668080240b8518001a08022bd0039448070734fdc004e080325d00e3588072b7354c00081765840066549dd800040803aeb000fc0803e0858baf00017c8256080429101210881620801fe70022d4805cd982ec001e08387b5000760806a08002bd18630c8014b4696400160805380020c44d3800760cca1400080801f4b01e1cc8004080b94700159c801e080013d08001a5029d190036080188f002d2481a44fb3e402040802e5b04c94480622cfc98000a0827b6f00089480484b081c002c,
  0x808d0b00430880624934d40006162a180006080020b080026502d2bd000408003cbc359348062421c40003ca586f800483f4f48003006a07802bc2144a0003008003d7080047f007081007208032e9038d0c800e08016cf1e54808018080103f2c2d90800c08001c90760788004080480101df70805c0800241034a0880540801ca3006cd08006080138100a21c80c0093046f00001c840208008ef2debc08010080183704cb608018080051708edd0803614e3740038080909b0005cc8028080d0bd0020dc8072391fe000d24fd34c02e43503d4002a080d5490011e0807808000ad08000fb22d8110036d664cc00ca080959f0002d0802c26790800d201c10c00640a34340018a032540018115b6c00120805c290007f8800294517c002e08001eb00904880c008004690043f8809e071a7c009c994084009c080068500512c801c0823bb700009c80660800053249ca8800e091310700002c8100,
  0x1460400032080118d13093480300326e40022080d94f001488800608019310059648092080fd31004b58802e0825fb10004ec802a08b008001e08000291117d480120800139170598803c0805ca7000780804e080c277002c64802abe50f0058e5f057402880b7ffc006e080094d0514788018082aab5000b38802e0821617000ec4802c20b3340058120744004e08008a500b47880500c9428005a08107db000cbc80720826a97000920800a08000c722d76c8080257e2400ba080092300cb188028085e3270002b8800e0800b47010fdc801e83cef0002408d1b8004604f4dc0054080038f17b554807e0800e870222a88020080a82b001888801e08004a9075cec807c080022d080033700e515007808022f704ed74801e033258000608016d90bdeac8096080089b105ea084ce080134f050b2c833608005ad08007b5002c2900740cd450000608009ad8f2a74804008001d301356c80680c99bef00000480520603f00024,
  0x80009704da5080cc0833fbb0002988004671bb00062080015d080016f1a5cfd000c570ff4001604af2801dc080009d08002dd052f310090083f461000430800483f7180018080220f0684788048080152b002868809e033db400240db79402bed20c58003006ae58001e08002bd0192a4800474fe74004e102e58002a0808293000b94800ca9587c001e080025908002690063010026054364003431a19c001e0806d0d0006f08024080223906ae788014db6fa0005a0801efd000f6481720806367001f68817408009712f50e080d218b8ec0014080800b003f7c806a08004091b1080802408174230002b8803c080004308000490683410074080085d0020f881f218ef3c0480080426100b464804008002a50708e4804a080351d03b620800a0801d950ac20c804a4d9948000a080d0cd00122480443e62dc005e08007e1008a60800608006b90a7454804a0560c000420802635000e74801e080006d080008304fd8100a0,
  0x83670004817e0e00078080728f00a95080420801dc50b7534802a04225800561248ac00e20800cf7180af880e40801c2709f1e0860c08000e5080011501a1a900e40800581052e008222080032916548c8012080028705734880120810c4b00065480083a81fc000c04ffc40018080122912f80c801e0801faf00ae20803a138534000c08141a30000fc80141bd084003c1b2b9c0012087de9d000070806009145000b4080048b632218800aa39ca4000e023b7800120801c4b04ae0c803a01ae20005629573c00e206e190007a03ee0c007e08006c50022c081c801f910011e0808759000744826027295c005e3a5798003e0829e6100059c8024080003518ccac802208009770037b0802408173e30009d880a4099aa000044ab3c8003c080016102e2608086080cd63001a14801648f408010219b54c021825915c01d864116c004a,
  0x80044505ab8880080800d85022838804e080035501417c80460800133043080800201db7c000608010690020f0802a08154d500229c8022082e2710004f880180800a6f48499880ce162fdc001808003b306c8848034080055702b9bc807824543c006208030ef00f2c0802408003df015308806408001b11ecc9080749797f8000423f340008c0800a8501f4488004080157f0bb02080b4082342b000108803c038ac0006e03f18401bad9adf0026c080015d080079d010019005e0bdf84057e0825fc90000a0802802f0d000024dd0a400166b2da000120800d010035dc801ece190000560860b8d0000ac80069ace88001e0801fe70fe5f4804c0823f930005dc803e0800b510e27a8802404b3b0002e07e15c0018080316705a774802a0800233009c908012082cf7d0004d48066033ae0006e080058100643c80040813af5000624805008028130007cc801e0b6b6000048f93880054,
  0x800fb501c7b080600828ad1000b90801837430000100259e00026be59dc0144080008b0800409023e5500de09c3c7b00001080048b77a8016e080007f2e446c801ed9af1000068c330400208e0234002e019f08005408001250355e0803008001678a7c80802c080eb07000508805a0806cf5002c3c8126080491f000fb8841208001cf211f7481ac080015d01a5b480540fc4ac003408003e50225848008025d8400300805227000e7480540800f4711bbbc8028063e4c001a1000035157c008054080026b05c1f8807612b01c005c02f39c007e01fa18009408ba41300003080960dbf6c0018083c3b500027c8002080020908002a1009df10036299bdc002408019cf01496c806a08001e7047298800c04fd70005a430fa4002a15b4d800360800cb3004374805672793000280806fcb00fde0847c032318030a01f194001e08000e9080020b0241f900202cc7880070,
  0x8000890263a8804808001cf08004bd01cda9006c9959c00034069378009c080064701bc608036c0f2ac00a40285ac00badc1f3800ba080176310398481bc082427b000074807e0cd69001a808012fd0ed3c0804402ee98001c0800095418200800c0580c8001220790c00540800b572e671c801208001b709f258808a038e14004808018df001ee480986df2d4014e08013df01f0c8837202b94400722c97c0002c03326800484262380090ad9248001003b808002c0800071044240802808000fb0663908030bc15d000320802bf901d23c802402ba3c00281c90740086080040700ef98808e0800fa7042774806008001a3937fec80d208005ad01141880a2050394001a080253d0085d0805a080122b000d948066ab9b9003643000003754f88c00602d24c0428156934000a961938000c08000290c33c080024855340066,
  0x950a900014083365f000568802208549b9000174811a08148af000e10839c08000d3061ab8803cbeba80019e080179f09e13c81760803c430082b88012080015b010bbc80ae0c161800b8080096b48ed4880026d7af4002877937c00140800f53003304800a28039800260bdcc27000004801e0815683000250801008001f7008c108014341e780544251b8000020800971003454801c153c3c0050080016f19c1e4803030ad2c001c0808095000b9480ea080023b080025706bef90026114cd4003008088fd0003a4800c080655700265c800a080033556f9a08078044bb000861413dc016c08004bd06737480c0032dfc00625828c8010608019a3000a1480620800e5d003b08802255212c0012031470020a08000e90223d48024080186703d224818c11d9fc00260801ea102c1b0815a1e131400500809445006ca480c00b6e7c0018080092f27631c8010080240b000b7c8002,
  0x800527005250810e0805eb70003e4814a08013d515e04081ec08000712fb728802008bf48000a0613d4002608150350005c8803619dd7400608c29cc011208bb70f00001880f8083891d000088800c08c0d7b000070808a086a0c900002c80061e1330000c08065fb000398800a0800edb03e454802005b0ac003a08002bd072c908026080259d04d8348082062be000ea08012bf000e1c8026081292f00028080be0802429001734801408009ef0b4dfc8192333ed804ba08024cb00db0c806e0cc208003c1c5ef0002e0800b5d0789fc807e0812fcd0003d880060807a270007bc801808024dd00105c800808d0a3b00001c804608003590453c080aa0802fcf00068c815c08001cf5c9edc808a9fe420002408025190023988042080152900206c800c03a9ac0012028d48000a0833c010004ec806e01d3f8002208005cb1f6d94808a8b52100032080085d037e448034077e2c002408008290350348036,
  0x4dd80001e2303a4000c32d8ec001070667400b40809e47005154802a082fb0f0007b08030080003d09a6508050080063d318c1080900811f0b0006b0806a08007790f308480180808db50082ec809cc7ab8c006c0ee974001e927f60009c08017f50020e8806c0f387000980829e790001a0803a082b7210000cc8062064ac8002a080028140ff84850a18640002a608050710090c4800c044abc001e50a860004602d0fc008408002bd0b871c800e08056e700035080ac021f480036040944003c0f6fb40018a8b2d4001e08016d30073988024083f875000240801422d228000408005e70646b0803c879bb800180264d8007808000a7080011b0a17a9001e0800c2f0fae3c8024040b540020022e5c003008621cb000074803c03fb3c002e08000530800427031e0100060800c7755f44c800822fdec00a0081825d0003248414032ebc0006,
  0xa85a000f0080085f00b280802c0800cb900603885567a13840020020c7400360801a23033550802808e980007408001bb0e55888018080059f6ffc3880100ab018000874b1c8005e1fb6e400501000013796acc82f408005b3015fc4807864098400421b8180001008046330010e0806223db44008808008e19b4414803009977a300000c809e94ec1001ae08004c702ff94800e080016f045b38801caf0740007a433acc006408008f912a2fc805408036d102fba480320806b23000328800c6ce260001608015b501f41c80060544c80086129e14016608001337390b081b2735944010802118403c097180c00960bdaf0000a0800049080028105fa25001e08003710d7760804a752ce4005808000970923c4800ca96824000c08255400181f37ac000e115820022e0805a670032b4802a1d1dd0000a2bd724006e,
  0x30d098001e08006d300555c800c6f311400020825bfd0004008046080472301ba2c80600800251046a348138080015101f7ac806e08045d90299c8804803b7c800484b74a801781a77c802e810f7280012023b740318080022d0517a48006080293f03a188802a08001071257fc800836f574005404ac7400960f00b0005a080489b045a04804e08188090004a0800a0802da902877c8008080024b03e1ac806c080991f000c74800a08000b508001fd066db1000e1e863c00d20800f53006d30803408016af2355488060080025f1f28b880261356d400240d1fd40010020454003c03285c009e0800a498ae2c0804c0814a0100022880240801591271e60800208021590006ec80c608024dd002e90801608043b500080480205ebfac0012080038b004e408046080268103e034807a080003d03ab4080406099c000140800511441aa88028080006728e528800c210ed0001417f4580094,
  0x1afa78007802f68800080803a87001688804807bd7800400800c1101552880180806e9300355881340788c001ae080727f00b16c84140802849004c8c804a0804adb0031a8802e06012c0018080098902ba9481ce0276000080080035900a900800ccd6a680070080015d05602880020300dc001e0878923000068804608006a1002b8c808a2c785800260961cc00660801a17069a908012080462500795480182b7fec001808031a902b00480160ccf6000300a9800001a082a42b000c2c80120800e5901edb88042059354002a13f5b00030080353300c91080b8482d0000ec0800dfd4b71188136d1a1ec000e08000c7063fa08132080068500d864831c18576c012208018c104f64083c6080136904d1d4803001c144001006c1140030080384100c1bc80020801cb711c870800418d848000c0836287000690800c8157d80038327b080028,
  0x61004000a603f2dc003c080102b010eb480300800a810155ac8020080009708000fb01dac500180803c5300534480220800eb100fdc8801a3cea2c002208001c9016d10808c49866800b8080166d15913880b608000f1035e4c827c2ee94c02b608002511a36e880560770ec000a080082701984880121ab17c000608004810179e8801483830000600802813002440800a08005fb7ba9bc80080a48f4003c088190d00007c808201a6a000020800af19aafec800a0823ea3001158805a0800943004d94803e8ea9a8001c080f04f004ce0842e0804963001054809a71c8b00008b84680009c080069d1e3b688016455a2400a2080021d080033b00853900140806791000a9080060df88c002823a3b401d001f91c0060ddb65400be2c3ad8006e0824d87000254800a08006b900343880020800305007f6c801c0801549012aec806827133c0042023828000408586610000908084,
  0x100001d080003d3319690002080b705000a9c80a602b518005c0229c0001208097490005bc83ac080007f03854482de039118003456c22000aa01d3ec004075417c004208004497854a8808ab0c8ec00485c9b8c00080816b1d0000c480120be87000ca080022d9e9e4480fc0394ec001208002650d1040803008007bb078d208086082535700016c807e0800fe901d998801e0a7a44001e8f2fa0003408016e5088b48801208000e90cd44c801808008f5d11fe48108023b14006e08228d9000178803cab26c000c00801727015040806c9a21d8002e0802bcd01dd3c810e08000830a8e708222080002f08003d7087a8d03c2080010f14f5e88030127ac8007038f508000c2305b000120802e2d00089480388333b40040080429d00216c80080803feb040fc4800a080125f0164b8808c08000c108003fd01748100342abdd801460741640004082f339000624814c3eeb4c0096,
  0x863f8b00014c803008007b501891c8060b7b0bc007e099bf001a20800773003a1485d849ffc4001008826c00184941240020d1f9fc007c08004d5079bcc8032195fd00006080fad90004c4804002760c00f608001cd00b4788018037f0800ea038094000c1fbfe4000e085e13300020080183b15b0002a0801aff21979c800a080038f41692880546489c0000e0802a1d01076c801e0346b8002209a46d300000c80080802ce300085c808208009c706e3708032037a14002a0b6b65d0000088024080612d0003d08042081b97300047c8198060fd4054408cd25500003c81b02903f400020801a89010fd08060080052908007f7002b7100be4a2cd40002b74430006c080243d005ed8802a0800f0700c23c801008004c7857e1480b40885c0d000114803cd230e4000216fd000004080475d008b08803c62388000380818829000eb0801e03230c0046,
  0x14af9c003c08d134700006c83600811b6f0002f4836e08efa800ccccc0d0009a04b84c007a01e6b8000a081569100092480180807ed300291c800e245bb8004c0e2410003243255c0040629d9c001a22e98800ae024d7c000a0800a7b565488803e08010390081c480940cb7540036080074f4d89c8801208008510055148036080013d01bee8800e03f754025278c75802440800c91057780803808008a5240f1080100808041000bd08068023ba000a008a26d70000608374061858001023b5d8003608001510426cc80840802c230054cc800809c378d00001c80120800fa302cbf080b211b65c003809cd3a700001c8006089d3210000508028135600002c080215f017ff8800a08007d3004af48062036f70000a081b9bb00192c8066080e0450002108054bb70280002080009503ae948046b6b098002a08041330046a48042080349d001ce0801a,
  0x90aa4008a0804cf302fb988086081aa6700020c800608006491194a0801e0fedbc0030084e06500014c8028080179504b71480500802ccf00487c8010889c8c004a080214100c1a0800c08003ad032fc8803a08019b500195c803e080020b032e8880042c81d00018080659300a920805c0807d4d0006b8805a4144fc005402f75c0024033d24009408198cb000114804a0804ce10035a88106082c76b0008f481ee86c96001d80801a2d12345080b60ad12c0138044114015c372c9401500805efd014dec8028b26eb4000208001a301614880220865e5b0000cc80240878e1d0001a4804a20d12800a6080224f0123cc80860dfa300018924f80000a19b06c002c01a404002a7714400010175b600066079c74002a08025bd0cf480801845b070002a68004c000e080232f0230208004080030504c5a880321b5ca40088080016100e55c8054,
  0x8002333857d4800a080bd6b000618804a02b66c0028080011901bf0c804a3a58000010080220f00cba0806c56e0f800020826f5100007c80d6420d08000e80bf94008a0af61800940800bdd1a1900800603212400060ac698006809baf800e20803d430021848096031d580036083dfd500006c8014127eac0094080154100309c80c808019c70dad44836cc53fcc016e0800509003bf88006080010f014a14804608077d50011d080ae0802f83006f9c81ee08043e701aac8800a085025b0002dc8032080004f08000d30c3da100060802e330004dc80222607900002d02c1c009a0800577011ce8809c080bb69006720806603dc44006208007373e8e1080040801b2500b7188044083b665000100801008025130031e0807e5f882401800801dc50b847c854c082d45500066c80140800f17006bd4804c08006b900245480081210e4001e0802bcd00a24080060802fa500077c807e0801cc91818988016,
  0x803b1100c3548506080a9430003e081900a23c0001e0800665024744809202242000360806c7701f30c806a0800083080055d06306100022aaacc00240842cc0052080051703b3d080440802c9f001058800c04e9d00052728cac0014080f11500041c801c0668dc00082c5d54001e08342d90001c0800c080044501d5d88046080015b0610bc803004e7a4004208bfc8000e0856669000214803608048b9007870815c080812f0008488304936b7000440800371018808816608000e304d49c80240802db30061d48008dd500c00160438d8003608018b9002b74800208037df002648809a6424bc00140dd9a4007608001997b8be0813830baf0000e080025121d4e4817e080f8ef00025880320b089c002a3de8e000820802da105442c8006076770002c0fa5b8005a01b15400a820d1cc00480803b7b0004fc83c0080007f080023b0b399d02223ef660002a,
  0x80bb6d005634801a08034ff013f60800406e658004e08064750002648066080036d04b1b080b0081cbc700019082dc17cc6800460802395044b8c80bc08003474bafb4800408001bb1fcddc80240801583005424804eba1e480014441a0000404fb480001a95668c000a08012b9039a98803802d6f800d00c1758020627b62c02100801d4b0880ac8138080be9f00490c802a1342a8008808003a10d70b8800c080022d04a790801e1bb46c001895243400307b723c006e10dbb8005808b218005a611124007a293ef000600804091001010800a0473940072080281f067608809c080b61b0004208006083b43b00033c8014073954001008110830015cc80861b14c0008a080127300790c806a080089fb4ffa88192080007f0256d4800e0801d23001f48801201deb4001e0627f800060808e7900937480100cec7c00260d58c0006a,
  0x802821003090802a08004c70914c480020803139012d28800a0cda4c003806425c006a080312109618080440800a630686d88042080ddcf0007c4802a080160f15ed20803a08003590bd15c805c080919d0005b4834c03f0540054081fa470016a4804228ef3000180cb10001580ce6b000d80803d6f001ca0802808002411b9c308122024c8c0124080eac500263481f294f920006e9dbb0c00180800c91003464800c09884c005808f51400ce1ec790007008012313bf970802a0e634c00440800a8b5547f4801608007451dd5b88084b1a68000780809e95008fd0806e16480c00a8082b77700007481ec03b884012017579c00707b114c00240807e6701683c8062080858700fd6082040800119328f88801c47dd200044080059900ad4882880801645005af88046097587900000c80740830c310000bc802208bbff700009080542f773800128d3d440018,
  0x80064d004a1080d4080763f000e1880340801d95000cc087560423b402280801f9d01329c80320803445000a60801001e3c000c2255cd4003a080271700c9a880240801247037200800208003e500fbcc80180903a40030249f2c00280803a6d0057cc801adc9ca80018368e28000651703c000c0887d9900008c804808395a50000d480420608800036080742d00022c800608006a1023cd88016081503d000474800e080280d049e40800a8a36fc000e083d381000130804c08001cd0234a8805a0815767001cec803008007e1118cec8062080c2cf000aa080f408016eb02e458800e037cb4004617f3d0004a13d4640012081556f0016a88048043e38002804f758039826258800dc0800869086d908278304d2000f007d240020e08043cf044304801e080035f025b4880180800c0b0a378880140823a71000790801808005c9025220801e1884bc000a080fe410001b080f0,
  0x67ed00382d05edc002408010f30364a481d00667dc01960801003008538801a808d24004843f54c000c02740400309c6fac004c08043ed00068480ea021690004208006cd39db9c80600896c4000e06c4f000040607f80032b2bdb40028080068537bffc80260803e870129f8801c080006705ba70805a080033dc7c2b4800206051800b41966300058080031318c12082ca8b029c00b0080e789000b14801e0800ddb00791080ae3d8b6c00be086b99b000138818208116ad0001848118a13f6400980cb7dc00dc08008270fb52c8140080016f66df648048084adc0084164b7c0004096f4a500000c80ae7cd700001a0800305008f2c800608001610682c080223f3a8c000e08528e90001a0800605b85c0016080c71b00340880140800029352000800c08013af1c28a8800a873954004402830c00160752a000a8,
  0x3ee54002a08057010252b881d21d64e400060944b800120825bd300011480c8081794b00067480d0070404003672862800b0080f9a3001018806c0800397009bc080521000017b5ae8c81ac5d4ff4032426062c00120812adf0000c880120bb4f13000004800c9a0bdc000a080002b06c138802a08006230075cc801e3730380062b09014006408f03400500b51e4005e59d4b00068104440002e08008512f36ac804e08001a3080028d00d159004803139801e80800d690013e882bc024570003e08000e9250934807e07c26800960cbf5c00160800757112e6080080825e9b0003708076080163905b74c80240800049046cd4801a08002390a15b8800a080049d0058d480aa0800cb3002bc080589b03d0000e24c254002a250ca0010c083a073000048802a0800a7b96ac5c801408011590f091480a008b9ec00240804b65014514804e0f0768014c,
  0x47e00005a13d0e4005a01e5c8005a08bf6ed0000148012080357b03a9c084b4080045d00334880da083994900008c801808012b5076f4c8010085c12300012c80a8100006d2534ac801e080311900049880560806b0500b8fc80242f2ccc001608003058ff9e8803240df8400700801af315eff48038080ace1005f8c802a1762a0008202f2140024ad9de40068080302303fdb4801cadb2cc000e0802773006670825c07fab8003803cf3800c670129400285086bc004408001076a8ca484da0801c550952f080d8042c4000720804b77004eec800c081c09f000ddc800a08041ab005fd0801808005bf01170080249d48080006080078d1f5aa48002aa3998005208010e74add5c80300804d290005f480f021b9640050080842300197c80c008009230131d4800408006a100338480ba08018d71864c8805408000e91f0380810802223000960e063400300800e955a65f48014,
  0x6372cc000c08008bf023334805008723b900008c801ebfcb6000467ef1bc006c0371dc000c0802bf30005648012080002508880080140801e4f00f3b88054073bb0006a08001a504020c800603f9f0004a0aabac01ce8f7e6000960804a390008fc81202d775c018c0804d8d00467c800a0807a0500049880060800335318684802a0804bbf015528802405a120018808009490050f08028080158f00ca80833e08000ad015a04811a0800581012a30804e0800a67004204804009deabf00000c80a81e46d4002408000e90f1f8c803c25a8bc0002080008308c9608040080009d080015d18942100060800469007d6480542187e400302db31c0012083f8dd00025880180801b59092e6880240806971003570802009b5999000010801c0800199355f98803c0804751003480801832a510004a18bb64000c080c3d10073b4802a08049e50152b0801608023f30018b4801812fc54007408003f50671848006,
  0x80027702497c80520800641c6fcf0805408118bb002928804a5b84dc02700800859003514812a080015b0396c0813805b29000da0802543056144805a034cd8008e41c574002a22ca28000e0801f750386a4803604b130013e0abe3c00fa128400001e0800481007e54805001afa401ba0e67f0000c5950c800080abcc8001e08b387f00002c800610db4000287477b0000cdd0928009e4f6d14005a0800a9f0066e8808806b5c80194081b60b000bf081600800355093030802608003cba10cb480160800409062e088012095904004a080048b5dc5c0801c08014bd00877880fe0809caf00018482f20806f790012a882cc08027b3009110804c0803bb701c728804a075ac4002e080425b000ac8802608733090000ac800c22423c00ae080f9610000e88012080db6b005354801008017cb000c9c800608000f1271068801a349c84003c08fd17b000014801c,
  0x28a94000b00800f170064a080280800565008610811a0226ec000c14dfe4003808001190355348028298ca400260800b9b093da8806006bbd8001e0830bf500068c801208000fb013d48801c26412000680822e910000b08012080451100b04480ac1895dc002670a618006c08006d94aba5080400804c9300b490804e798f6c00240f9c8400020805d79002648800408001fd01f980807e08082d5000a14807a08b6bfd00007080760eb97400e60f09380136080007f1179fc845e0807825000290826208b26c300006c803608002938e3980801a70b7940048080013307e02c807608bf50003e080953900116c800c080059302512480280c56c4005a0804bcb0005b88008ab1e6800043b7f6000aa08bae1500005c801c080e90b000264800c08007092f6634801808044ad001bfc800e025070001e1cb96400dc08016eb0035c480320233c80034cd6410000e,
  0x2e8f0c002408003730132cc80440836b210000448006082328d00036880060800907001a5480907e739c0018085c3c900025c802425c064005e9a49b8003c08021a10befe080181cee70002608001010127648166080005308001b73b1b890344080068530a1f081c208004a316eee48028080080f026c7c801e0801da70009c080080803feb0046d08016080061f18f6248042090600002008011d70034c0803408001c1080027705e75900504f72180004252cf00048080003d0897608090080c371000900800e303dcc001808096fb004694801208001073c1db080de08276bf000094819208d730005808010af28fb00800203859c00040802b6d01392c805a08006b90e2d408036083a8e90000fc806608002f50eea28806004a17801920961b9100000c8146080b10500086884a2080018d05a39c8032c1c9f00088080a099004ce08020080e1bb0016a080300801d5301bbc0801e0ce7ac0012170560000a0809acf00063c8006,
  0x82a935000ad480127ecb1001da0212c400600857f830001a48072051f7800423ba4d4005c08041ab02dc8c8046080009575b1908050158e10001e08008f9012e84804e0800f29001dd8812401e39000322142d400240803c1f0101fc80060b74af70000088018080030136dfe88054080020b5e8e00800c080d069004a1880780620c800ba080b31d0040c4809a7ba71003f001f290013e080011b01f20c8018080035b080038b00879d004208006ad03b4c0800e08017bf06c184803008017c900b2f4807003dc2c006014fba40018080f01f0008f4802c07a07400c407c17c023a08001910800301051661002c3e54780040acf54800c80814cff000fb880ba09a0db300001c8034080153d0a0f8c80080813451000664800620df4000060802b7b00067c80360809e2300081880180801ad5028be88024374d7000c615009400300822cd300049c800c0a928c00dc72cfe402a0,
  0x8157c1000a64801e08001bb02d82080be080024b00803480e4080036d01620c802a27e688001e080351d00e39480020804e2b002d88804203423400340834d650000b480141d608c003a1999800068229550004622935c01c4080b41700533c803a08004cf0800905003619004e080001798522480784a5d94000e058180007e0801aa7008b4c802a08007130049d0804208000e502401480664214e000fc049a78016606660c005a087d24500007882b408004cd00bc0080120286f4003c042b44002208032ed008e20805019588000763dd19c00a21a3910000808019fd01b74080520dc29c002c686114000c080047f004984801e1a76b0009a4a2c4400260801945000c70804601bcfc000201c060004e08005ab25508c8028080361100d404824035340c014009a504005e0d5d08001a080059307bf1c800c09a1dfd00001480ac,
  0x35b780004080815f000900803e06eec4000a08002833880b08054080032b08003fd006409006008008bd173838808408000653c7e0080420802f4b02b644807a345aa8000a080003b080097704511500e6080059f440ae8810c1453b00060080061101929080aa6e16ec001c05b434004e08005d1012408806e0a59c400482f941c006601ab100432080009d4260d482582b17d40028a4724c000e09306f1000010803a2deed4005c137aac00a820f5e400220801877014fd0802408001a596e17880182082d800180907c800060802e070849e4800807622c002863ebbc0048098e8c0054082b7ab00009c80061b3c4800300802519000a388066080138b0059948012074238000c3fe7f000260d26c4002e080107b31f69880181b52980008080d2b3004e98801c09459b700003080a20800d2b0032dc8050a0380405261e3ba00002,
  0x802113002ef48018080426100b42c80242bb4fc001637b4f8006208011d71dda948070080060735fc4c8218080f75100103480c4080771d00ac8c80424d25d8000c0289e0001a080056522b40c801608016eb2630408032c459dc003a08313270001f88126080213509eb5c83980800eb906509c801c080715f0015cc8012227fd0005a16b3e400540bf5ec008a080010f603420800eb3156c000a080134f030270801a058a5c00361256900042080c839000244812acbfc58033ea8a77400061964b00012080042d8498148058080059555d4e48068089062f000124801c08002dd080094f005905000c0800251016a7c80180800bdd04a8148050a47c1c000a0811da7000558809608023e304ba2c810a080668b001a48832a08143630039a4801c081d7eb00063c8044571a84021c059b640166080026b0135c081320801e0100561c801408005b30058c4804e13c988002a1bca94001e,
  0x24e7c01ac03b5c40136080002531d580c06e080074b1e37dc8048038ec4001c080f04700468c800e08007ed04b5c08046c49d6400603cc9cc004a09bfe0009a4c4934025e085774b0000908212080f93b0000f4815a0ddb080062a77e9c003608aa053000068806a08020ef020484800601a17800140815b2900076080420800eed001cfc80480857199000194800a0803b11021018800208170e7000754801e0800355005008800a14187c001a0800ceb0019f080163777b40048086306b00009c805071012c016608ec0802421788ec001e0800a8b4288a8801e0802a6500184c80760370e0000608054df025efc80a8085238500015c810a0e0a7003d00800167011970801a08014a101311480940ad22fd00000c806811d4f4002a08033d30203b080186d95a0002808001b132b05080380f9e60001c080d393000378807eb10dbc006008026b3031c148038,
  0x8001910265a4804a0801387001000801e08916f7000034803610fc78000a0800b5104a73c807818a794000808066b50002bc801208012b90a61e0801071fa0000088ec990009c08007bb649d788046080144d04cb3c803c3e5bcc006e0804b0b004e28800c08003a900e740801808087f7005350803c08008530ba8a88088333768012608094690005ac838c03a874002e08016070445f8806808000d302e468806c8049e0000a01b1d4002c0813faf000b44805e0e2c380056082f03b00004c801234b6680016095eb6f00000c80740800313cb80f4816c0801025001164800e08006d90023e080ba26024c021c61399400040801bd700132c801859300400240800a2101257c803e0b01f801240800eb10023d0818c04d11801ee0809fdf00201480600c3d2400b801e8040002886e28002e0800f173d020c80129c9af8000c08001df1aed70800208004270118c48154,
  0x59dc500060a87690009a08df03100005480120f2928002608021e90f9d1c8034cc98ac00208ccb1c009601a40800460ecb5c00ce08005cf007490821003ae50000a107874002401e7a4000605d9a8000c219e7000780247800006080022d0377dc805428c074002008032f3002dd4806438222400aa29a7d002ee0801ad5024efc837e080872b00c2188034080d0a30011d08084080050b003348804408002ab007c60803c081625500011880040804e8b000360800608009f5009a74806c8fefec007801d784000e0602b0000c02132800400d0e18000e01b524000a0819211001578800c0800287093e70803011f910000c0803761044e98806803d6780082083ff4700005480fcd6b5dc04fa08000e505e83881720822159000084806c01a09401a4080017b08003710363cd0026080014b14589880364c819c0064,
  0x129628000a0800b6f0711fc800e08005aba35fb880160801f7517547c81200802275032e5c8044122cbc000c4e4e94002e0523b0013208000e501736482c4507f8400c0085cd2f00014480500801a4d0011fc80360800c0b25ccd8801e0909a5900004c800c081d59100143c801208014b100220080240809d2d000248801c042d80000608010690016d4807a09e980000c08003551544c881d408000b3032b40801c04f848016a0800a8502812c803606170800ae0800737005c14800c0e7874000a1c6740005a0803be103ef1c805a0f39a8004a08000671179048072080199908d760803606ac3c0042080007108003ad0536f100107deef000c80866727000040805e08003b300d59c805a0dddf0062c0805f1100029880420800047d3a2cc800a08005c901dbe080240800125080013907c5d900446586d0001003d8900018dd0dc0006025020000380423b0004e037bac0042,
  0x158f100050cf0170001c080001310ea388018285558001a1b7ce400e80496ec00780802e0301638c80203b73bc001c0802e190026ac80300801a350ddfac8042253698000629796c00a4080163900e594803c080b6290016f480b20800cb30197888140083a2a7000148801008074e100073880060800d692e7eec801a080006709ac188030081d7a30000e88088081095b000228801409b60e5000010803a0808df5007d048006080086955e2d0803251ad54000c08f0511000014802808007370061bc805c4f45f401d80852aff00024c81b6cc9bd0002a08001c9022b9c80080800bb7017b1c801ed1437001a208005d50042548032080201b05d4a8805a280744035e0f1e48002608123190017d48048023e940010080035903cc24807e083a11b000120804e1bc2dc00020800e95016d808054065b1800b408021b3002c3080280865a8300006083740801d7100137880b21f35240026,
  0x8175db000a40803c080e833000278823e3468fc00421ff9380020080e4eb000cf880ea1bd1fc00dc28a8ec00080817dc001c080010f73035c803058b1d4001a08008f5019de08010080007108002091cd401006c080355105c958801a082161d000d1c80460800e1702950880740d0e800046080013d00da3480aa59bbe000780800bcb026cf087004300b0002a0f1aac00123dbc78000c080a1ab005e20802c093d10b000038803c290150000c0bbbe8000a02e7ac005c0800511117fd4804604e720000c08003d7035f28803604aa5400c208000ef08004cf01ef09012c03d280007808000c51804308010080747b0025b0800c2014f8002c08172d5000800808a08058270149fc8010080015101c2cc8024cf84cc001e02fad8001edcd5a40054051f84000604723802a808005fb0b1e988384039700004e08186a3000a6c8010455154002a,
  0x80e449000f98802a08014210130c48004080004f0700d480540802a6501c374801819db5c024008003e5565314804208000df07f50080145caa88001c0800c6d00876080e408000a30949f88356315f14026808000c5080074b020ae50012082f1410000a88020081c2310002f880640805bf30002d08014080378d003ae8808a0bae88300000480460812c49002d1880207c0d080004d8f06000c26da0fc0028081562500024c802a08000176e79188044080127944c6b080703642f00002080114700ed74815033106401a80800c7300810c8006089fd97000030803e1c1d94003a08017e9004aa080020800dff00e61480ae080099b9d78c0824c084a959000308839440db80001408020c5004a48803408000b59d4e50802a049194002a0824463000978806c08007095c36d0806c08001a520f7d88084a9b450006e0ca4fc001014277c0048080005308000972642c5001208008cb011220801408388250000f880340800139080025f0204910008,
  0x800c1100207080f2080015d0f858480dccad24403de106878034205eb6c003208002811f9c70804247d22c00120232d800429e718400880373d4000c01b0840032083c5d1000458803c0935ea5000020806691e0440004081c93d0000cc800e08012df00d0d0802e0842b650000fc804232b7d0000804a680004e5785dc0030994fdc000a0801f1b144c30810e08004bd02d86480aa080127100170080524e31bc003e08000ef080041b02e8e100581caf7000540800107080019101f4b901e608004d502ff9483501df80401804591cc0012080c70d001b58805e0d385400384476f40162073918003008186950001588076080135d005dfc800808077f30148cc803c0c30e71000004801008001d304a30480801038340046796c98003019c5a800440801a7b096d60800a180f3c00201cc94c006401e6cc0012080089f10a5208014,
  0x2c5f40006bc3a9800b208030a300057c81bec6ff28005e04119c01101daa54003a61ac2800f608005b312450c80b40809e2300cffc803802d764009c082514010808015c5000c7c81c803a26402cad9d2e8004c020ee0008c08042dd0074188004080035b618e4080122ba784004e1800017b10300800eac3324002e080095f00d3688054081a9ed000360801801d8b000020808e7f000604802a08035d506bf78808e08069df000954801e08001a5019800801858d850000217d70c004602634000860800c7302bc04814408008ad33b7dc81aa1f0a38006c080010f080015105588100480a6730003a080406100624c804808440630005348024080001f080002fccee45002c080924700745c801c08003df02dc3c803c29ba340026041690003c4b8bd800340803173037a10801e13893c002a08007c302be60801808001b7768a508036080b81900014480ba,
  0x801ea100179c81501bbdec004003d7c40012a246f8005c0859c47000130804e22a54c00c60803857041f08808231ccbc002a0800e7d013fb0803e08001a36ffdac804e1b76280016c5e4f4000c12e46c001808001eb063ce4802008573c000405dc84002c087b6e500009480340800b65022524801e1818c0015c0800f7f43120881040808e0100160082ca5a0a7c03e80800503006534801a5917e8007e080413f00ecb4805a0803ee7000868803c0806f3d0018408030315460003a0407f4003c0b5f2c007a0806209001c00801e0802b6d02c1d480340800bb9005cf480240ce3c4004a080062f188980800a3e4bac0006040560000c0802ab9006dc88074080158301642080820806d0f00035480aea97d00006c08006410025f8804e3d788c01b0040d94018808070bb00f67480580821f3b0003848008080f445000be48016082b0010000f08026,
  0x8001cf215d00803e08991af00002c80a87ab0540064b9a1bc002023c70400220800655187c38806e1a284400480824e0b0006f4804e0800359025ba080780803ec30588b081120806c67000e64801a0800d8b114488805e08009d96577d480449b3fd4002a06710000160806a7500a98c81040801cf915cab48360054c4c007c08f77d100005480300801d9500fa8c800e0eeaf800400800ce51b2118801e0816f0f0001bc80480800edb006c848048dcf61402ae180000da566a0804c042a08000604ee1c001e0804df90052808036aa4b34005008256c70009bc803c084039f00007480420834a870007a8804808016c30087b8807002c1d80044185980006409a938001a0b3f140010080f13700069c8086080d3690059f8805e0800355020a848242080ad5f0002f8813608032cb000a8c80620805ed900a358800408026ad029160802a10abd400120800dd3003888807a0393d403b4,
  0x29a90c002621b29000820803a87005d84800c08019b10018cc801208001fd00f69080120800bb7004ddc80140800a9704e1dc8040080161302724c83e6088af1d00002882560806217006a74805a08007513b2cf8801e08d3bd1000054800c2bd2d4004e028308000c0800293005af0808c080028708006c5009d590018080119b028d68803608010b10084f480a209c29800460d1c7c0030080642101353c801e156a50006008009a904635080da0800a7500a3e48052080232f01dec88006ad30f4002a0801d7d04591880620800a9f2338cc80461a6c8800260c8e9400606170a4006a04b52800a8082c6ed0007688074d1cb90006c0800c73005c7880a8080008b028bb880460362f4033c05555402900ab36400240855e8f00033480340801bbf058e0c801246f7d0003e0816e71000164807699f408000208059d1006d9480a81137bc00a0088e31b00003c8012080b9ad000b108018,
  0x20e7a801b008003fb0105f8802e0809bb100281480680800ddb002cfc801008001f700882c803eabd2100028bb7220027208000e9026314800a08005a7020dd880380803b39000418800a037494001879ef6c000208000ad37d390800c0264880246a4b04c03be083b45500009080125f99ac0032070508000a08000890800595045895003c0232bc0030080904300ad7c80740a51c4004e0a8b68000603a054000420bca4009806526400780813ceb0001848018082d94100041c8028080063d4d4264807e083ac3d0000a8801408000df01214080940801d7b00328880c60383c40098111284025601c890007a030b8c047a713ca8001602d0b40032080094d3f0278800408024f70e91f0804e08023530068648024020acc006804c0ac01920802507000a48801e035224007c080061700ef34802a0f3390001408012230026988016,
  0x1e57e8001005c0580030080095905b21880aa0807ba10040cc82e8082102b0000c4800a080004f09f0c0802a0846e4004232e7b800320803277002b34801c035424000c892c2c00c24f7b90016812326003fc42e0f8002204863c00240575dc001e08002dd02af60802408004fda04e98800214c14400b408eacfd00001c80c40bb3740020490034001e080266f03185880461d4a5c0012080002f04ca28806608001990a17fc806236f398010608000e905a65480a8cd6b54001808078850002dc801a09ca32d00000880de080006d08002dd0fd3f5000a080230b032e38801e0808f1d0001a4805a4828080054080177b011e80803003afe00030533f4000c008003730063c0808001a54001ba08009a34d03c48242080001d08006a30b83a9001c092970003e08014d500be64803c16cc540004080004909d3bc808c029f7400105c90f40002,
  0x8015650a508081980800f6b008e30800a080033d283e6c8032080883700048880300800f43333aa88004080249b0052b0809201fa6c008808013ff006dbc80080802b27009fac806608000ef5a0860807e180484003a080019933e49080480803bc3011ee0804405cde800160581c4003c0811659001554801e127668001208018d1000c8480500804333002344808808012cd0096548006080af7500160880320808ef700fab4821c0800a570093bc805872ae6c00ba08016150be06880541ac7300006080f8f9000114803c026a6c000605d2a0000808000470cbe108004581568007e4c67340006080074f36b400806e08001918e94e4800a4439700036080007f080021d1307dd0258080136d00d2cc81cec741d80180044bf8004a080b2bd0035e480165a45d8000208010690217248024080010d1984cc8016025620000e087747700003480cc44eed40040094276b00000c805c29a4e4001e,
  0x800337630ab0806e08350400dc08b42db00003c801e01b1200012046f44002ca13f3c006a080035f029c1080360959f3b00000c8098080d14100065c80187058bc00600304cc00220801813001080804a08008ef001ef4802808028c10011ac812808003fd015dac80b8034a040026681f500066080184900cf8c803c08008db874e4480880801181017004822a3417b801fe0b9fa2500000480be05f6d00024030d380060050b3800780808a5f00d39880786c7d88001a0800c7703bf9c80340800595068a84805a08005d10e5398807a08025b102a2bc80d0080e219000144803e51372800100802f450029b88018370c68001a08000df19774c8058100ca40114080c499009dd4803c08079b70010d480260806f610017d8801005afd8002c09c2aab000010804e67be840048080521f00a774803a14325000c608006d90b343c8092178b4002b808037a904ec508228,
  0x8001af032334801e3000003ad75288002080266900083c801e04b30800340801fff1224f0801e01afc4007208001a34bce10802409a4a67000018802c0801d630034108022080029500a02c800c51a13400fe0e1db8005a0804df9004fdc81740d49cc00940803e7700039c80020803635000d7082c4080a39f006b4880040800481017f4080b40801bd90012a880fc08015050158a0809c389028006e08016a9005c4482d008003df004b14803607f540008a08008231746dc801008017f5164a84802a29c3b800800a87eab0000088022087d503000024801e3aee28001e08001150800137029db5001e08003a1283ec0803c0804f19010a28801a08002f904852480160f16f800720801e3d00564c80421ace80001208004b10c60b4800c30771c000e0802263021a28801c39543000080800a85006c20800c08003c7b44c5880760801ca509b67c8078083c35500003c8072793d88004203a2b4001e08000a31aec0884ec,
  0x80012516e0c0802408003fd0140e8803008004d500427880f87cee0800487b5c18001c080299b001c20806c0800a8500b328801851bfb8002008007cd454a3880100812ac7000ca8821e020dbc031cdc514403c2080079f08007b5002a81000402fcb8002408010f1009510801e0801d69049e6c803008bc9270000848020178fcc0040027534000608176270023288072080018d183564802c4ca63c004201eb78001c080032908006fd0080d100561b35ec000a08063e90153f080720855f3100015c80120497280026080b27b00077c80460801e4f00567080560801cf301be9c800a0d6590001408081df00af88805e6e2f1400020800f3111b0e880700800f6b3d2288801a080160900252480ea0806d390003e081740801541001e08849602469c02b4080016148286c801e080ae05001658809a080096b011c1c802c168dcc003608005ad2f79d0804c0800755023da8807a3734e4000a08000430800125150091001e,
  0x1af8dc0072080e7fb005198807012bc880068080754d0001e888c409ffe0010e080007f01c2f4800c01a38c004c080063d0800871003085001e2c1618000c0802db30030008002d540c400040805afd000954801e0800b2d44c478806008002090138d8800654aca4000208024af0012c8800c08158b10005308058080098500282080420d317c00242be09c0014080118d04e274800408001b708002dd04eec50014080d4c5005e3c806a080bf4d0058c8803608027190a8144801808185f9001c8c81520800eed0023c8863084a52802d0080018d00d768802e0801bef0356c4801e08309f10002d08036aa56d4001282554000300802d61002b20801208017ff06ac8c8072080020b0d2eb8801ab1e264000c08009ada3343c8004207ffc0012d02ae0001434646800060804a030016cc80645997540020064b7c000a08075e50004b080540439080030080017b1b47b8800c0273900018,
  0x164a9c003208051df0004f080368e317400340689ac004808d1131000054803e080159700487080580800c1101bc0080202352400004088b1800182579b800500f18b800240919a0005254dddc00b408000ad08003290271150050d9aa94002a4fd5a000240232480040175398006e10e5d4003c0803119001bac80e22e50c0039e080349700048480e208067c10003c08432080eedf000e7c803c080a56d000a5c80240800be95a828c803008000b5080019101f08d0006080062f0044d08014082d0bf0000b8801c78ced000622b5afc004608002dd027d80805008008c302c060800c8829880094080013d010c208020080207d0516a080060805cbf01aaec80182a6eb4003a0800ffb05ded080300c5d30005a080f1a500069c802c0805639008864804806a03c008853190c003c02fea40002143258007e21074c003608005810128c08042,
  0x81d3b90000c88082401c94004402fdbc00220800b9b9a1778838a08028bb001f4480383b83c4001c0a0ff4d00000c805623c1e0007805f0b0000c40daf80040080023b0a2438800803c1a8002a04a3d4000413277400b60802f290067c0802a08003c70411d480600807a1b000d0480ae08059b3013870802e0800b93014544807e080235308cfe8803c0806539000a8080ba02bf5c03a48a0e24028c080015d05facc800843552c004883fd04002e10ea5000440800aab004d68800a3cfd2c00142669e400401ac2ec0020081825f000094805a1ba948004c0965a000aa104adc01ce080321d04e59080460fe1fc0002045320001c358a58003006a9c8002a886914002a04b8a000c202de2c00e808003e5051324817c0e322400520803ebf0027f08042080002f080031d092e5d018808002390e7e8c82d4,
  0x1790700042478dac010419546c004e093938000a028a0400200800a1f034f4c801c080048108ea4c803006ab6c002a16516800082f7b7800fa08072ef0026ac8048154d9402f005206401de02f478013408003e5009a10802808000e313bd2080260803e3302812480161ef1680008422438001010000e98599c88072529f74004a0800b932ddc4080600800233049d8081d8080074f00cb7080f21ad7fc013e08004190424f0808a0801b25000dcc802e73e300005401bb58000c08008e905d840800e08000c108001e7036f7d001c0801ba7021dbc805602bcc0000a0a46ae700000c80666ce760006c387af8000c0803275064b9080684ce0e0009608004fd006b7480b808023c5008f64801a08074dd00071080040204a802d6295a4c01320823bc100007880fe18839c003a022b4800b027a288003c08015170082d0800c,
  0xba4e48005053d0e8003a08008ef122de480125b8ba00096079a0400120d4c7000480801ce1002940800808002a50165b0800c08002f540f80880580b13a8006808009250022288070a88cb800780802a9d0bfaa8805408064010056a0801e0813b790001bc80362a87d8000608bad2d00006c800c019e9c006808392c002e0444a800bc0801afb000fd080780800dc701b0408138083f22f000410801e0800277085afc807604ebe8006008024bb0be518802408014e316b2a0804e08050e300093c800608324a700013880ae08005770257dc8254088bc2d0000d48144080a459007574808838592c00500801e2507b1ac82da3c3d380018032568002a08004e1a81d1c801224cd20008404dc8800200b5df8000606dc4c00d6045ae0002608189cb00015480e81128b40056080082300f3f8813204769c00e404c8ac002e049b9000f0,
  0xf91c800480800e5d16a3e880380800d2d002138800408000670268b0801e098e80300000c80b028febc002208012af02b230808cc2da780010080035f00f88880361c7a54001a029f48009c08002e7005200806404a778004208089950065f4805010000297fe61c803c08030cb00742c819008247f3000d5c803e080055d031400823802ab700620080161b00b530800420bba80006757a1c00200466cc0048547e740010080017f00aee4800c27c48c000e8019b8000608000e361bfd4800c14615c00100800595003924801e08095cf0074e8806808004190069988028034068002608003fd01f5048052080059300dde8810a025294003410cc140014080428500035c801c0800f0b004fa480ba9d9938004a08059e30039dc80541e1064008a08003b31609188294080013d01cfc08370041fa0008cac5aa8001c08002e70161d080060800b15047c048096,
  0x80c037000e48801c08000171a05e0809692f2d40018431c9400540800edb00480c800608006a32bb930804208009074503e4801e080020b5b1df08062080038f1310448018080396b001a9c80160800af3012690803202a5240010287184000201ab48007608000e3038f0480126f3b5800362f1dec000c8bd9ac005008175910019fc800408249fb0004a48086a00ee000be0802f2701cc4482a808fe76100004c80d808042dd0005fc800604f688004208000bf251764800c22370c00a6082238700027080e6080c2b300014c817409aa9bb0000148004d95f0c00c2126c700004125838001e0854d7f000264804408001cd2137fc8082080125f00ae60800c33b4a8000247050c00581eb574003e106f88000402f73000f2084c105000064806c0801433002e648282119ef000a008005db080076100393102a2080186715a0dc821c1270540022079cb0000c,
  0x801fb500893480240b31fc0018064b6c001208029a70071e8806e01bf44002a2cffc8000a0816e73000144803c090dd4003208002ef16bed8805a9d31e4008a0853de90002308030137710006608e97c00223a10a0000e080011b0f9904803456cdcc002c0f552400a008012790eda148276052758009e0801c55000fc4808481740c009408508df00023481c21880e80386021484001c05883c00060800161080016f014a4900200816e43000118804608066eb0049d48020671a8c002a2d9398000a0a5d8c00380800ac10a6c3480040a63a40044080045d1118fc801201f540005a0805d4f0125fc80641a1a44000208fd297000040806a08069c5004404803808034ff00046c814a081b6190000b881320d6f24003608000a704aa28804c080000508003fb3b538100080803e65005b70805e021c0c00801f967c029808008cb02399482f6,
  0xb26da0000e0806b57001864800c080050902a694802e154b900012094a13700000c805408000d301671c800c08261a7000c3c80541fcb6c002a5b81500026080118d013bc4807e080392f00065881003d312805cc08001857a3930800a080463d005e2c80600cf594000808002650e83ac80188825a40184080151102cde4804a080249b002860806a01f6bc0012080095f0087d8807a096104002a0298a0005804b0f0002a10c77c00200803cd100164c806008008cb00588480120802f8300053880a2080931f00698c800408339a900009c802608091f9001420801e08ba49f00004c800abd1170002a1fdd9c000e08024430007a0803c080047fdad9b88024aaf36000be083ca1f00006c801a12a1b0012408003f5067128827204a444053808030d10004d4801a0800151190960800c08001750d8ea88048045778001e0801051002c5c8046294270001e0da34c0030,
  0x800abd001e0c828a08002a500845082b207b4cc01a202b368002c66e1100022080023911fcdc801408093b3008e6480460c4f080024080095500567080180aaee0002a94140c0036085f7910002a0817015370000240212a800460802a0100924c804806bc4c000e023380005a081fe7f00019c8006080059999ebc080120809b2f001ec480600801a210170b4801e055a20007c06d78800aa080201b0231448016082421d000078817408000490330c086500875d4300002080a2067cb400220b15e80006046e24000e080116303aab0802e67dff4002a0802d1f007d40800808005c9080098f002991004608009a37d55b48084083519100081c8024080089b005ae480140800c5b937e4c802e0802303000ab080240801c450c3e88800e10cb2c0006080074b05c62080760958c0b00000c803c0801367018324801adc2cc8001e6f0dcc01a21ae2480080080020902a7d88094,
  0x80345500a988817208020e30194c480960defa8000c202aa0003e587fec00040800119b6253c8090080b25b00024c80d81b414c00320800199038188804220d4840004080038b03a044802008001f7025bd4802808002f504293c803208017a50282f8809a020694007813c104001402b7d4004e065780001c0800b6f00afc8842802ae0801da316d8c00f60bdba801020800ceb0015bc803408584ff00009c8006135f6000363a35fc000e08d9b8000c02a1c0005a0776b4001c08078e5001e2480061063f8001a17125400160802cef026bf8804e6c37d400a871232c003c0815b290000cc805c0837bb90001f4811208001fd080036d026d490006084b51d00030c80a2080084104e70880620a24f40156080214f002158803a08071950061bc80120806ac900051080201c52f0000a08007ed043bfc806608006a10d38908020080017506f7308166,
  0x8011630d1268807808108d900034880c03ac69800d8080780700538880203086a8000c080007f0575b0800a0800089080016f388945000c0800463003a4480b0a6bc4c00280800599002b5c8018083a3870006e480720802ab90037e0801a081893d0004b4800a0b8a28001e0311f4000e15010000220800139080033502c6c5001a0821fa90002388054421d60003c08007e100c0288094080758b001a408072d71ec4022a1912a8023ec51b1c006602e440006208037f1005a04816e0a24a001e6095abc017a08022850d56e080d8021370004008029ed011730801e08003a102fcdc800c09f203b00000c8032080092b03b24880040800751002a9080202396f000645de7d80020088688000a08040b1003f9c80240800047080006b1239fd00061236c00060080001716260081e206c36403e8c1044c00560801091008a40800c0dfd680028080006108000831b703900ae080013d08002e308a9b5001a,
  0x8015170024b88034080169f046770802a0800c5b16d4e4814402dd8c00b0082b51300064c80b201d430003008001af038c7080323e27a4000a080b993000618802ca3702000060ac4540016885678003211f8cc001e0801d99099238803008b53800820f29040138081a65f0000fc814007e13c0304084f8b500005480140c0a2c90000048024089e0a500008c815c08018f50a7fb4802e080005905e878828809e238006617739c00506c1dd4004c938b2c00081e0d3c00221f0140001203249c0018106374006208017f300c2f8803a080031d080052f00747d00aa0802a830006e0803a2258dc003e254630001208a0bcb00001c806608024df04448081800804ded002180801e08110e10050248258080a8a90007648010081edeb0005dc84a609cdd8004e0649940034022614001809733a5000024801402dff4004608041bf007740809c,
  0x17a91c00542cfc5c0178035a0c01d00c395c009015a90c0090080705100091c803a08000e90156a880d410d090002a06f8e40058081418300017480422e267800200283e8001e080058f1c1d44819e0803aa902fe10816829a14000c40801237010248800e0800f07021bb4803a08c6281000018802a0811d670000e480900804b0b0003b4802a08001c10691e0808c277a18004002f80800cc080b26300141081e64afafc01b2cebf00021616f174000a0ebd40001a08007558777bc800a0800f4d241ab880245206b0001a03a64c002248265800381fd0d8003a08010af0090e4807e1d0238003208009850b3a4480460a3f08001808001f701264880e615b614017408009d903ec7480163fc1f800260800469025904801e080052700aa50801e080bc7700058c80cc080273703f2e4836a08164ad0005b880fe06fc44008a,
  0x800a7b005fb88092021524007e08017e9058d688414080010704b67082041a4b68000440bba0001201c68c00323d3e68001008009eb009e28808402af3000540483d80008080c92f004ef8803401e630002643e974014a7fcd9000100800bcf0015f080547cda48019a080c9cb00037480580800c9501df4c802a626c70002a2c235c000e06c140002e08000c7080044f048d2d003c08077cf000b4c801e086b5c9000210801408001d300dda8804c0807dfb006630808a0c6d44007439493400d637c428007e0801567001bcc80906d2ffc02be08211c10000f081221023040016ce06400026269e04001804d81c0076080080f00c258808a080100300684c800e11ccf8001e3b5e8c00766c4e000002080026b018634804e080064900a76080160800557520ee480300801d3f017b4480607f4afc001a08005cb00a160807e,
  0x224a0002088bee000520432fc002a35f478002458656001ee03fdac021abc87d001f4084d4d9000418804e64cbac002226e188001201bbc400ba04b51000a208004074de20c828e08002efb2dd30800616edec001208bad39000060805c0801a2100836880a80800ce300206880160800f6700891c80202b22ec000c09d934001e08005fb0ab3c880105499a8000e08655b700003480240801051008f0c8076ac9f08003eb809fc001e08037f7002710872a080033d08007790049bd001a0801a3f02d9388018080084102f2a880121386f4003cd3c6e4001c08035ef003ffc8054080017f0667a48012123cd8005a0e27dc003e0354c800120800565009694800a0c9c90009e2abee4003c08039bb009a9c81ce08000a301e5e0800a080194923e56c805a1d21e80006080e81b0008f4804201ab380042194e5c00c6,
  0x802ff9006a60805e04c074002008058f900033480160808eff0018488060741138004a08ce640232080017f0e64c0821601f74c007e17710800247833900014080913d002e1881d80802a130047e883b484bf7000301a781000780200400002080148d1b85648012025748000a1828d4004a02d0d0004607ff5c0026080008b080035b03fea90036080068541b03c803608a9c01000040802a080f01f0001f4805401d13400540ac82c006a113508002c0801237029990807e08023530008148448085df7900021c804a082ab3b00007080ba145a8c003a7646280014080028d06d8408028021a50000e080063d03ccec816ecae0980190080a1870012a880060803dc102d3b4802408000ef0310ec80d2080205f01f0e08026081047b001f24800c08019c700445c8072080024b014e28802408035d500df7080049836280014b14ee0001ca089780024,
  0x48220004c0836d5b0000788078080021d013e488066028fbc005a023d78016808002ab009558815e08054d10009d480760817e150005a08008086d1f90000d0802208000c7032d24803001fdc400021adb68004c29c190003c835788001a34b4640022c0fea000900570c0017408001390263e8801a08c4c4000408003350375548006080004908000a3169d110110054130004802906000040925fc9000048802a08000ad162024804a3937f0000a25ce3c0038080077900952481620801723171dd88064023d6000620420ec0096aa371000a8080ada500032082f82aaad001b2083fce300009480f61c1560003a080101f00659480546e9f9400bc0802e1f000f148028080044500486c80800803c6b00070c80780bdd5400060800be93f6e8080181917d00048081fe8500014080281a04f00018080003d0428408024366618002c,
  0x801f390174e480721bf22800360805e1b000b648036080010f08001cf0425710024080ce65000c18807805c26800b008066e30007b8801c1cb120003e08011c300357480180c5cfc0010081fae900009c817c080085f02ec5480e20362b8003e0d6fe40198023a6405f4085a73300023c80460342780012080020902a714806002355c001408140d100031c803c0802f4b00199c802e08029f3000c78801a080167500a3ac805205ac0000320800e1d011c2c800a0800679024df8801411e8a00006080722f003274802a08021b300410080220881f4006c080210d008394801206d7400014164518000a0819c5500038480360800745004f08806831e5f80016082c509000bf4801e08024dd0014a080121a673c00022cbf28002208004a392e1ac807e16ba98003208007cf00948482d02b2514000ab81be000183b94f00038080050300b540803a0804bd900324c8056,
  0x74ef8002c176cc00052b537f403240800175080035905817d01ee021088004c5a4620000e088fb1900005c802a08057b5005c308028156120006c080748900175880f0080299b01cde8815808022e50015c881d20acaac00061dc2f8000e08b2c4900002c802808008cb00492c802a0800a39015888800e080364f07900c806c08005950746b480161c4dd8002c080977f002230807c0800175080029306bc29000208008691331bc803c08000c1026c54803c2e7b04001208c840003a02c0c4010e0de990017608026f50092b481a40235840492082cf5900018880129aa1ec001002cb2c003caf88c400422b5918001a05a154000c08439ab0000ac80340f8ff4001e08018fd051558809204171c00823b0880003201ee24003a03f858005a030a44000c24014400185cb0740006080051b05c3a0801e0802b6d00120c803c,
  0x26eea8000c080002b080023b099661003c0800c070afde8805a0802f7d00c6fc80080754dc004c1ce71400061f98c0000804da7000220800b15006e4c8002c1c538007e080332500431c805a08004811fc228811808000436c9288801e01fa7c002a03bd18006608028670020f480180800c950fa254801e08255a100054080148305a80040283158000204d66c001c080055d7f7a6c804401ecbc00280827a73000384801e084734d000348805008004090060b880820945fc00140fcfbc01e43035c400aa01e3a0019046f4400024080018505e7b8853c08023030023008046080363500b2d4803c0800503072b648086044f300012080e93b000a248034087b57100002480ae0630a8001808001af0615488044081d5eb000410804e08035b7001d0c807c6201e4007a081364300233880300800aa911ca088024080e6e30009a080287991d0003836de200064,
  0x8073850088e0803002ad80002a088d4c007208039e504f1588080081ce8b0006e883be90900c00082c660c0016080011574f8b0802a082182300024c807a798aa80010aca50800024e245c0006040868000c08011150028008018313cd0005808008cb1db020809c276ee8002a080013900bf048012350e5000504b5090002408006a102b76881a2080ea5f00393c837808004490070bc801408000710800097ccbbcd011a0808e8d005cd8801008000c1080026b02f9e900140754100066073fb400580892ce7000054808c0800125019b9481544cc1dc00a4080042d0036948010080112700de8480020808a19002468800a0802573102174804473f45c007241564800e2048b04002a7d3bb0001e080142101b0e480629ce77000100800065025ef0803c14b1b8000e080019100b60c8066304df000ee89318400ce3211480564080fa51000110807c,
  0x8001c1a38a38802a0845a0700048c808020a11c00161b8508004e0557f40084080161500f6fc803c09437f700002480ae08020330006f0804a0804d2700924480280dc47c001409eecc005808002f9080051700b61d001e671628002a090bac0098080b0690008a480c60b8e3803640802b97000960802a080142f0d64dc807a08002a10a7608800608001dfa7015c80400f1584003c080033b0f7aac805079e004013c234d4400c00800a81001ca4801e1a328000480801d4b009a508008028a20001e08003fd0125448058599c6401340808911000394828208015c10049e880dc0805afd004830804a080bbf70019fc800a08010bb0019988014957100000a080013903fef4801a08009770219088036080059500511c801c0232d4002a08000e301a4c080ae1f4f4c002c032a0401f608004ff00912082de54ec6c0070080570100864c801463cc34003c16b64c0082,
  0x80125f02a2d0800e178744006a14490002300817b0f000260809c291428021608001b708003f50167150052080398b024a68800c080a939005b80801e120eac0006080480b041d18804223406c00600c6cb4000c70e1ec003c07755c006c080657102439c808008022e1000c7c806603674000820801cc903096c81b8080137b004c5480d6c514e0010e08002f50c4c74804208000f1080035502c101001e06fa2c00020809c49000740800c08048e5004028805a08024850253f4800a01cda000320662d400040800dab45f6e4800c31a6dc001e080075501de2080301668c0004233e25c00920875bc30001b8803a0801c13012d8c81a6053c7800cc4ea1c0001e878cec04c80803ba5015d94802208001752047b08074292b98002a0802d9d00c8b4800a08003f106c66080300e5800002408000b5023e08801e080163d00bc7c80060816f7f0002d0807208530f300015c8012,
  0x81c79f0002f8801c080036d3dc86080b4aaf2380024080026b2ec9508062cdbbb4027c9d869402220813f190001108030080038f39d390800a0801d990259448030080085140d6ac80440313b4000a08094e7002e808078066450003c021018001878ac9800504f5ab8000a1b3534005aa0f980001e02e23c005c09b0eab00001c8210080351700043c804e080f0c5001130803408227dd0005e8800c080009d0ecdf080547e8388003c1b8610003208002b308006c50071b50046057b40007e080035f6ceba4801208001eb080020b040261009640629c0092104ad0007e080113900172481fc0c50ac0060093be0500000c8024dda1a4001e7ab758007e5f9c7c001e08002a5006360800e01ec7c009a080ae8f00051080a2080016f0b7e948062080d88f00012881bc0800053271f70835a207fec00040574d4004408074b9006c7c801e0800d3d0088f08010,
  0x2abf400020800905006748800a0802b310077c480263d14980064100000b2d3f00c02c080244301064880280d9cc800240bad500078d82ee00014080585d0200488024361670000608041bd000e248022089820015c51067800241fb06000b008a800003a0809bdd001e84806208000470553e880b204c71c004a0362b0026808001d34590008018470d90003e275d6400121d5f300024080102b0034b8804808003d7412eb88070080075700a1e8805608005ab03817c80341958ac00d40e0a94021008002f902d794835a080094f033cb8803408002c5007080800e0949dc001008000c7637b6c800e092f0fd000038804c833d300066019e3c009608010f300c2288006d85d84004a01adf8006614fbac003c0292f4000a0808f71005e2080360803707010344805a08005b30037808048089cb230000f0804a2d53240042,
  0x8000ef136ef08006023c64002c080121f001abc806a08001cf05deb880360804e0b002ed4800808009550629e48040080abb9004554805008000c10209b4803c82cc84003617f038009601d324000a0624d8000e25442c001c08b83a50000b480320800a7f012ca0800c0804f09037958803c0800a81005ab0800608001f700db9480f608002e70098d884840800025080002b081331041c74c428001c0800fe90032a0803c080486d02ccb88020080064711cdb8801008a8c6d0000d88078072b580020793df8001208092b9000284809a0800095456600801e080026906f1d48044033b6c00286c8a54002c0808a0b0005cc80124cbeb0001068f2b000060801ea10009cc80920800683006860800a408abc0014080007f08002c505a2e5000a03bb50008cad054800780800a2100f2a88018080b3450065388226063384009606a92000c21e807400f408039a1001b8485b404138c0010,
  0x2b2c800344b3e10003c080663b0035b8809e080041900620c803c01f8c4001209a36bf000020800a0800ffb034a4c8018230e44002006469c0006019e10002a0303ec0058080065518de54803006c4ec002425f50c00900801a0301b414801e0800509006918801a1aecb4005e08002090289988014080382101d39080c008001c102d7d0805a080109d0f11bc8202032bc8029c080094300250081aa67c25c02820800eb9015428801e0805cbd0009ec800408003c71cbb1c806e0b6e7ef000008800608029ab02600c8094081c20b00048c800c40304400080553e4008e5248b0003c08001fd026688803cbac2a0000e08008db00245c800a089ffa9000030800e0801d41011bf480820800b2d07f23080c008000a765b710802a902ea400080878739000064804e12f2b000460804e35001524803608003f5b50218800c080001d080013d269341083a07a79c00cc0806b8900039c8012,
  0x8002dd029848805e1509fc000c08062e9021fcc8008092bdc0016895de800540803637002070807808013370223e08014089cb1d0000b8809a084377b0002048012081e3470001e0803c03c618003c0bc610000e4cab0c0046080c4bb0049f8804a3df22c00180f8d4c00961ed348002a08633eb00010c80c49c3a7400500835ebb00006481f2080040f082fb882e80802ac500086880eeaf46dc00aa3a3658002877aee800303250680002021bec00700c1464008a9939f0000e0842bc001003087c008a0801c99006fc08036058b3c00c008000bf08001f3023ebd009c0810b7d00120c802a0919080020cdb1780006080496d033734806621bbd000c40817b990000a8800e9860b4007608000ad172320813408be5800ea080013702e84486b80b2e3c008c08035770694b4801c080008908001f7029875001e09346800c8,
  0x6d0980038064f48001c0800db7004aa08026080055d03ec9c803608401e30001788028080160f10c038807808183970001388072080049d005e14807a3c6130000a08033b901d7548020135e24003a080855d0038b8805008001515a96c880048ad1a0000608003e503906c807a73b82000300723800048080027710cb50805802b5c0028e080009701bdec842c6ef2140044080220f000ab480e40802e9d0072ac80de08008bd0229c081060c71c4006217a070003a08ef74000c107a0c006c5f94e40024080092b0111cc8014d8dacc006c1f0e440006080cc4d000338802408000c1021b908036109574000a08003a100723080c0080c197000ff0806c08012b5003dc8803c0800fa306d0e080200833e1b0004608102a80874002208005773ba8b88008100002994a54881c0080f7ff00193885ca080153d00f38480082b54ac00541019bc007008067030060e4804a,
  0x14984000e80801fe70039308126080004fa59aa4807408eb9f9000014807808012b30cb714800a0800071022d5882465e45ec018c26de7c001a1075a00010137040000c08008bd002dd8802006cf8800120801343007b4c802a065c5000060800517017b9c80366485f800d60f75cc002c0803dbb05d97c800c47290c001c29be8400260a7008037008019ed064fc8802a03ae3c00620267a00048080149f02f390828808003298cd340800c08009ef002368801e0bde69d000004801c0800757005ba4803208163f10016d08040081c62d00171080b40800907008508800e0806c7d00043c80e80835851000744806633dd700008082aaed0000a080160800fb52361848098125fa40108080079f366c4c80e23460b000da08081df002264807008020ab003474805a08062830004c8818c072c90024c734a7801be0a628c001c70620c001a080010d08002a500d4510064,
  0xdcadc0032085ed1500019080a82bc0400124080457d0435a884da09c095100000c801a2ad01000480fde80004608289db0000b4800e080213503ddf8803a902544003e214b580004080014b01b1e0804a080074f004ff480063739c0000604828c02c20815ee900177080f00800971001950806817ef000012031dec000c1e00a4000a0825b77000090801e0a7e83d00000c80140807d3f013804804e08013c30f12b0804c080927100bad8802c0803e0900164080c003c1c0001c13a478001a0800cf7038e1c800c0800527007b34816208000c73c98c8831e080ea71001e448114081843f0000a4802e0800c9d001cf8801a08000bf03140c803a022f50000203758c0022031bd8006c051030004e080003b08009eb03fad5002a23f880006e040c2400e8066a7402b808000f113fb3c803208002bda4d800803408046d3028038802430dad000500801e2f0046108078,
  0x6c38b400700a53fc001408012b943736c802a09c3f51000010803c0d425800420804c5501a08480547108c4003c08182e10001dc805208005cf9901508044080569b00ecd8800a080035b00d86c8050724454004e092a20b000028827005427802e80808fad0001e88016080015b080017b02fae501ee08001af00e320802808018b9007950800e080069d020834806019598c00c608015970325e880521d45640042080002508004450db60100480800e75005850801a08006df00872c801801b12400c0080055d0e53c4802405aa3c000a2940f00018155d00002c0808851000868804c084291300009080060800dcd5f1e64802a082842f000db080600804973000bd0807e08005270b1fcc806c0803ba500b3048032cbd998015a08171610000fc803c080051b2b8f8481da0805c4b000588807a04fa5c00720800083640600800c0800133011a08804002ad68000808002870fc8f8801c1800005b9c520802008c54e90000208076,
  0x801f39000bac8012080031d02e320802a080075103099c80304fa9940012080029500f8e8805c0844a410000d0802e080531d0099e4800608061910003a8808a32622c001e0811ce30010c8801208006cd6a55048062087a9f5000170806a080701900426c801a08007eba16dc8800c3dded00042081a0cf001484806a08043f100613880aa0800d1f0149a4805e0800517014f88801e08008bf002b8c80421a90b8007208007db80417480480800b7b01208480020865501000250802a0f5a1c00220800167203058800e227804001c0806e890078b4802cae04540030080ad5f00020c80fa0219d801fe01a2bc05000abe0c021402f6c4013208000e301d1f0800e675c1c0018080d09f000124800a08121af00051080fc08006df05d4088044092707f000010804c0800dc7003e2880140807e35003530800a0808a350003e4801e7a0d6000120825d8100009c801a317c18000c01dab0000c1621480006,
  0x8251590000cc80440800409006644800a08001374160b8803c0800ad90413708012080175d01b5c4807208004930a62d8802a080022394d5d48018080078d019c2c80de1d0e98000e510ddc00760802c0f0011a0818c080406d000978800e080013300cc6480702b8834001803495c008c0801e4d001774803448eacc033813fb5c002e290e500002080154103142c80300808c5d000d0c8030057e14004c044a9c0120080055702e0148110da9e840298080427d000eac80c8080570500443c8004d52694004e080003b0d6290800ea1486c004c08005b3002cc480080ce2a6d00000480a0080003d095c94807e01fa1000620805f650079948024090459f00005c8052080016700ce40803c08001253992e8802a0951e4006608bde8006808016190400b8801e543b140006236b90013e21644c0024080262900067482047f04e405b20802cdb001b20806608a05b30000a48028,
  0xeeccc0070af8084000c080002f08004a30c9f25000605b4e800180801d1b128d48801a756374002a98ae90002808000170800035287761002c0829fff000148801c417810001e0ff8c40002047f50001e02438c0042031e700004080013d09d7b880540802b3100162080b61427ec0508c9ecf40024080715f00b634800608411cd0004b08002445b1c0046080dea7004e00803c340728006c0b6490005a03e18400080806377001fac802a0cce98029e08192010003848096553c50002a080d9a900044480380e64f40028079b3c00b02e91b4000608007370093d08036021be4003a04467000d208336a700006c810a8c945800ba236efc0306083e42b000158813c78d260001408004a931bf58802e080179f1d4624801e08005d5006ae0819a056fa4001e080411100041080ea08001e7013d14809c0800b2301da4c8070,
  0x2cd20002e08019810488dc810431d954005821c09c0048042054030c0801a6910064480500826939000244800c0805e490003f4805a080458f00342880944b00f0000e0804fb7000c04805408009ad059854803c08003590330ec80360803e65061d4880061a44e4000a01cc08009808002230800745007919009073f85800cc08007db030b2081f80804bcb000d30809c02d7e800c40800aed5bcdd0803008099950058b0801e453a14000c09ee5c003248dda8005a13b25400405741ac003e05ba1800340800313b9a3008074678958006a080dea10001d4803604dd18013808016eb001068802c2fbfd00010080f7bd002c1080c20900f400f6080042509b78081d4080020b020d0883b20800b5700384c8008080006b043f54800a08036af025fb080061cfcec000eb47298000c0b1bf000a0392eb001040a5b0d700000881a202708400ec,
  0x659d38002e266ea4027601ab2003122759ac007a7a1e38000a08002090085148074094ef0700001c80420441080054080031d00c020800a078c3c003c0bffac000e88a048006c0800527003f20803001fa80001e088a96d0000c4808e078528000c1234b000200806d7b00047080c4080008303f4088008082f1cb000098807e08007f704e01c804e08000b308001cd0743210046099a440042c48cf000b00bbcd00012048d9c02b2380e4801488c5de801b20cdc987000004801c080018508001a30d5b1d0062d7b3880004080060d0028b0801e084f28f00018c80360401b8005408008050908a0828208007c901fc8c808004019c0012073d980028162ee8004e131c7c001e08010911f8030801a58fe34003a0805723000378809c6e9a90001402e138003c08042e30008b0802408270bb0007e8809a08050830004a4801a,
  0x81827100174c83aa0801da7088ad8804c0810e4700360080140824ecf000928815087fb4803ba0800d3f1451fc8004080149f07811480485d981c006208002812ad9288046080007f08002510501e5000c0803983070aac802c080a03900082c800608051d3000ce080041838b8000c08000b5029040802a080013704cf74806c080037700b34c800e0801b6b00117880cc0806c05001820804c1ddfd8003008004457705c8802001d518000a0809a75006a14806215497000ba4119bc002a08008050020a880520800c950185f4833208154d3000280801c41f058016243131c017a0802d7108f250802c2fb5f8003c18c3400012080134f30194c801005fde4001e0e94c00014080102102147880064be89c0108081a70500038c8042be4c080004038fd0000608000b30eea7c809c08011ab01ba44800c080819d001aac8002080017b068ad0801c2a793800262094640256992160017c,
  0x2091c400360801c33123e68805a050a44005a080051b145010813c567768002a08006a3059b148372305ee0000601e4d4001429524c009603e980003c0805e45002908802a08294a9000dfc800c08008db00dc9c80640da6940066080349d021fd8808a080a52900b664805a0c114000aa77a41c00280822f870003b4802008010f30091cc800a11fc58008c4c0670001208e65e500001c86ca0804e170034f881d608002230bd434803c080008b0a1284801c0af1dc001a4392c8007ca60a10002a6d7f7c0012090168000e29f05c00580800329063eac8026080204d0010a08048020e90000a080194903c4ec801e080033d05898080c008002a5007200800202711c00060eaf10002a24d9e4000c08000d3be7dac805e080116f001188802a080332b00111c805a0800943002940800e2d3c9400280800c251bfedc8062080aa17000e508052,
  0x52fe980010082de3b00010880ae939f6c001e080006508003df091801000808810af0000508016083410f00005480200c1aa400f6081c8e900075880ac0c024000980800a759702d0801c3b9298001a03ad6c00282c5494005c080ef7100067c80a20801a2f019e2880a8026728003a04f584000e150ff8006c08017bf15bc60805e1c5bf4016808695f30000cc851203b450001004011000140801ef70011c880040736200008080017507841080160cbf1c003e1d4898001e0800c3100137c800467eb9400504017a4004c08004cf211ecc831208005fb0dc758806885b0e80022080220f00813c800208005cf9d40908058736f8000145bf348004c0456c00074bc43c8000446f290000e08093d7000194809a080004708058080080800241009a108184080038b0c68e8805003ffc8022c0803a4b035cd08068080014b021d60801e,
  0x801459057dd4801e08000c508001bb2946f1009c080166f000c4880320751c400220800101044f1080c80872d8b000020805e426d7401e002402400080800db705026c801209eb75500001080480588e00034080321d000918800c08003e517f6a0801805cf70007808022210026408014947d68000661267c00360800259b8fa20804899cd70003c890788002a070874006a08023ef000bd0845c08005d1008a1883d408078a10002b081d2080139d00b2d4810e0830fa10000f0802a311f040008080266f00a67c802a7368b8001e0800223019d8c8028cfc87c00020c2438001808b988003408121b70000f0800c080655f0009a8803252700c00240807ea70022dc80040806421001e248032081dd23000d408006080055700ef14801608004d5176cb8803e080178d001b34801c2a3ce400cc01af4c00a808000b302b79483c208006f70e4b0880d60803a0301464c808408000e9012534803e,
  0x80035502475c80360801b65192cf0800608045ef00e394800c022d7c00380800ac113ef1c807208002e701f7a88250393d3800a40903225000010806008002ab0728b08006172b2c00280800d3f001644807208000df08008830120910180c8d030000207c3e401a4080103d002a1c8052084c0ed000060801e084f4cb0002f480480802a9704ad2481fa56842000be8447ac002a080004308f1f080380800b030a8fe0801e098cf4d00001c806003011c006a03bf10000e929aac0036081c0ab000148807ec107540022080c997001968804a0800fe90de3ac82dc08010af13751c80280ce0dc001208015250024a8803025609800a2080a7d7000174801a082b10500013080a2ab0004003a21b508000c0b9820000808004fd0073d080be04b09c0074a0a23404ae0a6350010e04887c001a081b1550001c0803c87a1980088080109d0015a8800e08013490128148028,
  0x8010730c04548052a47330002a14a69c00120413880008035638008e3804e40026080ee49000140802808005f30cee50807201a814003c518364001a0260200070080817d000a80806208000bf0adbc4802208003470a771880180801d9f018c4880727fc35c0026082d643000118800a08040f9057c2480201a39540028a597d400120800cf10cf3f080b42869c80030080357d003858800c0802da10b2a70804e080059902724c81800421a400060800c07087408801e0941f4008cb1fb4401a8080036d020de48098081085f000de4804c0800e5d00102c8020080229f002adc80c6080079d2b2730800408000890d213880180817d2f00010880060814a6d001cbc804e0405f000060800acf0029dc82cc0f9674008804160402d202b2f80012080071f043d8c801c080396b000594802a0351d80072286efc008a1defb000740800c0b0f50488016,
  0x8009a31f7248805a9369d4002a3e14f0003a259944005c32818c00541d13f4003408001a5014c94812c0801795034d648192084018f000048835a08096310003fc839c03093c002c6fb5b400540800119347bac8006080ae71003860804208082b10012bc804608003350a5330801238ea04003c06de6c0038231ddc001e0a8edbb000008800c46627000180a18000024144718000a10280400140813997002c248040084a37d00005480560822b130007d0802a07427c000a095658001a080fe4d002a5c80101548e40032080217d002650800402eae8001409cb000060028240000608002230b6e0480a86b4d9400180aef14003a080036d015cc0813a0812adf00091c801008001cf00bf04803608014e301f44083329ee0c4025e0956ded0000208034080082904b6188086c1796c0180051d9401c20c8bd8002a,
  0x8001cd83709c81b20740780150c1f858004608997070000cc8036220e60005ca5f988000a0caecc006608003f500472881d408018b326dea08210080c5d70093c0806808644230000b0801e082b00100047c80a601d4d8002c08008dd008d5080c401f8a800560802bbd000854803c080099b0030648012080049d016f4080160e50140014078c3400100800bcf0016448080a26cc4023439d10c007608047710083b8817c080008916580080480a0f90003a08008db010914802a406008000c9dd2b000180801d630fc960802008006f1013f608030207040008207f53c0050080244d0808fc8592080281f07f218804e4625ac00240804c7301001480b60801639003958800a08012470a3ee4800207ebf000240805a17000a18801008cb98001805bcf800060ed2940056080018d675ac08018080251900a25080dc08000df015cd88062abd034001e,
  0x8007610058488034080005908001a326d481006c339618011608019b10058b48114080083f56281c802e080050b426eb88018032dd8000608025f90aafdc8018080c6f100090c801e08000c7171e10800e080c4870004b4805408075a7012dc4803a080033d10df88817608044230193cc8102adda5800760868c5100012c854804fa6c000a0804d6502254880260803e8700044c8066024f80000608018d70ce2c4802e7b1e1800500c81f8000a08169ff0000e48012080e6ab0027c0806e01b604007e08131cb002498800a0f67bc000c08025bd0015cc8012d2c7c8006601dfc4017a2f4bb800ba08cdc4300006c804e05164801a608034130018ac803c2d31840018079ed401c60807d8d008dd881b80802a01000608801e163bac000c0c9d6870000048042080010125aa80801c0800199009e28807216cd7c007e080394d003498803c0815d69000270807408156fb002d08801203e8ac0124,
  0x8024d90045b4802008018f500abd4802e14ded0002c0827397000ba8804c0814c590001e08062542dac0630520a8400a60800e57004530801a10419400580837da5000054800604d64000660800565031254801808093e50001ec80065dbad800aa742dcc000409ed63100000c804e08039af00414081e04d988000420802e9702fe14801a083b7fb0001e8801828373800600bed78003a081b2e90001bc8044d8679c001c902e44002a080af13000ff080962c7b9400689ec24c000a26dfc000380800443004e7080dc08019450270d880d20562d400680800cb9004f3c801e08000a701b208801c080116f00e2b080320800eb100289480480442f400100801db70166d48644080042500cefc816e08026f500ed5880128e6c4c001808002c5080b34800a0804789020070808041b6d00048080546b009140803c080079d0085588016080f25f0010ec8012dac6880008,
  0x59c334005c08086b700cafc80465356f80072c210e4000c4fb21c004e08002330b9d308006080048b00852c804e59b30800c651417c00260800175080024101fab100160800869575d3c808008001010424848036981b48004e01eb2c000408018fd0034148018081e9770007148048084f4950001a48018ac113c000e08003590141288016064f14002a0809a8b000b5880840806943000420802408001d30275888044080e1f700011080f64a6434015a08047a5007ad080080800209007d20804608937c033e0800373004a0882d04eae9801e00804847037628800a05bd6400140801a0306fd0480160253500020175990000a4823f400062642d0000e080206900163c81e0709864000c08fe9c00100319d400360800ceb008d30802409e77800200800d03710078801043ebe80006080050b177204801208005170054a8807e07cb540018,
  0x8000891fb8f480a8080023b080059f00b70d40201dce1c000a03dc38001218108c00140a1af4004e080a3a50003808070036f600018080363101863080180800a81109ec08006083679d00075c8062326990006449df28005602ac1c001e200b40007027f7e002e44737680300080103f00eea8825e080166d0010dc80101867bc00e608001990a3f708028080009d08000d30785a100120801a690a2324801e08003cb60abc08032080016105c78c80d60801fbb00111080503a5c1000120a0d0c0046080009508007c301b121002004082000280801d8718a8f08012080031d004f74801802019c003c08043a5000bc4803008001b1095f1c800cc434dc000ec43c10010698edc40030080e4d300014480d20800071080021d0cb3a1002008802c90000a080e459f9f8007c080065310c1a085a208013f304b63480941aa9e4000808208850000dc8046080a4f300caf8803202998c0034,
  0x324bec003c080051b018eec8004082f2070002c48054080ec1b001d64800608b398001e0801d5d000bac80ce0829da30009a0805e06114c002c08153350015ac802a080994900249882ee301f3400461b2910003c075a38009c080157d030de080080806b05001a30803405a8e80078641478001e29589c005a081c43b000ac8803e080430705128c8010080ffa9001adc802a9b1018000c0a8780006c1778e80036080009508000e30f54fd006807a78c009a08005e702218881ec026fa000c614aa5c00200bb28c00880b3574001808008592a5eec804e0f56e8000c275fa00072068e2c003208003010158788004094067b0000308104082afaf0006988012080661d000dac82c83d6b9c00740b8f3c00426654c801860820f8300028c805e08004930065a08074089ae8001845438802a05c33980124081de13000240805a,
  0x3162bc001625ede00020080247f0d8020803a0886a4001490760c00281a62d40020ddc6b40030080a6c900064c80161010b8009208018d100611c80de06e2b800600801b47005d8884083bc42800585be1380056080010f01c87480465c99d00024279048001e08043e100083480120800b5d019ab8807808033eb000d38800608001bb0683048014080913d000a6c80100ce43c00020800a67008ea0803cd72778005208157970000e481820256c001a80800773b9b6b080f0b3f85000fe0801d3f0ca37c80400802f29002484803e0804e19009478803a08009fd0129fc806c03b484001e0803fdd007530800284d93c006a076a88004a0816f390004dc80760802c4102e6f88260d85e1801e008062950135c8803c082e9a900034080224010f40066082cec3000b10806c08000a7080016f27ecb9005c08047ed00332080040855c450001f8801e022dc40038,
  0x43bfc0030187d1c007421fe54010024273c00080800d2d001514805408054c5000c8c8010080daf500045c800c080015d08001cf011db5000e14b0a0004e79de6c0030080136902ef54800a080018511265080120802c8700717c804808002f5005c1c81f23981a8002a01dd6c01da1e7d1000d2029bd40350084447f0000748024080121f08b09480485fac4400961faf68002abaf4240058080e34d0030fc804408008230022ac8028080a98b0003e4807409350c009608000a3059f48803c0801145006c40801c080215907cd8880080802c2f000988805e177e1c003206af48000696d8f4001c189c9c0042b181300056bdac0400644e096c006e08000710678408148080f23b0009908408024ae000ae06efac00127510e0006e13914404420800269009cc0803e30920c00360809043001088800a0d008c005c,
  0x72cfb400062f442000f80310d0001c080ff8f000ca8800e0819afb0024ec801e100006708c0e0809a970d34000287f98803720803feb023c3c8204091511d00001c82e6cf41d0005a0800a1f010374803e08000e302f1408076083e95d0000b4803e7a8e5800480236980010080273703a098800e0810c8700016c801c2f37cc00020921b0003a0807dcb000804800c46a57400ce071c78003a0803c4005498f76c0012080005908000950e959900720800463121944800e0a0d1af00000880220800665051b648012080878f001680818808001af3f199081380808e690002008634080008908002f9021499002a31fa04003c02070c00121498980060819c18003e1c012400129a7188012408001d3d2c300801208010af027c9c800e08004933961c0800c08001a30179c88046082e6c006e849ac00010080002f05e560803eb32f9c001632b3f80042,
  0x60478003c02288000c60609bc03ee080096b001a28821c080089f007ce08018080001708002ab89199100020814ea300321480e4c79c9c000c080004708002391c9e2d005a080376102be0880760801feb0c17c48056080cca3003f8080100faaa0008c082bd470000c8805408007d3006020803007ab40005808000f1021ed0803c080078d02abe8803e0a397c004608046130004508012080366b002bd4804808b584007a0ca388010008835d900007880967bcbf4002023a2fc00520815263000198800875eeb8004808768bf0000f8803ca56ec0023808036e90019b08534080148d00d0c880c88a2918001860b4e800100d10e8004a0801efd08ccfc8078080e5930070348004080189b00852c805ccc17b400240800c070046b480520800cfb0384a880120801319003714800e080076103e308804e4cdb9400063b2ed000163d494c001840a1e4002c08068590008148028,
  0x1624b805ac1ce1d00064059b38001408049730004a0801c2a17580030080c12b001ba8800208011ef00262c800c080402b00037c8010080006505c97c803c0275c40036081102d0010c8804e080159b0ed4d4803c08004193ddd9c82a0a8579c001808012532d22d480c026f0ac0050080977f000c448028080092b1f47e48012566970000e2d4b0400a225c4b0003608019db003eb4800408022ed00285c80384d659c000c81dc24001e080024b01263880589e09b803725d7f8c00620800427143d2080fa0800841026ea4809008002a102a0b48014c9c6d4003c08009ad02d9ac804208053f50042988136080017f6e703c800e40aa20001e0803067036584802a0803ad500bcb0800a0801c4b013ee480140811e6f000c2c805408a2f1d0000748024080014b364694802e0800115080049d0142f9001802a6a800560800dff0fb75c8018690aac000608007c90b5a9080160800ae51262ac8026,
  0x81a33b000bd08006067e6c00320b4be00022080e80700096c804e047880008c0ea5980084145d600022080d933000fcc802c16b98c002e13ba9800240806ddb00822080240250f8003e17f564001c0913c2700003c80140806ff701c174803603017000cc080164f016dd8803c08010c9001880803c036598029a08009432294a48108081c2dd000a0480ae,
]

theorem S0 : RSFrame.seg 52999942000000 52999942997740 0x410410000114514114500115515001554515555510514544100154515555550514105100554514555554515545551554155555414114544115554555555555554515545554554555555555555555554555555515555555555554555554555555555555554555555555555555555555545555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999941991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52999942000000 52999943000000 52999942997740 0x410410000114514114500115515001554515555510514544100154515555550514105100554514555554515545551554155555414114544115554555555555554515545554554555555555555555554555555515555555555554555554555555555555554555555555555555555555545555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999942 * 1000000 ≤ n → n < 52999943 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999942000000 52999941991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999942 <= b) (hhi : b < 52999943) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999942 52999943 RSData.cov b hb hlo hhi
