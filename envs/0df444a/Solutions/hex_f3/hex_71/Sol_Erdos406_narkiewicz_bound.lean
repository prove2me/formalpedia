-- Prove2me | solution 1 for Erdos406.narkiewicz_bound
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T12:41:58.871756+00:00
-- url     : https://prove2.me/submissions/19c46d0c-509e-4b4b-bb8c-61e1ea01e739

import Mathlib

open scoped Nat

namespace Erdos406Narkiewicz
lemma orderOf_four_zmod_three_pow (k : ℕ) (hk : 1 ≤ k) :
    orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) := by
  have h := ZMod.orderOf_one_add_prime (p := 3) (by norm_num) (by norm_num) (n := k - 1)
  rw [Nat.sub_add_cancel hk] at h
  simpa [show (1 + (3 : ZMod (3 ^ k))) = 4 by norm_num] using h

lemma orderOf_two_zmod_three_pow (k : ℕ) (hk : 1 ≤ k) :
    orderOf (2 : ZMod (3 ^ k)) = 2 * 3 ^ (k - 1) := by
  have h4 : orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) :=
    orderOf_four_zmod_three_pow k hk
  have hpow : (2 : ZMod (3 ^ k)) ^ (2 * 3 ^ (k - 1)) = 1 := by
    rw [pow_mul, show (2 : ZMod (3 ^ k)) ^ 2 = 4 by norm_num, ← h4]
    exact pow_orderOf_eq_one _
  have hdvd : orderOf (2 : ZMod (3 ^ k)) ∣ 2 * 3 ^ (k - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow
  have h2dvd : 2 ∣ orderOf (2 : ZMod (3 ^ k)) := by
    have hcast : ZMod.castHom (show 3 ∣ 3 ^ k from dvd_pow_self 3 (by omega : k ≠ 0))
        (ZMod 3) (2 : ZMod (3 ^ k)) = 2 := by
      rw [ZMod.castHom_apply]
      exact ZMod.cast_natCast (R := ZMod 3) (m := 3) (n := 3 ^ k)
        (show 3 ∣ 3 ^ k from dvd_pow_self 3 (by omega : k ≠ 0)) 2
    have h1 : (2 : ZMod 3) ^ orderOf (2 : ZMod (3 ^ k)) = 1 := by
      rw [← hcast, ← map_pow, pow_orderOf_eq_one, map_one]
    have hord : orderOf (2 : ZMod 3) = 2 := by
      apply orderOf_eq_prime
      · decide
      · decide
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr h1
  obtain ⟨m, hm⟩ := h2dvd
  have h4m : (4 : ZMod (3 ^ k)) ^ m = 1 := by
    rw [show (4 : ZMod (3 ^ k)) = (2 : ZMod (3 ^ k)) ^ 2 by norm_num,
      ← pow_mul, ← hm]
    exact pow_orderOf_eq_one _
  have hmdvd : 3 ^ (k - 1) ∣ m := by
    rw [← h4]
    exact orderOf_dvd_iff_pow_eq_one.mpr h4m
  rw [hm]
  exact Nat.dvd_antisymm (by rwa [hm] at hdvd) (mul_dvd_mul_left 2 hmdvd)

/-- Numbers below `3^k` whose ternary digits are all `0` or `1`. -/
def B (k : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k)).filter (fun q => Nat.digits 3 q ⊆ [0, 1])

lemma card_B_le (k : ℕ) : (B k).card ≤ 2 ^ k := by
  classical
  let enc : ℕ → ℕ := fun q => Nat.ofDigits 2 (Nat.digits 3 q)
  have hmaps : Set.MapsTo enc (↑(B k)) (↑(Finset.range (2 ^ k))) := by
    intro q hq
    simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq_lt, hq_digits⟩ := hq
    simp only [Finset.mem_coe, Finset.mem_range]
    have hlen : (Nat.digits 3 q).length ≤ k := by
      rw [Nat.digits_length_le_iff (by norm_num)]
      exact hq_lt
    have hlt : Nat.ofDigits 2 (Nat.digits 3 q) < 2 ^ (Nat.digits 3 q).length := by
      apply Nat.ofDigits_lt_base_pow_length (by norm_num)
      intro d hd
      have := hq_digits hd
      simp at this
      omega
    calc enc q = Nat.ofDigits 2 (Nat.digits 3 q) := rfl
      _ < 2 ^ (Nat.digits 3 q).length := hlt
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlen
  have hinj : (↑(B k) : Set ℕ).InjOn enc := by
    intro q hq q' hq' heq
    simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq hq'
    obtain ⟨-, hq_digits⟩ := hq
    obtain ⟨-, hq'_digits⟩ := hq'
    have henc : Nat.ofDigits 2 (Nat.digits 3 q) = Nat.ofDigits 2 (Nat.digits 3 q') := heq
    have hq2 : Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 3 q)) = Nat.digits 3 q := by
      apply Nat.digits_ofDigits
      · norm_num
      · intro d hd
        have := hq_digits hd
        simp at this
        omega
      · intro hL
        exact Nat.getLast_digit_ne_zero 3 (by
          rw [← Nat.digits_ne_nil_iff_ne_zero]
          exact hL)
    have hq2' : Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 3 q')) = Nat.digits 3 q' := by
      apply Nat.digits_ofDigits
      · norm_num
      · intro d hd
        have := hq'_digits hd
        simp at this
        omega
      · intro hL
        exact Nat.getLast_digit_ne_zero 3 (by
          rw [← Nat.digits_ne_nil_iff_ne_zero]
          exact hL)
    have henc2 : Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 3 q)) =
        Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 3 q')) := congrArg (Nat.digits 2) henc
    rw [hq2, hq2'] at henc2
    exact Nat.digits_inj_iff.mp henc2
  calc (B k).card ≤ (Finset.range (2 ^ k)).card :=
        Finset.card_le_card_of_injOn enc hmaps hinj
    _ = 2 ^ k := by simp

/-- Residues below `3^k` whose ternary digits are all `0` or `1` and which are `1 mod 3`. -/
def A (k : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k)).filter (fun r => Nat.digits 3 r ⊆ [0, 1] ∧ r % 3 = 1)

lemma card_A_le (k : ℕ) (hk : 1 ≤ k) : (A k).card ≤ 2 ^ (k - 1) := by
  classical
  have hmaps : Set.MapsTo (fun r : ℕ => (r - 1) / 3) (↑(A k)) (↑(B (k - 1))) := by
    intro r hr
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hr_lt, hr_digits, hr_mod⟩ := hr
    simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hr_pos : 0 < r := by omega
    have hr_eq : r = 3 * ((r - 1) / 3) + 1 := by omega
    have hdigits : Nat.digits 3 r = 1 :: Nat.digits 3 ((r - 1) / 3) := by
      conv_lhs => rw [hr_eq]
      rw [show 3 * ((r - 1) / 3) + 1 = 1 + 3 * ((r - 1) / 3) by omega]
      exact Nat.digits_add 3 (by norm_num) 1 ((r - 1) / 3) (by norm_num) (Or.inl (by norm_num))
    constructor
    · have h3 : 3 * ((r - 1) / 3) < 3 ^ k := by omega
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [hpow] at h3
      omega
    · intro d hd
      rw [hdigits] at hr_digits
      exact hr_digits (List.mem_cons_of_mem _ hd)
  have hinj : (↑(A k) : Set ℕ).InjOn (fun r : ℕ => (r - 1) / 3) := by
    intro r hr r' hr' heq
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr hr'
    obtain ⟨-, -, hr_mod⟩ := hr
    obtain ⟨-, -, hr'_mod⟩ := hr'
    have hr_eq : r = 3 * ((r - 1) / 3) + 1 := by omega
    have hr'_eq : r' = 3 * ((r' - 1) / 3) + 1 := by omega
    have heq' : (r - 1) / 3 = (r' - 1) / 3 := heq
    rw [hr_eq, hr'_eq, heq']
  calc (A k).card ≤ (B (k - 1)).card :=
        Finset.card_le_card_of_injOn (fun r : ℕ => (r - 1) / 3) hmaps hinj
    _ ≤ 2 ^ (k - 1) := card_B_le (k - 1)

/-- The digit-restriction predicate of the target. -/
def Good (n : ℕ) : Prop := Nat.digits 3 (2 ^ n) ⊆ [0, 1]

/-- If a list consists of `0`s and `1`s, then the ternary number it represents has
ternary digits all `0` or `1`. -/
lemma digits_ofDigits_01 {L : List ℕ} (hL : ∀ d ∈ L, d = 0 ∨ d = 1) :
    Nat.digits 3 (Nat.ofDigits 3 L) ⊆ [0, 1] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a = 0 ∨ a = 1 := hL a (by simp)
    have hL' : ∀ d ∈ L, d = 0 ∨ d = 1 := fun d hd => hL d (by simp [hd])
    rw [Nat.ofDigits_cons]
    rcases ha with rfl | rfl
    · by_cases hy : Nat.ofDigits 3 L = 0
      · simp [hy]
      · rw [Nat.digits_add 3 (by norm_num) 0 (Nat.ofDigits 3 L) (by norm_num) (Or.inr hy)]
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · exact ih hL' hd
    · rw [Nat.digits_add 3 (by norm_num) 1 (Nat.ofDigits 3 L) (by norm_num) (Or.inl (by norm_num))]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simp
      · exact ih hL' hd

lemma good_residue_mem_A (k n : ℕ) (hk : 1 ≤ k) (hn : Good n) :
    (2 ^ n) % 3 ^ k ∈ A k := by
  classical
  simp only [A, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact Nat.mod_lt _ (pow_pos (by norm_num) k)
  constructor
  · have hmod := Nat.self_mod_pow_eq_ofDigits_take k (2 ^ n) (by norm_num : 2 ≤ 3)
    rw [hmod]
    apply digits_ofDigits_01
    intro d hd
    have hmem : d ∈ Nat.digits 3 (2 ^ n) := List.mem_of_mem_take hd
    have := hn hmem
    simp at this
    exact this
  · have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega : k ≠ 0)
    have hmod3 : (2 ^ n) % 3 ^ k % 3 = (2 ^ n) % 3 :=
      Nat.mod_mod_of_dvd _ h3dvd
    rw [hmod3]
    have hne : Nat.digits 3 (2 ^ n) ≠ [] := by
      rw [Nat.digits_ne_nil_iff_ne_zero]
      positivity
    have hhead_mem : (Nat.digits 3 (2 ^ n)).head! ∈ [0, 1] :=
      hn (List.head!_mem_self hne)
    have hhead_ne : (Nat.digits 3 (2 ^ n)).head! ≠ 0 := by
      intro h0
      have hdiv : 3 ∣ 2 ^ n := by
        rw [← Nat.ofDigits_digits 3 (2 ^ n), Nat.dvd_iff_mod_eq_zero,
          Nat.ofDigits_mod_eq_head!, h0]
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdiv
      norm_num at h32
    have hhead : (Nat.digits 3 (2 ^ n)).head! = 1 := by
      have h := hhead_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact absurd h hhead_ne
      · exact h
    have hcalc : (2 ^ n) % 3 = (Nat.digits 3 (2 ^ n)).head! % 3 := by
      conv_lhs => rw [← Nat.ofDigits_digits 3 (2 ^ n)]
      rw [Nat.ofDigits_mod_eq_head!]
    rw [hcalc, hhead]

/-- On an interval of length less than the period `2 * 3^(k-1)`, the residues of
`2^n` modulo `3^k` are distinct. -/
lemma residue_injOn {k x : ℕ} (hk : 1 ≤ k) (hx : x < 2 * 3 ^ (k - 1)) :
    Set.InjOn (fun n : ℕ => (2 ^ n) % 3 ^ k) (↑(Finset.range (x + 1)) : Set ℕ) := by
  have key : ∀ a b : ℕ, a ≤ b → a ≤ x → b ≤ x →
      (2 ^ a) % 3 ^ k = (2 ^ b) % 3 ^ k → a = b := by
    intro a b hab ha hb heq
    by_cases hd : a = b
    · exact hd
    have hdpos : 0 < b - a := by omega
    have hmodEq : 2 ^ b ≡ 2 ^ a [MOD 3 ^ k] := heq.symm
    have hle : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have hdvd_diff : 3 ^ k ∣ 2 ^ b - 2 ^ a :=
      (Nat.modEq_iff_dvd' hle).mp hmodEq.symm
    have hdecomp : 2 ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
      conv_lhs => rw [show b = a + (b - a) by omega, pow_add]
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hdvd' : 3 ^ k ∣ 2 ^ a * (2 ^ (b - a) - 1) := by
      rwa [← hdecomp]
    have hcop : Nat.Coprime (2 ^ a) (3 ^ k) :=
      Nat.Coprime.pow_right k (Nat.Coprime.pow_left a (by norm_num : Nat.Coprime 2 3))
    have hdvd : 3 ^ k ∣ 2 ^ (b - a) - 1 := hcop.symm.dvd_of_dvd_mul_left hdvd'
    have hz : (2 : ZMod (3 ^ k)) ^ (b - a) = 1 := by
      have hz_nat : ((2 ^ (b - a) : ℕ) : ZMod (3 ^ k)) = 1 := by
        rw [← Nat.cast_one (R := ZMod (3 ^ k)), ZMod.natCast_eq_natCast_iff]
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow (b - a) 2 (by norm_num))).mpr hdvd |>.symm
      simpa using hz_nat
    have hP : 2 * 3 ^ (k - 1) ∣ b - a := by
      have h := orderOf_dvd_iff_pow_eq_one.mpr hz
      rw [show orderOf (2 : ZMod (3 ^ k)) = 2 * 3 ^ (k - 1) from
        Erdos406Narkiewicz.orderOf_two_zmod_three_pow k hk] at h
      exact h
    have hleP : 2 * 3 ^ (k - 1) ≤ b - a := Nat.le_of_dvd hdpos hP
    omega
  intro n hn m hm heq
  simp only [Finset.mem_coe, Finset.mem_range] at hn hm
  rcases le_total n m with h | h
  · exact key n m h (by omega) (by omega) heq
  · exact (key m n h (by omega) (by omega) heq.symm).symm

lemma three_rpow_alpha : (3 : ℝ) ^ (Real.log 2 / Real.log 3) = 2 := by
  have h := Real.rpow_logb (b := 3) (x := 2) (by norm_num) (by norm_num) (by norm_num)
  simpa [Real.log_div_log] using h

lemma four_thirds_le_two_rpow_alpha :
    (4 : ℝ) / 3 ≤ (2 : ℝ) ^ (Real.log 2 / Real.log 3) := by
  have hα : (1 : ℝ) / 2 ≤ Real.log 2 / Real.log 3 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
    have hlog : Real.log 3 ≤ Real.log 4 :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hmono : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (Real.log 2 / Real.log 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have hhalf : (4 : ℝ) / 3 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

lemma three_pow_mul_alpha (m : ℕ) :
    (((3 : ℝ) ^ m) ^ (Real.log 2 / Real.log 3)) = (2 : ℝ) ^ m := by
  rw [← Real.rpow_natCast (3 : ℝ) m]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show ((m : ℕ) : ℝ) * (Real.log 2 / Real.log 3) =
      (Real.log 2 / Real.log 3) * (m : ℝ) by ring]
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  rw [three_rpow_alpha]

theorem narkiewicz_bound_solution (x : ℕ) (hx : 2 ≤ x) :
    (((Finset.range (x + 1)).filter
      (fun n : ℕ => Nat.digits 3 (2 ^ n) ⊆ [0, 1])).card : ℝ)
        ≤ (162 : ℝ) / 100 * (x : ℝ) ^ (Real.log 2 / Real.log 3) := by
  classical
  let P : ℕ → Prop := fun k => x + 1 ≤ 2 * 3 ^ (k - 1)
  have hex : ∃ k, P k := by
    refine ⟨x + 1, ?_⟩
    simp only [P, Nat.add_sub_cancel]
    have hx2 : x + 1 ≤ 2 ^ x := by
      have := Nat.lt_two_pow_self (n := x)
      omega
    have h23 : 2 ^ x ≤ 3 ^ x := Nat.pow_le_pow_left (by norm_num) x
    have h3 : 0 < 3 ^ x := pow_pos (by norm_num) x
    omega
  let k := Nat.find hex
  have hkP : P k := Nat.find_spec hex
  have hkpos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hkP
    simp only [P, Nat.zero_sub, pow_zero, mul_one] at hkP
    omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    rw [hk1] at hkP
    simp only [P, Nat.reduceSub, pow_zero, mul_one] at hkP
    omega
  have hkmin : ¬ P (k - 1) := Nat.find_min hex (by omega)
  have hxlow : 2 * 3 ^ (k - 2) < x + 1 := by
    have h := hkmin
    simp only [P] at h
    have hsub : (k - 1) - 1 = k - 2 := by omega
    rw [hsub] at h
    omega
  have hxhi : x < 2 * 3 ^ (k - 1) := by
    have h := hkP
    simp only [P] at h
    omega
  let T : Finset ℕ := (Finset.range (x + 1)).filter (fun n => Good n)
  have hTcard : T.card ≤ 2 ^ (k - 1) := by
    have hsub : T.image (fun n : ℕ => (2 ^ n) % 3 ^ k) ⊆ A k := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨n, hn, rfl⟩ := hr
      exact good_residue_mem_A k n hkpos (Finset.mem_filter.mp hn).2
    have hinj : Set.InjOn (fun n : ℕ => (2 ^ n) % 3 ^ k) (↑T : Set ℕ) := by
      intro n hn m hm heq
      have hn_range : n ∈ Finset.range (x + 1) := (Finset.mem_filter.mp hn).1
      have hm_range : m ∈ Finset.range (x + 1) := (Finset.mem_filter.mp hm).1
      exact residue_injOn hkpos hxhi (by simpa using hn_range) (by simpa using hm_range) heq
    calc T.card = (T.image (fun n : ℕ => (2 ^ n) % 3 ^ k)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (A k).card := Finset.card_le_card hsub
      _ ≤ 2 ^ (k - 1) := card_A_le k hkpos
  have hTcardR : (T.card : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hTcard
  have hmain : (T.card : ℝ) ≤
      (162 : ℝ) / 100 * (x : ℝ) ^ (Real.log 2 / Real.log 3) := by
    have hxlow' : (2 * 3 ^ (k - 2) : ℕ) ≤ x := by omega
    have hxlowR : ((2 * 3 ^ (k - 2) : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxlow'
    have hαpos : (0 : ℝ) ≤ Real.log 2 / Real.log 3 := by positivity
    have hpow_le : (((2 * 3 ^ (k - 2) : ℕ) : ℝ) ^ (Real.log 2 / Real.log 3)) ≤
        (x : ℝ) ^ (Real.log 2 / Real.log 3) :=
      Real.rpow_le_rpow (by positivity) hxlowR hαpos
    have hbase : (((2 * 3 ^ (k - 2) : ℕ) : ℝ) ^ (Real.log 2 / Real.log 3)) =
        (2 : ℝ) ^ (Real.log 2 / Real.log 3) * (2 : ℝ) ^ (k - 2) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      exact three_pow_mul_alpha (k - 2)
    have htwoα : (4 : ℝ) / 3 ≤ (2 : ℝ) ^ (Real.log 2 / Real.log 3) :=
      four_thirds_le_two_rpow_alpha
    have h2le : (2 : ℝ) ≤ (162 : ℝ) / 100 * (2 : ℝ) ^ (Real.log 2 / Real.log 3) := by
      nlinarith
    have hz : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by positivity
    calc (T.card : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := hTcardR
      _ = 2 * (2 : ℝ) ^ (k - 2) := by
          rw [Nat.cast_pow]
          rw [show k - 1 = (k - 2) + 1 by omega]
          rw [pow_succ]
          ring
      _ ≤ ((162 : ℝ) / 100 * (2 : ℝ) ^ (Real.log 2 / Real.log 3)) * (2 : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right h2le hz
      _ = (162 : ℝ) / 100 * (((2 * 3 ^ (k - 2) : ℕ) : ℝ) ^ (Real.log 2 / Real.log 3)) := by
          rw [hbase]
          ring
      _ ≤ (162 : ℝ) / 100 * (x : ℝ) ^ (Real.log 2 / Real.log 3) := by
          exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  simpa [T, Good] using hmain
end Erdos406Narkiewicz

open Erdos406Narkiewicz

theorem solution (x : ℕ) (hx : 2 ≤ x) :
    (((Finset.range (x + 1)).filter
      (fun n : ℕ => Nat.digits 3 (2 ^ n) ⊆ [0, 1])).card : ℝ)
        ≤ (162 : ℝ) / 100 * (x : ℝ) ^ (Real.log 2 / Real.log 3) := by
  exact narkiewicz_bound_solution x hx
