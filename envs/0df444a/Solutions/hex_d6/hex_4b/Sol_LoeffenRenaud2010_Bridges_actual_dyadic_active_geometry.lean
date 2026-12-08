-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_dyadic_active_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:22:24.184368+00:00
-- url     : https://prove2.me/submissions/a9082ad0-849d-4c5b-8e37-2341389a185e

import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x B : ℝ) (hD : IsAdmissible X x D) (T : ℝ≥0) (hT : 0 < T)
    (s : Ω → ℝ≥0) (hStop : IsStoppingTime 𝓕 (fun w => (s w : WithTop ℝ≥0)))
    (hs : ∀ w, s w ≤ T) (hR : ∀ w, (s w : ℝ≥0∞) ≤ ruinTime X x D w)
    (hB : ∀ w t, t < s w → x+X.X t w ≤ B) (n : ℕ) :
    let N := 2^n
    let u := fun i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
    let m := fun w => Nat.ceil (((s w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    Monotone u ∧ u 0 = 0 ∧ u N = T ∧
    (∀ i, u (i+1)-u i = T/(2:ℝ≥0)^n) ∧
    (∀ w, m w ≤ N) ∧
    (∀ i w, i < m w ↔ u i < s w) ∧
    (∀ i, MeasurableSet[𝓕 (u i)] {w | i < m w}) ∧
    (∀ w, 0 ≤ x-rightLimit D 0 w) ∧
    (∀ w i, i < m w → 0 ≤ x+X.X (u i) w-rightLimit D (u i) w) ∧
    (∀ w i, i+1 < m w → x+X.X (u (i+1)) w-rightLimit D (u i) w ≤ B) ∧
    (∀ w i, i < m w → x+X.X (u i) w-rightLimit D (u i) w ≤ B) ∧
    (∀ w, Monotone (fun i => rightLimit D (u i) w)) := by
  let N := 2^n
  let u := fun i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
  let m := fun w => Nat.ceil (((s w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
  have h2 : (0:ℝ≥0) < (2:ℝ≥0)^n := by positivity
  have ht : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  have h₂ : (0:ℝ) < (2:ℝ)^n := by positivity
  have huu : Monotone u := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) h2.le) zero_le
  have hz : u 0 = 0 := by simp [u]
  have hEnd : u N = T := by simp [u,N,div_self h2.ne']
  have huDiff (i : ℕ) : u (i+1)-u i=T/(2:ℝ≥0)^n := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (huu (Nat.le_succ i))]
    dsimp [u]
    push_cast
    ring
  have hm (w : Ω) : m w ≤ N := by
    apply Nat.ceil_le.mpr
    simp only [N,Nat.cast_pow,Nat.cast_ofNat,NNReal.coe_div]
    have h : (s w:ℝ) ≤ (T:ℝ) := by exact_mod_cast hs w
    have H : (s w:ℝ)/(T:ℝ) ≤ 1 := (div_le_one ht).mpr h
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H h₂.le
  have hEquiv (i : ℕ) (w : Ω) : i < m w ↔ u i < s w := by
    dsimp [m]
    rw [Nat.lt_ceil,← NNReal.coe_lt_coe]
    change (i:ℝ) < (s w:ℝ)/(T:ℝ)*(2:ℝ)^n ↔
      (i:ℝ)/(2:ℝ)^n*(T:ℝ) < (s w:ℝ)
    rw [← div_lt_iff₀ h₂, lt_div_iff₀ ht]
  have hmMeas (i : ℕ) : MeasurableSet[𝓕 (u i)] {w | i < m w} := by
    convert hStop.measurableSet_gt (u i) using 1
    ext w
    simpa only [mem_setOf_eq,WithTop.coe_lt_coe] using hEquiv i w
  have hDv (w : Ω) (r : ℝ≥0) : 0 ≤ rightLimit D r w := by
    have H := hD.1.2.1 w (show (0:ℝ≥0) ≤ r from zero_le)
    change D 0 w ≤ D r w at H
    rw [hD.1.1 w] at H
    exact H.trans (dividendStrategy_le_rightLimit D hD.1 w r)
  have hA0 (w : Ω) : 0 ≤ x-rightLimit D 0 w := by
    have H := hD.2 w 0 (Or.inl rfl)
    rw [riskProcess,hD.1.1 w,X.X_zero,add_zero,sub_zero,sub_zero] at H
    linarith
  have hPost (w : Ω) (i : ℕ) (hi : i < m w) :
      0 ≤ x+X.X (u i) w-rightLimit D (u i) w := by
    have H := hD.2 w (u i) (Or.inr ((ENNReal.coe_lt_coe.mpr ((hEquiv i w).mp hi)).trans_le (hR w)))
    change rightLimit D (u i) w-D (u i) w ≤ x+X.X (u i) w-D (u i) w at H
    linarith
  have hMono (w : Ω) : Monotone (fun i => rightLimit D (u i) w) := by
    intro i j hij
    unfold rightLimit
    have hne (r : ℝ≥0) : Nonempty (Ioi r) := ⟨⟨r+1,show r+1 ∈ Ioi r from lt_add_of_pos_right r zero_lt_one⟩⟩
    have hb (r : ℝ≥0) : BddBelow (range (fun v : Ioi r => D v w)) := by
      exact ⟨D r w,by rintro _ ⟨v,rfl⟩; exact hD.1.2.1 w v.2.le⟩
    letI : Nonempty (Ioi (u j)) := hne _
    apply le_ciInf
    intro v
    exact ciInf_le (hb _) ⟨v,lt_of_le_of_lt (huu hij) v.2⟩
  refine ⟨huu,hz,hEnd,huDiff,hm,hEquiv,hmMeas,hA0,hPost,?_ ,?_ ,hMono⟩
  · intro w i hi
    linarith [hB w (u (i+1)) ((hEquiv (i+1) w).mp hi),hDv w (u i)]
  · intro w i hi
    linarith [hB w (u i) ((hEquiv i w).mp hi),hDv w (u i)]
