-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:54:27.468937+00:00
-- url     : https://prove2.me/submissions/4531f650-9e1c-444b-a136-83c17ce7347e

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_63.hex_6d.Thm_Kyprianou_Ch08_StageB_finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (w : Ω)
    (hCad : ∀ j : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component j t w)) :
    let Y := shifted C.total x
    let τ := tauMinus Y 0 w
    let L := fun t => Function.leftLim (fun u => Y u w) t
    let Z := fun t => C.component i t w - Function.leftLim (fun u => C.component i u w) t
    Measurable L → Measurable Z →
    (∀ (t : ℝ≥0), 0 < t → Z t ≠ 0 → ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun u => C.component j u w) t = 0) →
    (∀ (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ → Z t ≠ 0 → L t + Z t ≠ 0) →
    let N := (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t ≠ 0}).map (fun t => (t,Z t))
    N {p : ℝ≥0 × ℝ | (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1+p.2<0 ∧ (L p.1,L p.1+p.2) ∈ A} =
      if ComponentClaimPrePost n C i x A w then 1 else 0 := by
  classical
  intro Y τ L Z hL hZ hDisj hZero N
  let K := fun m : ℕ => {p : ℝ≥0 × ℝ | p.1 ≤ (m : ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧
      L p.1+p.2<0 ∧ (L p.1,L p.1+p.2) ∈ A}
  have hM : Monotone K := by
    intro a b hab p hp
    exact ⟨hp.1.trans (Nat.cast_le.mpr hab), hp.2⟩
  have hU : (⋃ m, K m) =
      {p : ℝ≥0 × ℝ | (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1+p.2<0 ∧ (L p.1,L p.1+p.2) ∈ A} := by
    ext p
    constructor
    · intro hp
      obtain ⟨m,hm⟩ := mem_iUnion.mp hp
      exact hm.2
    · intro hp
      obtain ⟨m,hm⟩ := exists_nat_ge p.1
      exact mem_iUnion.mpr ⟨m,hm,hp⟩
  rw [← hU,hM.directed_le.measure_iUnion]
  have hH (m : ℕ) : N (K m) =
      if ComponentClaimPrePost n C i x A w ∧ τ ≤ ((m : ℝ≥0) : WithTop ℝ≥0) then 1 else 0 :=
    finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1 n C i x A hA w m hCad hL hZ hDisj hZero
  simp_rw [hH]
  split_ifs with h
  · apply le_antisymm (iSup_le fun m => by split_ifs <;> simp)
    obtain ⟨t,v,v',u,ht,_⟩ := h.1
    obtain ⟨m,hm⟩ := exists_nat_ge t
    have ht' : (t : WithTop ℝ≥0) = τ := ht
    have hτm : τ ≤ ((m : ℝ≥0) : WithTop ℝ≥0) := ht'.symm.le.trans (WithTop.coe_le_coe.mpr hm)
    exact le_iSup_of_le m (by rw [if_pos ⟨h,hτm⟩])
  · simp [h]
