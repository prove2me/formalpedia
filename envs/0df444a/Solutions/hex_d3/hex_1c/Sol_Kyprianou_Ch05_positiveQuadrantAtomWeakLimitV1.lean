-- Prove2me | solution 1 for Kyprianou.Ch05.positiveQuadrantAtomWeakLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:32:41.716051+00:00
-- url     : https://prove2.me/submissions/892593a2-7d04-40f5-a106-6ad5c7ed05fc

import Theorems.hex_49.hex_43.Thm_Kyprianou_Ch05_piSystemWeakLimitWithAtomV1
import Theorems.hex_a2.hex_e2.Thm_Kyprianou_Ch05_positiveQuadrantRectangleNeighborhoodV1
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Add the origin singleton and empty set to the positive rectangle pi-system. -/
theorem solution
    {I : Type} (l : Filter I) [l.IsCountablyGenerated]
    (M : I → ProbabilityMeasure (Real × Real)) (R : ProbabilityMeasure (Real × Real))
    (hfull : (R : Measure (Real × Real))
      ((Ioi (0 : Real) ×ˢ Ioi (0 : Real)) ∪ {(0,0)})ᶜ = 0)
    (ha : Tendsto (fun i => M i {(0,0)}) l (nhds (R {(0,0)})))
    (hr : ∀ a A b B : Real, 0 < a → a < A → 0 < b → b < B →
      Tendsto (fun i => M i (Ioc a A ×ˢ Ioc b B)) l
        (nhds (R (Ioc a A ×ˢ Ioc b B)))) :
    Tendsto M l (nhds R) := by
  classical
  let D : Set (Real × Real) := Ioi 0 ×ˢ Ioi 0
  let o : Real × Real := (0,0)
  let C : Set (Set Real) := {s | ∃ a ∈ Ioi (0 : Real), ∃ A ∈ Ioi (0 : Real),
    a < A ∧ Ioc a A = s}
  let Q := Set.image2 (· ×ˢ ·) C C
  let S : Set (Set (Real × Real)) := Q ∪ {{o}, ∅}
  have hC : IsPiSystem C := isPiSystem_Ioc_mem _ _
  have hQ : IsPiSystem Q := hC.prod hC
  have hQD : ∀ s ∈ Q, s ⊆ D := by
    rintro _ ⟨_,⟨a,ha,A,_,_,rfl⟩,_,⟨b,hb,B,_,_,rfl⟩,rfl⟩ p hp
    exact ⟨ha.trans hp.1.1,hb.trans hp.2.1⟩
  have hoD : o ∉ D := by simp [o,D]
  have hS : IsPiSystem S := by
    intro s hs t ht hst
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact Or.inl (hQ s hs t ht hst)
    · rcases (show t = {o} ∨ t = ∅ from by simpa using ht) with rfl | rfl
      · obtain ⟨p,hp⟩ := hst
        have hp' : p = o := hp.2
        exact False.elim (hoD (hp' ▸ hQD s hs hp.1))
      · simp at hst
    · rcases (show s = {o} ∨ s = ∅ from by simpa using hs) with rfl | rfl
      · obtain ⟨p,hp⟩ := hst
        have hp' : p = o := hp.1
        exact False.elim (hoD (hp' ▸ hQD t ht hp.2))
      · simp at hst
    · rcases (show s = {o} ∨ s = ∅ from by simpa using hs) with rfl | rfl <;>
        rcases (show t = {o} ∨ t = ∅ from by simpa using ht) with rfl | rfl <;>
        simp [S]
  apply Kyprianou.Ch05.piSystemWeakLimitWithAtomV1 l M R D o hfull S hS
  · intro s hs
    rcases hs with hs | hs
    · obtain ⟨_,⟨a,ha,A,hA,hAA,rfl⟩,_,⟨b,hb,B,hB,hBB,rfl⟩,rfl⟩ := hs
      exact measurableSet_Ioc.prod measurableSet_Ioc
    · rcases (show s = {o} ∨ s = ∅ from by simpa using hs) with rfl | rfl
      · exact measurableSet_singleton _
      · exact MeasurableSet.empty
  · simp [S]
  · simp [S]
  · intro G hG z hz
    obtain ⟨a,A,b,B,ha,hAA,hb,hBB,hn,hs⟩ :=
      Kyprianou.Ch05.positiveQuadrantRectangleNeighborhoodV1 G hG z hz
    refine ⟨Ioc a A ×ˢ Ioc b B,Or.inl ?_,hn,hs⟩
    exact ⟨_,⟨a,ha,A,ha.trans hAA,hAA,rfl⟩,_,⟨b,hb,B,hb.trans hBB,hBB,rfl⟩,rfl⟩
  · intro s hs
    rcases hs with hs | hs
    · obtain ⟨_,⟨a,ha,A,hA,hAA,rfl⟩,_,⟨b,hb,B,hB,hBB,rfl⟩,rfl⟩ := hs
      exact hr a A b B ha hAA hb hBB
    · rcases (show s = {o} ∨ s = ∅ from by simpa using hs) with rfl | rfl
      · exact ha
      · simpa using (tendsto_const_nhds : Tendsto (fun _ : I => (0 : NNReal)) l (nhds 0))
