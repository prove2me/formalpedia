-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation_pathSupSplit
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-05T20:26:25.149483+00:00
-- url     : https://prove2.me/submissions/875c911c-3b1a-4c62-ba85-0bbcfb5475a0

import Mathlib
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace FP2Cx

open Kyprianou.Ch09

/-- The counterexample path, on the one-point space: X t = t + 5. -/
def Xc : ℝ≥0 → PUnit.{1} → ℝ := fun t _ => (t : ℝ) + 5

/-- The path f t = t + 5 is cadlag (it is continuous). -/
theorem hcad : LevyFoundations.isCadlag (fun t => Xc t PUnit.unit) := by
  show LevyFoundations.isCadlag (fun t : ℝ≥0 => (t : ℝ) + 5)
  intro t
  have hcont : Continuous (fun t : ℝ≥0 => (t : ℝ) + 5) :=
    NNReal.continuous_coe.add_const 5
  refine ⟨hcont.continuousWithinAt, (t : ℝ) + 5, ?_⟩
  exact (hcont.tendsto t).mono_left nhdsWithin_le_nhds

/-- firstWeakAbove of f at level 0 is ↑0: every s is a hit, and ↑0 is in the set. -/
theorem htau : B1.firstWeakAbove Xc 0 PUnit.unit
    = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
  unfold B1.firstWeakAbove
  apply le_antisymm
  · apply sInf_le
    exact ⟨0, by simp [Xc], rfl⟩
  · apply le_sInf
    rintro b ⟨s, -, rfl⟩
    exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ s)

/-- LHS sup is over an unbounded set, hence the junk value 0. -/
theorem hsup1 : sSup ((fun s : ℝ≥0 => (s : ℝ) + 5) '' Set.univ) = 0 := by
  apply Real.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hmem : (fun s : ℝ≥0 => (s : ℝ) + 5)
      ⟨|b| + 6, by positivity⟩ ∈ (fun s : ℝ≥0 => (s : ℝ) + 5) '' Set.univ :=
    ⟨⟨|b| + 6, by positivity⟩, Set.mem_univ _, rfl⟩
  have hle := hb hmem
  have hle2 : |b| + 6 + 5 ≤ b := hle
  have := le_abs_self b
  linarith

/-- Shifted sup is over Ici 0 (as a range), unbounded, hence 0. -/
theorem hsup2 : sSup ((fun u : ℝ≥0 => (u : ℝ)) '' Set.univ) = 0 := by
  apply Real.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hmem : (fun u : ℝ≥0 => (u : ℝ))
      ⟨|b| + 1, by positivity⟩ ∈ (fun u : ℝ≥0 => (u : ℝ)) '' Set.univ :=
    ⟨⟨|b| + 1, by positivity⟩, Set.mem_univ _, rfl⟩
  have hle := hb hmem
  have hle2 : |b| + 1 ≤ b := hle
  have := le_abs_self b
  linarith

end FP2Cx

open Kyprianou.Ch09

/-- The FP2 statement, as published, is FALSE: instantiate at the path t ↦ t+5,
    a = 0, τr = 0, T = ⊤. Hypotheses hold; the conclusion reads 0 = 5. -/
theorem solution : ¬ (∀ {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω)
    (T : WithTop ℝ≥0) (τr : ℝ≥0),
    LevyFoundations.isCadlag (fun t => X t ω) →
    B1.firstWeakAbove X a ω = (τr : WithTop ℝ≥0) →
    (τr : WithTop ℝ≥0) ≤ T →
    B1.pathSupAt X T ω = max (X τr ω)
      (X τr ω + sSup ((fun u : ℝ≥0 => X (τr + u) ω - X τr ω) ''
        {u : ℝ≥0 | ((τr + u : ℝ≥0) : WithTop ℝ≥0) ≤ T}))) := by
  intro h
  specialize h FP2Cx.Xc 0 PUnit.unit ⊤ 0 FP2Cx.hcad FP2Cx.htau le_top
  have hLHS : B1.pathSupAt FP2Cx.Xc ⊤ PUnit.unit = 0 := by
    unfold B1.pathSupAt
    have hset : {s : ℝ≥0 | ((s : WithTop ℝ≥0)) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ :=
      Set.eq_univ_of_forall fun s => by
        show ((s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)); exact le_top
    rw [hset]
    have hfun : (fun s : ℝ≥0 => FP2Cx.Xc s PUnit.unit) = (fun s : ℝ≥0 => (s : ℝ) + 5) := by
      funext s
      simp [FP2Cx.Xc]
    rw [hfun]
    exact FP2Cx.hsup1
  have hRHS : max (FP2Cx.Xc 0 PUnit.unit)
      (FP2Cx.Xc 0 PUnit.unit +
        sSup ((fun u : ℝ≥0 => FP2Cx.Xc (0 + u) PUnit.unit - FP2Cx.Xc 0 PUnit.unit) ''
          {u : ℝ≥0 | (((0 : ℝ≥0) + u : ℝ≥0) : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)})) = 5 := by
    have hset : {u : ℝ≥0 | (((0 : ℝ≥0) + u : ℝ≥0) : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)}
        = Set.univ := Set.eq_univ_of_forall fun u => by
          show ((((0 : ℝ≥0) + u : ℝ≥0) : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)); exact le_top
    rw [hset]
    have hfun : (fun u : ℝ≥0 => FP2Cx.Xc (0 + u) PUnit.unit - FP2Cx.Xc 0 PUnit.unit)
        = (fun u : ℝ≥0 => (u : ℝ)) := by
      funext u
      simp [FP2Cx.Xc]
    rw [hfun, FP2Cx.hsup2]
    simp [FP2Cx.Xc]
  rw [hLHS, hRHS] at h
  norm_num at h
