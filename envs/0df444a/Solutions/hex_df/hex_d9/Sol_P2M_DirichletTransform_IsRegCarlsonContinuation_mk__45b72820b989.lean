-- Prove2me | solution 1 for P2M_DirichletTransform_IsRegCarlsonContinuation_mk__45b72820b989
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:39.246677+00:00
-- url     : https://prove2.me/submissions/49dfc8a5-3033-4a6d-a5a1-d6c8f156b1b5

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonContinuation
theorem _root_.solution {f : ℂ → ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hEq : Set.EqOn G (fun b ↦ regCarlsonDirichletAverage b z f) mvBetaConvergent) :
    IsRegCarlsonContinuation f z G :=
  ⟨hG, hEq⟩
end IsRegCarlsonContinuation
end DirichletTransform
