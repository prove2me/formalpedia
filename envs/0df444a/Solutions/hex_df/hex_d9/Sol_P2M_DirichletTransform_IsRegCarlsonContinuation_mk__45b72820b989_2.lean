-- Prove2me | solution 2 for P2M_DirichletTransform_IsRegCarlsonContinuation_mk__45b72820b989
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:59:15.53861+00:00
-- url     : https://prove2.me/submissions/6f2fc04c-7980-407b-9a54-0d11ae60e1c5

import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic


set_option autoImplicit true
section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
theorem _root_.solution {f : ℂ → ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hEq : Set.EqOn G (fun b ↦ regCarlsonDirichletAverage b z f) mvBetaConvergent) :
    IsRegCarlsonContinuation f z G  := by
  exact ⟨hG, hEq⟩



