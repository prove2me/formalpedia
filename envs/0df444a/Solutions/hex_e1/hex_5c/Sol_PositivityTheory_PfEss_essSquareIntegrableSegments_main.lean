-- Prove2me | solution 1 for PositivityTheory.PfEss.essSquareIntegrableSegments_main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:09:51.677962+00:00
-- url     : https://prove2.me/submissions/8ef37f8f-e209-4d6c-bf6d-16687b634a01

import Mathlib
import Definitions.hex_70.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_Development
import Definitions.hex_08.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_9a.hex_5a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsOfLit
import Theorems.hex_7f.hex_a5.Thm_PositivityTheory_PfEss_essSquareIntegrableSegments_of
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.PfEss
theorem solution (hE : GlobalTheory.Published.LanglandsExhaustionGL)
    (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (hS : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSocleGL k)
    (hL : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSegExists k)
    (hJ : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSegJacquet k) : GlobalTheory.Published.EssSquareIntegrableSegments := by
  exact essSquareIntegrableSegments_of hE PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top hF hS hL hJ
