-- Prove2me | Theorems.hex_0b.hex_20.Thm_GlobalTheory_T_cuspFormRapidKernelSmoothSpan_smooth_cuspidal_bounded
-- name    : GlobalTheory.T.cuspFormRapidKernelSmoothSpan_smooth_cuspidal_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:03.527126+00:00
-- url     : https://prove2.me/theorems/0b203927-34d7-5681-969e-3d11d6df263c
-- title:
--   T: cusp Form Rapid Kernel Smooth Span smooth cuspidal bounded
-- statement:
--   The T construction uses the cusp Form Rapid Kernel Smooth Span smooth cuspidal bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormRapidKernelSmoothSpanSmoothCuspidalBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormRapidKernelSmoothSpanSmoothCuspidalBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_82.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspFormRapidKernelSmoothSpan_smooth_cuspidal_bounded : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), GlobalTheory.Published.CuspFormsBoundedGL → ∀ (π : CuspSub E a), π.IsUnitary → ∀ F ∈ GlobalTheory.JSW.mspanR π, ∃ φ : Sm E a, φ.1 = F ∧ (∀ l : List (Lie E a), (GlobalTheory.GLFin.word l φ).1 ∈ GlobalTheory.JSW.mspanR π) ∧ IsCuspidal F ∧ ∃ C : ℝ, ∀ g, ‖F g‖ ≤ C := by sorry
