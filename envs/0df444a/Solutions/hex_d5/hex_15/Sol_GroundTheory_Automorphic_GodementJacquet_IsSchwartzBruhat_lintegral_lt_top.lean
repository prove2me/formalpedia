-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.lintegral_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:53.580131+00:00
-- url     : https://prove2.me/submissions/511043c2-ccb9-4dd4-b0d1-2577a55338b8

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
import Theorems.hex_b2.hex_73.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_integrable_matrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsSchwartzBruhat
theorem _root_.solution {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] :
    ∫⁻ X, ‖Φ X‖ₑ ∂matrixMeasure (n := Fin m) μ₁ < ∞ :=
  (hΦ.integrable_matrix μ₁).2
end IsSchwartzBruhat
end GroundTheory.Automorphic.GodementJacquet
