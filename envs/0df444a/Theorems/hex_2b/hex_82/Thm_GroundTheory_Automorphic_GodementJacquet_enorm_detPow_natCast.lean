-- Prove2me | Theorems.hex_2b.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_enorm_detPow_natCast
-- name    : GroundTheory.Automorphic.GodementJacquet.enorm_detPow_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:11.775264+00:00
-- url     : https://prove2.me/theorems/2b828a5e-92a6-58db-9d61-490064c1c4f4
-- title:
--   Godement Jacquet: enorm det Pow nat Cast
-- statement:
--   The Godement Jacquet construction uses the enorm det Pow nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L312-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L312-L315

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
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

theorem GroundTheory.Automorphic.GodementJacquet.enorm_detPow_natCast (g : GL (Fin m) F) :
    ‖detPow g (m : ℂ)‖ₑ = ((detModulusPow g : ℝ≥0) : ℝ≥0∞) := by sorry
