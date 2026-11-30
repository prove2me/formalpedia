-- Prove2me | Theorems.hex_10.hex_fa.Thm_GroundTheory_Automorphic_GodementJacquet_blockBForm_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.blockBForm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:41.092623+00:00
-- url     : https://prove2.me/theorems/10fa3aac-0e72-5c79-8bcc-3678ab71c061
-- title:
--   Godement Jacquet: block BForm apply
-- statement:
--   The Godement Jacquet construction uses the block BForm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L304-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L304-L308

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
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
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F] [NeZero m]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}

theorem GroundTheory.Automorphic.GodementJacquet.blockBForm_apply (μ : Measure (GL (Fin m) F)) (Ψ : Matrix (Fin m) (Fin m) F → ℂ) (s : ℂ)
    (hint : ∀ w : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ), Integrable (fun g : GL (Fin m) F =>
      Ψ (g : Matrix (Fin m) (Fin m) F) * detPow g ((m : ℂ) - s) * ℓ (σ (g⁻¹, 1) w)) μ)
    (w : W) (l : smoothVectors (Representation.dual σ)) :
    blockBForm μ σ Ψ s hint w l = blockB μ σ Ψ w (l : Module.Dual ℂ W) s := by sorry
