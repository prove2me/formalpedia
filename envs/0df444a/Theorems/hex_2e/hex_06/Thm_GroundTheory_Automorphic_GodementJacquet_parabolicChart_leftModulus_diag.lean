-- Prove2me | Theorems.hex_2e.hex_06.Thm_GroundTheory_Automorphic_GodementJacquet_parabolicChart_leftModulus_diag
-- name    : GroundTheory.Automorphic.GodementJacquet.parabolicChart_leftModulus_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:17:05.620185+00:00
-- url     : https://prove2.me/theorems/2e068bdf-f6a6-5931-aab3-b0c334493539
-- title:
--   Godement Jacquet: parabolic Chart left Modulus diag
-- statement:
--   The Godement Jacquet construction uses the parabolic Chart left Modulus diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L59-L70

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.parabolicChart_leftModulus_diag (μ : Fin n → ℤ) :
    (parabolicChart F n β).leftModulus (leviIncl (leviDiag (F := F) β μ)) =
      ∏ s : ParabolicIndex n β, LocalField.modulus ((uniformizer F : F) ^ μ s.1.1) := by sorry
