-- Prove2me | Theorems.hex_2f.hex_d6.Thm_GroundTheory_Automorphic_GodementJacquet_cosetFamily_mem
-- name    : GroundTheory.Automorphic.GodementJacquet.cosetFamily_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:56.690217+00:00
-- url     : https://prove2.me/theorems/2fd60d09-cf8f-5a8d-8a37-3b8c83646be9
-- title:
--   Godement Jacquet: coset Family mem
-- statement:
--   The Godement Jacquet construction uses the coset Family mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L21-L23

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.cosetFamily_mem (p : ℤ × (Fin n × Fin n → F)) (ij : Fin n × Fin n) :
    cosetFamily p ij ∈ LocalField.schwartzBruhat F := by sorry
