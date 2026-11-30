-- Prove2me | Theorems.hex_1e.hex_0e.Thm_GroundTheory_Automorphic_GodementJacquet_hom_cartan
-- name    : GroundTheory.Automorphic.GodementJacquet.hom_cartan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:20:16.505162+00:00
-- url     : https://prove2.me/theorems/1e0ef0c9-ab93-46ec-bffe-2bc65d0ef568
-- title:
--   Godement Jacquet: hom cartan
-- statement:
--   The Godement Jacquet construction uses the hom cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L240-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L240-L244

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
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.hom_cartan (f : levi F n β →* ℝ≥0)
    (hf : ∀ k : levi F n β, (k : GL (Fin n) F) ∈ integralGL F n → f k = 1) {k₁ k₂ : levi F n β}
    (h₁ : (k₁ : GL (Fin n) F) ∈ integralGL F n) (h₂ : (k₂ : GL (Fin n) F) ∈ integralGL F n)
    (d : levi F n β) : f (k₁ * d * k₂) = f d := by sorry
