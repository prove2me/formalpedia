-- Prove2me | Theorems.hex_2f.hex_a7.Thm_GroundTheory_Automorphic_GodementJacquet_apply_centralPow
-- name    : GroundTheory.Automorphic.GodementJacquet.apply_centralPow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:20:09.071358+00:00
-- url     : https://prove2.me/theorems/2fa77188-05c9-5b99-9930-6c549a6f34d0
-- title:
--   Godement Jacquet: apply central Pow
-- statement:
--   The Godement Jacquet construction uses the apply central Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L250-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L250-L286

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
  {H : Type*} [Group H] {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.GodementJacquet.apply_centralPow (ρ : Representation ℂ ((∀ i, GL (Fin (d i)) F) × H) W) {α : ι → ℂ}
    (hα0 : ∀ i, α i ≠ 0)
    (hα : ∀ i v, ρ (Pi.mulSingle i (centralUnif F (d i)), 1) v = α i • v) (j : ι → ℤ) (v : W) :
    ρ ((fun i => centralUnif F (d i) ^ j i), 1) v = (∏ i, α i ^ j i) • v := by sorry
