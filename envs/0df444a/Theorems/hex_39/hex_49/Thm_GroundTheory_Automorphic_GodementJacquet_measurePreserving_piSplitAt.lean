-- Prove2me | Theorems.hex_39.hex_49.Thm_GroundTheory_Automorphic_GodementJacquet_measurePreserving_piSplitAt
-- name    : GroundTheory.Automorphic.GodementJacquet.measurePreserving_piSplitAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:01.47339+00:00
-- url     : https://prove2.me/theorems/3949c78e-40b4-58a1-aaa4-e5fcfd4654c5
-- title:
--   Godement Jacquet: measure Preserving pi Split At
-- statement:
--   The Godement Jacquet construction uses the measure Preserving pi Split At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L239-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L239-L252

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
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
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (H : Type*) [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (a : ι)
variable [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.GodementJacquet.measurePreserving_piSplitAt (μ : ∀ i, Measure (GL (Fin (d i)) F))
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (Equiv.piSplitAt a fun i => GL (Fin (d i)) F) (Measure.pi μ)
      ((μ a).prod (Measure.pi fun j : {i // i ≠ a} => μ j)) := by sorry
