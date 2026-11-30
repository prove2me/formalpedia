-- Prove2me | Theorems.hex_35.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_splitSymm_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.splitSymm_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:02.895072+00:00
-- url     : https://prove2.me/theorems/35dd8cfd-263a-5c72-822b-1baf00acaf3b
-- title:
--   Godement Jacquet: split Symm mul
-- statement:
--   The Godement Jacquet construction uses the split Symm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L143-L155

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
variable {d a}

theorem GroundTheory.Automorphic.GodementJacquet.splitSymm_mul (g g' : GL (Fin (d a)) F) (y y' : ∀ i : {i // i ≠ a}, GL (Fin (d i)) F) :
    splitSymm d a (g * g') (y * y') = splitSymm d a g y * splitSymm d a g' y' := by sorry
