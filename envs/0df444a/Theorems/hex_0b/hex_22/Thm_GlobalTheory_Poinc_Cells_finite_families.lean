-- Prove2me | Theorems.hex_0b.hex_22.Thm_GlobalTheory_Poinc_Cells_finite_families
-- name    : GlobalTheory.Poinc.Cells.finite_families
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:45:20.241077+00:00
-- url     : https://prove2.me/theorems/0b220368-1d2b-51c5-ac15-b6585d5c24cc
-- title:
--   Cells: finite families
-- statement:
--   The Cells construction uses the finite families property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L12-L23

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_14.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothConeStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesSiegelLevelStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Cells

theorem GlobalTheory.Poinc.Cells.finite_families : ∀ (F : Type) (S : Set F), S.Finite →
    {x : Σ m : ℕ, Fin m → F | (∀ j, x.2 j ∈ S) ∧ Function.Injective x.2}.Finite := by sorry
