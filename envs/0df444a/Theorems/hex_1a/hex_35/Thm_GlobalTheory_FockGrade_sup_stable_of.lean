-- Prove2me | Theorems.hex_1a.hex_35.Thm_GlobalTheory_FockGrade_sup_stable_of
-- name    : GlobalTheory.FockGrade.sup_stable_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:29:01.431083+00:00
-- url     : https://prove2.me/theorems/1a353c6a-c1c0-5be4-9d40-751667603b6f
-- title:
--   Fock Grade: sup stable of
-- statement:
--   The Fock Grade construction uses the sup stable of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LowestWeightGeneratedFiltration.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LowestWeightGeneratedFiltration.lean#L77-L81

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowestWeightGeneratedFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockGrade
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FockGrade.sup_stable_of {act : Mat p q →ₗ[ℂ] Module.End ℂ V} {W : Submodule ℂ V} {f : Module.End ℂ V}
    (hf : ∀ m, ∀ y ∈ layer act W m, f y ∈ ⨆ m, layer act W m) :
    ∀ y ∈ ⨆ m, layer act W m, f y ∈ ⨆ m, layer act W m := by sorry
