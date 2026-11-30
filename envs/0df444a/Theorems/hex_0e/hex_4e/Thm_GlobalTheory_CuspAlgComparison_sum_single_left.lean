-- Prove2me | Theorems.hex_0e.hex_4e.Thm_GlobalTheory_CuspAlgComparison_sum_single_left
-- name    : GlobalTheory.CuspAlgComparison.sum_single_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:59.163521+00:00
-- url     : https://prove2.me/theorems/0e4e1c37-afb7-5afe-9f8c-9a2e44e58207
-- title:
--   Cusp Alg Comparison: sum single left
-- statement:
--   The Cusp Alg Comparison construction uses the sum single left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HermPartIsHermitian.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HermPartIsHermitian.lean#L56-L59

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermPartIsHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspAlgComparison
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open Matrix hiding vec
open scoped ComplexOrder
variable {R : Ranks} {H : Host R} {n : ℕ}
open Classical

theorem GlobalTheory.CuspAlgComparison.sum_single_left (b : Pl R → Matrix (Fin n) (Fin n) ℂ) (τ : Pl R) (z : Fin n → ℂ) (v : XR R n) :
    ∑ τ', 2 * (star ((Pi.single τ z : XR R n) τ') ⬝ᵥ b τ' *ᵥ v τ').re = 2 * (star z ⬝ᵥ b τ *ᵥ v τ).re := by sorry
