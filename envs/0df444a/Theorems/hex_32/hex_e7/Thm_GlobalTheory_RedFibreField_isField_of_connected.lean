-- Prove2me | Theorems.hex_32.hex_e7.Thm_GlobalTheory_RedFibreField_isField_of_connected
-- name    : GlobalTheory.RedFibreField.isField_of_connected
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:21.041493+00:00
-- url     : https://prove2.me/theorems/32e716e9-2a1b-5eda-8093-b2f1cb29b568
-- title:
--   Red Fibre Field: is Field of connected
-- statement:
--   The Red Fibre Field construction uses the is Field of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L75-L86

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.RedFibreField
noncomputable section

theorem GlobalTheory.RedFibreField.isField_of_connected {Y : Scheme.{0}} {K : Type} [Field K] (p : Y ⟶ Spec (.of K))
    [UniversallyClosed p] [IsReduced Y] [ConnectedSpace Y] : IsField Γ(Y, ⊤) := by sorry
