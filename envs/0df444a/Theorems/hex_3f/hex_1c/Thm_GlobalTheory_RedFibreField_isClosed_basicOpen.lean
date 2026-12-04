-- Prove2me | Theorems.hex_3f.hex_1c.Thm_GlobalTheory_RedFibreField_isClosed_basicOpen
-- name    : GlobalTheory.RedFibreField.isClosed_basicOpen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:19.464511+00:00
-- url     : https://prove2.me/theorems/3f1ca841-e674-56d5-9e5c-1fe7bfc5bda5
-- title:
--   Red Fibre Field: is Closed basic Open
-- statement:
--   The Red Fibre Field construction uses the is Closed basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L28-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L28-L52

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

theorem GlobalTheory.RedFibreField.isClosed_basicOpen {Y : Scheme.{0}} {K : Type} [Field K] (p : Y ⟶ Spec (.of K))
    [UniversallyClosed p] (a : Γ(Y, ⊤)) : IsClosed (Y.basicOpen a : Set Y) := by sorry
