-- Prove2me | Theorems.hex_0f.hex_78.Thm_GlobalTheory_PrinTwo_nU_inv
-- name    : GlobalTheory.PrinTwo.nU_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:37.60926+00:00
-- url     : https://prove2.me/theorems/0f78964b-fc3c-44cc-947b-b2f5a466a6db
-- title:
--   Prin Two: n U inv
-- statement:
--   The Prin Two construction uses the n U inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSeriesCoordinateLocallyConstant.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSeriesCoordinateLocallyConstant.lean#L15-L16

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Topology
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.nU_inv (x : k) : (nU x : GL (Fin (1 + 1)) k)⁻¹ = nU (-x) := by sorry
