-- Prove2me | Theorems.hex_0c.hex_70.Thm_GlobalTheory_KZ_SiegelMem_admissible_act_SL2
-- name    : GlobalTheory.KZ.SiegelMem.admissible_act_SL2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:05.202804+00:00
-- url     : https://prove2.me/theorems/0c70a012-eeea-534d-977b-b069914c83aa
-- title:
--   Siegel Mem: admissible act SL2
-- statement:
--   The Siegel Mem construction uses the admissible act SL2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerAnEqSiegelUnitOnComplex.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerAnEqSiegelUnitOnComplex.lean#L52-L63

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_c2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformationStatement
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVectorStatement
import Definitions.hex_a2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegralStatement
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Theorems.hex_1f.hex_26.Thm_GlobalTheory_Sieg_admissible_act_SL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.KZ GlobalTheory.Sieg
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelMem

theorem GlobalTheory.KZ.SiegelMem.admissible_act_SL2 {c : ℕ} {x : Fin 2 → ℚ} (hx : admitted c x) (γ : SL(2, ℤ)) : admitted c (act x γ) := by sorry
