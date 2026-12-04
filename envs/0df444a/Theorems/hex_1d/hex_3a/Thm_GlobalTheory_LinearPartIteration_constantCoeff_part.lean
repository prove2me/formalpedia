-- Prove2me | Theorems.hex_1d.hex_3a.Thm_GlobalTheory_LinearPartIteration_constantCoeff_part
-- name    : GlobalTheory.LinearPartIteration.constantCoeff_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:33:59.916557+00:00
-- url     : https://prove2.me/theorems/1d3ad4a3-6fcb-5c47-81ca-fe7785542cc4
-- title:
--   Linear Part Iteration: constant Coeff part
-- statement:
--   The Linear Part Iteration construction uses the constant Coeff part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IterateLinearPart.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IterateLinearPart.lean#L23-L26

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_bf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMulStatement
import Definitions.hex_38.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterateLinearPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open GlobalTheory GlobalTheory.LinearPartIteration
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.LinearPartIteration.constantCoeff_part (F : MvPowerSeries (Fin d) R) (j : Fin d) :
    constantCoeff (part F j) = coeff (Finsupp.single j 1) F := by sorry
