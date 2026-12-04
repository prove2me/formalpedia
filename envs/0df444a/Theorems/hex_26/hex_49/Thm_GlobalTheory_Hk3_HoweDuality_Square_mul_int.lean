-- Prove2me | Theorems.hex_26.hex_49.Thm_GlobalTheory_Hk3_HoweDuality_Square_mul_int
-- name    : GlobalTheory.Hk3.HoweDuality.Square.mul_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:45.404173+00:00
-- url     : https://prove2.me/theorems/26494415-f61c-54a0-b24e-7e196feba1b4
-- title:
--   Square: mul int
-- statement:
--   The Square construction uses the mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralGramOfPhaseConditions.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralGramOfPhaseConditions.lean#L16-L20

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_02.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrixStatement
import Definitions.hex_01.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompleteSquareDiagonalNegPowUniformizerStatement
import Definitions.hex_b0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhaseConditionSubIntegralMatrixStatement
import Definitions.hex_e1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhaseConditionIntegralBasisChangeStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralGramOfPhaseConditions
import Theorems.hex_07.hex_3e.Thm_GlobalTheory_Hk3_ShiftPhase_mul_int
import Theorems.hex_8d.hex_f3.Thm_GlobalTheory_Hk3_Smith_mul_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweDuality GlobalTheory.Hk3.HoweDuality.Square
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.HoweDuality.Square.mul_int {a b c : ℕ} {A : Matrix (Fin a) (Fin b) L} {B : Matrix (Fin b) (Fin c) L}
    (hA : ∀ i j, A i j ∈ Formalism.UG.intL L) (hB : ∀ i j, B i j ∈ Formalism.UG.intL L) (i : Fin a) (j : Fin c) :
    (A * B) i j ∈ Formalism.UG.intL L := by sorry
