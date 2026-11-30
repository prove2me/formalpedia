-- Prove2me | Theorems.hex_1f.hex_4a.Thm_P2M_GlobalTheory_MomOne_TorsionReduction_norm_y_sq__0bd1a5db6797
-- name    : P2M_GlobalTheory_MomOne_TorsionReduction_norm_y_sq__0bd1a5db6797
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:10:28.654961+00:00
-- url     : https://prove2.me/theorems/1f4a09f8-0092-4073-abb9-aaae21a87d20
-- title:
--   P2 M Global Theory Mom One Torsion Reduction norm y sq  0bd1a5db6797: P2 M Global Theory Mom One Torsion Reduction norm y sq  0bd1a5db6797
-- statement:
--   The P2 M Global Theory Mom One Torsion Reduction norm y sq  0bd1a5db6797 construction uses the P2 M Global Theory Mom One Torsion Reduction norm y sq  0bd1a5db6797 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L77-L85

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem P2M_GlobalTheory_MomOne_TorsionReduction_norm_y_sq__0bd1a5db6797 {a₁ a₂ a₃ a₄ a₆ x y : K} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1)
    (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1) (hx : 1 < ‖x‖)
    (h : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 := by sorry

alias «GlobalTheory».«MomOne».«TorsionReduction».«norm_y_sq'» := P2M_GlobalTheory_MomOne_TorsionReduction_norm_y_sq__0bd1a5db6797
