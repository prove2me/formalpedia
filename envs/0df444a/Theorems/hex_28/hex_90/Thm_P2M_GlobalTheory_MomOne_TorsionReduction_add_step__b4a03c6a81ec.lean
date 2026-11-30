-- Prove2me | Theorems.hex_28.hex_90.Thm_P2M_GlobalTheory_MomOne_TorsionReduction_add_step__b4a03c6a81ec
-- name    : P2M_GlobalTheory_MomOne_TorsionReduction_add_step__b4a03c6a81ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:44:33.15953+00:00
-- url     : https://prove2.me/theorems/289009e3-602e-434b-b30c-029a0a6b0bb4
-- title:
--   P2 M Global Theory Mom One Torsion Reduction add step  b4a03c6a81ec: P2 M Global Theory Mom One Torsion Reduction add step  b4a03c6a81ec
-- statement:
--   The P2 M Global Theory Mom One Torsion Reduction add step  b4a03c6a81ec construction uses the P2 M Global Theory Mom One Torsion Reduction add step  b4a03c6a81ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L260-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L260-L308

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

theorem P2M_GlobalTheory_MomOne_TorsionReduction_add_step__b4a03c6a81ec [DecidableEq K] {W : Affine K} {M : ℝ} (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1) (hM : 1 < M)
    (P Q : W.Point) (hP : Near M P)
    (hQ : Near M Q) : Near M (P + Q) ∧ ‖param (P + Q) - param P - param Q‖ ≤ M⁻¹ := by sorry

alias «GlobalTheory».«MomOne».«TorsionReduction».«add_step'» := P2M_GlobalTheory_MomOne_TorsionReduction_add_step__b4a03c6a81ec
