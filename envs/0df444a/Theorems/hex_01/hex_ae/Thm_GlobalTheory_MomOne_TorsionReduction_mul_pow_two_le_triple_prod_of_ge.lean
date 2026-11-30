-- Prove2me | Theorems.hex_01.hex_ae.Thm_GlobalTheory_MomOne_TorsionReduction_mul_pow_two_le_triple_prod_of_ge
-- name    : GlobalTheory.MomOne.TorsionReduction.mul_pow_two_le_triple_prod_of_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:28:51.755256+00:00
-- url     : https://prove2.me/theorems/01ae17dc-66ae-5348-b928-b1237b071f1c
-- title:
--   Torsion Reduction: mul pow two le triple prod of ge
-- statement:
--   The Torsion Reduction construction uses the mul pow two le triple prod of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L161-L165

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

theorem GlobalTheory.MomOne.TorsionReduction.mul_pow_two_le_triple_prod_of_ge {a b c M : ℝ} (hM : 1 < M) (ha : M ≤ a) (hb : M ≤ b) (hc : M ≤ c) :
    a * M ^ 2 ≤ a * b * c := by sorry
