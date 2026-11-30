-- Prove2me | Theorems.hex_0b.hex_2a.Thm_GlobalTheory_MomTrans_ok_natCast_mul
-- name    : GlobalTheory.MomTrans.ok_natCast_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:08:49.78803+00:00
-- url     : https://prove2.me/theorems/0b2a465f-cbd3-553d-920c-e22b6975e555
-- title:
--   Mom Trans: ok nat Cast mul
-- statement:
--   The Mom Trans construction uses the ok nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslatePrimeToOrderPreservesThetaIntegrality.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslatePrimeToOrderPreservesThetaIntegrality.lean#L17-L19

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegralStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslatePrimeToOrderPreservesThetaIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
noncomputable section
open GlobalTheory GlobalTheory.MomTrans
variable {g : ℕ}

theorem GlobalTheory.MomTrans.ok_natCast_mul {d : ℕ} (n : ℕ) {z : ℂ} (h : z ∈ OK d) : (n : ℂ) * z ∈ OK d := by sorry
