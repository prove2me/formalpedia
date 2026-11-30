-- Prove2me | Theorems.hex_15.hex_55.Thm_GlobalTheory_MomOne_OrthFrame_rankOne_base_weight_eq_cmTheta
-- name    : GlobalTheory.MomOne.OrthFrame.rankOne_base_weight_eq_cmTheta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:04.53982+00:00
-- url     : https://prove2.me/theorems/15554a6f-3fc7-43d8-aa4e-897a0b53ff9b
-- title:
--   Orth Frame: rank One base weight eq cm Theta
-- statement:
--   The Orth Frame construction uses the rank One base weight eq cm Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodular.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodular.lean#L31-L31

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OrthFrame
variable {g : ℕ}

theorem GlobalTheory.MomOne.OrthFrame.rankOne_base_weight_eq_cmTheta (d : ℕ) : w0 d = wK d := by sorry
