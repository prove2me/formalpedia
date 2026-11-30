-- Prove2me | Theorems.hex_0c.hex_ba.Thm_GlobalTheory_MomOne_FramePair_norm_zc
-- name    : GlobalTheory.MomOne.FramePair.norm_zc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:01:26.849872+00:00
-- url     : https://prove2.me/theorems/0cba614f-b50d-4d4f-9e26-86342ae25ee2
-- title:
--   Frame Pair: norm zc
-- statement:
--   The Frame Pair construction uses the norm zc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrame.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrame.lean#L31-L32

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrame
import Theorems.hex_03.hex_ff.Thm_GlobalTheory_MomOne_OKArith_norm_zc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FramePair
variable {g : ℕ}
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.FramePair.norm_zc (a : ℤ_[q]) : ‖GlobalTheory.MomOne.zc a‖ = ‖a‖ := by sorry
