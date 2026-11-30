-- Prove2me | Theorems.hex_2f.hex_11.Thm_GlobalTheory_MomOne_SmallTors_norm_q_pow
-- name    : GlobalTheory.MomOne.SmallTors.norm_q_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:10.434937+00:00
-- url     : https://prove2.me/theorems/2f112891-9eb0-5833-beab-b211f7aa649e
-- title:
--   Small Tors: norm q pow
-- statement:
--   The Small Tors construction uses the norm q pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallTorsionKilledByPrimePowers.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallTorsionKilledByPrimePowers.lean#L29-L31

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowers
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTors
variable {q : ℕ} [hq : Fact q.Prime]

theorem GlobalTheory.MomOne.SmallTors.norm_q_pow (n : ℕ) : ‖((q : ℂ_[q])) ^ n‖ = (q : ℝ) ^ (-(n : ℤ)) := by sorry
