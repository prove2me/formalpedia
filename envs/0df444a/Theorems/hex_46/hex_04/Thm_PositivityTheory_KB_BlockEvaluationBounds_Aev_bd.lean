-- Prove2me | Theorems.hex_46.hex_04.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_bd
-- name    : PositivityTheory.KB.BlockEvaluationBounds.Aev_bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:06.130073+00:00
-- url     : https://prove2.me/theorems/4604b73f-a371-5a9f-bd70-377ee91609c1
-- title:
--   Block Evaluation Bounds: Aev bd
-- statement:
--   The Block Evaluation Bounds construction uses the Aev bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/AevApply.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/AevApply.lean#L21-L26

import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
import Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockEvaluationBounds.Aev_bd (hE : SEv) (hS : SStokes) (hG : AGood) (hWI : WInv) {m k : ℕ} (x : Pat L (k + 1))
    (z : Chn (Gm L m) (k + 1)) (hz : IsBd z) : Aev m x z = 0 := by sorry
