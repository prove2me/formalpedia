-- Prove2me | solution 1 for GlobalTheory.T.mass_ratio_rank_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:33.282897+00:00
-- url     : https://prove2.me/submissions/7633dbd0-28c2-4385-be7f-43fcff9b5c1f

import Mathlib
import Definitions.hex_e9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioRankFactor
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioRankFactorStatement
import Theorems.hex_2e.hex_df.Thm_GlobalTheory_FlagMeas_mass_ratio_mul_unitary_volume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (M : ℕ), 1 ≤ M → Formalism.HermitianLatticesTheory.massRatioRightSide E M * volU M ^ Formalism.HermitianLatticesTheory.fDeg E = rankFac E M * volU (M - 1) ^ Formalism.HermitianLatticesTheory.fDeg E := by
  first | exact @GlobalTheory.FlagMeas.mass_ratio_mul_unitary_volume | exact GlobalTheory.FlagMeas.mass_ratio_mul_unitary_volume | (intros; apply GlobalTheory.FlagMeas.mass_ratio_mul_unitary_volume <;> assumption)
end _root_.GlobalTheory.T
