-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.pos_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:02:24.38312+00:00
-- url     : https://prove2.me/submissions/4b936f2a-fe65-4a17-a242-67bdba85f69b

import Definitions.hex_58.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementG
import Definitions.hex_9a.hex_58.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementF
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_ee.hex_27.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalM
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Theorems.hex_1b.hex_06.Thm_Formalism_InvariantFactorPaths_L4_lg_nonneg
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_TM_lg_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {N : ℕ}
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (LL : Letters N) (T : TieData) (hadm : T.Admissible LL) (p a r : ℕ) (i : Fin T.t) :
    (((T.pos i : ℕ) + 3) * r ^ 2 : ℝ) * lgV2 p a r ≤ ((N + 2) * r ^ 2 : ℝ) * lgV2 p a r := by
  obtain ⟨hlt, -⟩ := hadm.2.1 i
  have hpos : ((T.pos i : ℝ) + 3) ≤ ((N : ℝ) + 2) := by
    have : T.pos i + 3 ≤ N + 2 := by omega
    exact_mod_cast this
  have hl := lg_nonneg p a r
  have key := mul_le_mul_of_nonneg_right hpos hl
  calc (((T.pos i : ℕ) + 3) * r ^ 2 : ℝ) * lgV2 p a r = ((T.pos i : ℝ) + 3) * ((r : ℝ) ^ 2 * lgV2 p a r) := by ring
    _ ≤ ((N : ℝ) + 2) * ((r : ℝ) ^ 2 * lgV2 p a r) := key
    _ = ((N + 2) * r ^ 2 : ℝ) * lgV2 p a r := by ring
end Formalism.InvariantFactorPaths.L4
