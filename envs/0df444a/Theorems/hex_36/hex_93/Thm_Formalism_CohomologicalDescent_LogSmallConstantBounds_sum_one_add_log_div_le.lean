-- Prove2me | Theorems.hex_36.hex_93.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_sum_one_add_log_div_le
-- name    : Formalism.CohomologicalDescent.LogSmallConstantBounds.sum_one_add_log_div_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:45:03.373952+00:00
-- url     : https://prove2.me/theorems/3693523b-c9cb-4cda-b43c-e87c8321a12a
-- title:
--   Log Small Constant Bounds: sum one add log div le
-- statement:
--   The Log Small Constant Bounds construction uses the sum one add log div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ParameterBounds.lean#L933-L942
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ParameterBounds.lean#L933-L942

import Definitions.hex_97.hex_1c.Def_Formalism_PieriBlockIdeals_MertensReciprocalElementary
import Definitions.hex_d4.hex_49.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SharperSizeNeedsMleKFalse
import Definitions.hex_69.hex_7a.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LocalComponentGL
import Definitions.hex_e6.hex_5d.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LogarithmEquivalence
import Definitions.hex_23.hex_36.Def_Formalism_RankGapBounds_RankGapProofs_CardLargePrimeFactorsLeOneHolds
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds
open Classical

theorem Formalism.CohomologicalDescent.LogSmallConstantBounds.sum_one_add_log_div_le {P : Par} {R : Finset ℕ}
    (hR : ∀ l ∈ R, l.Prime ∧ P.lJ < (l : ℝ) ∧ (l : ℝ) ≤ P.h) (B : ℝ) (hB : 0 ≤ B)
    (hBl : ∀ l ∈ R, Real.log (P.h / (l : ℝ)) ≤ B) :
    ∑ l ∈ R, (1 + max 0 (Real.log (P.h / (l : ℝ)))) * (Real.log (l : ℝ) / (l : ℝ)) ≤
      (1 + B) * ∑ l ∈ R, Real.log (l : ℝ) / (l : ℝ) := by sorry
