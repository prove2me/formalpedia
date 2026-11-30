-- Prove2me | Theorems.hex_17.hex_df.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_box_product_eq_mean
-- name    : Formalism.MainNotions.AuxBlock8.Pf.sum_box_product_eq_mean
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:45:57.716736+00:00
-- url     : https://prove2.me/theorems/17dff258-d98c-594f-954e-f1ba7046c07b
-- title:
--   Pf: sum box product eq mean
-- statement:
--   The Pf construction uses the sum box product eq mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L295-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L295-L317

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.sum_box_product_eq_mean (K : Consts) (Cm : ℝ) (N : NumMean D L K Cm) (p : ℕ) (t0 : HH D)
    (F : (Fin (addOrderOf (hP D p)) → ℤ) → (Fin (addOrderOf (hP D p)) → ℤ) → ℝ) :
    ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), F (wPos D p t0 a) (wPos D p t0 b) =
      ((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) *
        meanLoc D K L.sc _ (topsPos D p t0) F := by sorry
