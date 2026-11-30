-- Prove2me | Theorems.hex_26.hex_c8.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_abs_weight_sub_near_translation_le
-- name    : Formalism.CohomologicalDescent.ShortWeightBounds.abs_weight_sub_near_translation_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:34:18.15617+00:00
-- url     : https://prove2.me/theorems/26c86685-b87d-4a60-a45a-c36ed98417e1
-- title:
--   Short Weight Bounds: abs weight sub near translation le
-- statement:
--   The Short Weight Bounds construction uses the abs weight sub near translation le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/WeightBounds.lean#L146-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/WeightBounds.lean#L146-L167

import Definitions.hex_51.hex_82.Def_Formalism_PieriBlockIdeals_LatticeInclusionRealSettingAlt
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_59.hex_cd.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DepthNonnegative
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_29.hex_d6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightProdLeadingMinors
import Definitions.hex_52.hex_2e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WorkedExample
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.ShortWeightBounds
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds

theorem Formalism.CohomologicalDescent.ShortWeightBounds.abs_weight_sub_near_translation_le (P : Par) (hP : P.Hyp) {ι : Type} (W : Wts ι) (hW : W.Ok P) (τ : ι) (a : ℕ)
    (h1 : kc P ≤ a) (h2 : a < P.Nr) : |(W.U P τ a : ℝ) - W.c τ + W.e τ| ≤ P.η := by sorry
