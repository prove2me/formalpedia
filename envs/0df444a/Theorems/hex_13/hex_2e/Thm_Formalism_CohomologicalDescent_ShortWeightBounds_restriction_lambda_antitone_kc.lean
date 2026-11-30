-- Prove2me | Theorems.hex_13.hex_2e.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_restriction_lambda_antitone_kc
-- name    : Formalism.CohomologicalDescent.ShortWeightBounds.restriction_lambda_antitone_kc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:27:57.381158+00:00
-- url     : https://prove2.me/theorems/132e7257-c9dd-409d-a629-0b816fde8dd1
-- title:
--   Short Weight Bounds: restriction lambda antitone kc
-- statement:
--   The Short Weight Bounds construction uses the restriction lambda antitone kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/WeightBounds.lean#L408-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/WeightBounds.lean#L408-L410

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

theorem Formalism.CohomologicalDescent.ShortWeightBounds.restriction_lambda_antitone_kc {ι : Type} {W : Wts ι} {P : Par} (hW : W.Ok P) (τ : ι) :
    Antitone (res (kc P) (W.lam τ)) := by sorry
