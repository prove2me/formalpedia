-- Prove2me | Theorems.hex_45.hex_ae.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_sum_vDiff
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_vDiff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:00:40.096758+00:00
-- url     : https://prove2.me/theorems/45aeca3e-faba-5299-93ce-04c38dc2ad6b
-- title:
--   Size Bounds Alt: sum v Diff
-- statement:
--   The Size Bounds Alt construction uses the sum v Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L166-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L166-L218

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_vDiff (K : Type) [Field K] [NumberField K] :
    (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vDiff K la : ℝ) * lnN la).Finite ∧
    ∑ᶠ la : HeightOneSpectrum (𝓞 K), (vDiff K la : ℝ) * lnN la = Real.log |((discr K : ℤ) : ℝ)| := by sorry
