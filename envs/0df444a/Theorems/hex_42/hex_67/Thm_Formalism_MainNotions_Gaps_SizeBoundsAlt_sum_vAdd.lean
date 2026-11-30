-- Prove2me | Theorems.hex_42.hex_67.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_sum_vAdd
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_vAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:48.343157+00:00
-- url     : https://prove2.me/theorems/42671abb-0ac8-5e3d-8219-bad262dbe694
-- title:
--   Size Bounds Alt: sum v Add
-- statement:
--   The Size Bounds Alt construction uses the sum v Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L116-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L116-L155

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

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_vAdd (a : K) (ha : a ≠ 0) :
    (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vAdd la a : ℝ) * lnN la).Finite ∧
    ∑ᶠ la : HeightOneSpectrum (𝓞 K), (vAdd la a : ℝ) * lnN la = ∑ σ : K →+* ℂ, Real.log ‖σ a‖ := by sorry
