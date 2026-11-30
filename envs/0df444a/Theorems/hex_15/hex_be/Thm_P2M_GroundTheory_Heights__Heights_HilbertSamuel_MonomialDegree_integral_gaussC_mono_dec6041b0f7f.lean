-- Prove2me | Theorems.hex_15.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integral_gaussC_mono_dec6041b0f7f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integral_gaussC_mono_dec6041b0f7f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:12.948511+00:00
-- url     : https://prove2.me/theorems/15beb281-4f8a-5705-b683-4b2d6e088096
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integral gauss C mono dec6041b0f7f: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integral gauss C mono dec6041b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integral gauss C mono dec6041b0f7f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integral gauss C mono dec6041b0f7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L68-L86

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integral_gaussC_mono_dec6041b0f7f (D n : ℕ) {a b : Fin (D + 1) → ℕ} (ha : ∑ i, a i = n) (hb : ∑ i, b i = n) :
    ∫ w, starRingEnd ℂ (monoC a w) * monoC b w * ((((Real.sqrt (sqN w)) ^ (2 * n))⁻¹ : ℝ) : ℂ)
        ∂(gaussC (D + 1)) =
      ∫ w, starRingEnd ℂ (monoC a w) * monoC b w ∂(sphProb (D + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«integral_gaussC_mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integral_gaussC_mono_dec6041b0f7f
