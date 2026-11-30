-- Prove2me | Theorems.hex_39.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_den_eq_one_of_padicValRat_nonneg_ea275e9d0907
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_den_eq_one_of_padicValRat_nonneg_ea275e9d0907
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:34:06.927133+00:00
-- url     : https://prove2.me/theorems/39882bf0-83ac-4496-9ed7-92ca13723d4a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Integral den eq one of padic Val Rat nonneg ea275e9d0907: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Integr
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Integral den eq one of padic Val Rat nonneg ea275e9d0907 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Integral den eq one of padic Val Rat nonneg ea275e9d0907 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormDehomIntegral.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormDehomIntegral.lean#L14-L26

import Mathlib
import Definitions.hex_56.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomIntegral
import Definitions.hex_3f.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBadPrimesFinite
import Definitions.hex_76.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormGoodPrimeIntegral
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_fa.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormDehomIntegral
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_den_eq_one_of_padicValRat_nonneg_ea275e9d0907 {a : ℚ} (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p a) : a.den = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormDehomIntegral».«den_eq_one_of_padicValRat_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomIntegral_den_eq_one_of_padicValRat_nonneg_ea275e9d0907
