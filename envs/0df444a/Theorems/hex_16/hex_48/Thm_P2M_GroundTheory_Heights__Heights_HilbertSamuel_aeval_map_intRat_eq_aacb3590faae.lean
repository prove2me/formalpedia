-- Prove2me | Theorems.hex_16.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_map_intRat_eq_aacb3590faae
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_map_intRat_eq_aacb3590faae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:40:33.345656+00:00
-- url     : https://prove2.me/theorems/1648bb49-8c70-5a78-b88e-9cd9973f2d85
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel aeval map int Rat eq aacb3590faae: P2 M Ground Theory Heights  Heights Hilbert Samuel aeval map int Rat eq aacb3590faae
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel aeval map int Rat eq aacb3590faae construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel aeval map int Rat eq aacb3590faae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormBadPrimesFinite.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormBadPrimesFinite.lean#L13-L16

import Mathlib
import Definitions.hex_3f.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBadPrimesFinite
import Definitions.hex_eb.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormBadPrimesFinite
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
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_map_intRat_eq_aacb3590faae {σ : Type} (x : σ → ℂ) (f : MvPolynomial σ ℤ) :
    aeval x (map (algebraMap ℤ ℚ) f) = eval x (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«aeval_map_intRat_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_map_intRat_eq_aacb3590faae
