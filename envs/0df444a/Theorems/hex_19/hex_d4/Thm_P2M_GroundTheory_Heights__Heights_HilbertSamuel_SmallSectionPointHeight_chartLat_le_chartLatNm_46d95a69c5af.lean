-- Prove2me | Theorems.hex_19.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_chartLat_le_chartLatNm_46d95a69c5af
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_chartLat_le_chartLatNm_46d95a69c5af
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:24:03.873113+00:00
-- url     : https://prove2.me/theorems/19d407c7-c3b0-5a69-900a-1220d25d9cce
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height chart Lat le chart Lat Nm 46d95a69c5af: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height char
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height chart Lat le chart Lat Nm 46d95a69c5af construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height chart Lat le chart Lat Nm 46d95a69c5af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSmallSectionPointHeight.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSmallSectionPointHeight.lean#L19-L23

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_chartLat_le_chartLatNm_46d95a69c5af {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type}
    [Field Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) : chartLat y a τ ≤ chartLatNm y a τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionPointHeight».«chartLat_le_chartLatNm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_chartLat_le_chartLatNm_46d95a69c5af
