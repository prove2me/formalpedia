-- Prove2me | Theorems.hex_00.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_mem_chartLat_902ef0379235
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_mem_chartLat_902ef0379235
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:38.23408+00:00
-- url     : https://prove2.me/theorems/00bc668d-d542-5b84-8dce-1d5e4f5dbd07
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod mem chart Lat 902ef0379235: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod mem chart Lat 902ef0379235
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod mem chart Lat 902ef0379235 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod mem chart Lat 902ef0379235 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpread.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpread.lean#L36-L44

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_f5.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpread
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftSpread
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_mem_chartLat_902ef0379235 (y : (Σ k, ι k) → Ω) {σ : Type} (t : ℕ) (a : K → ℤ) (x : σ → Ω)
    (hx : ∀ j, x j ∈ chartLat y a 1) (f : Fin t → σ) : ∏ l, x (f l) ∈ chartLat y (t • a) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftSpread».«prod_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_mem_chartLat_902ef0379235
