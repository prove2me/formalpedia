-- Prove2me | Theorems.hex_2d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_zpow_nsmul_e25329407784
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_zpow_nsmul_e25329407784
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:54.403319+00:00
-- url     : https://prove2.me/theorems/2db7c343-f17b-5fdb-94e4-f9b9fe7c80d8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod zpow nsmul e25329407784: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod zpow nsmul e25329407784
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod zpow nsmul e25329407784 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Spread prod zpow nsmul e25329407784 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpread.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpread.lean#L27-L34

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_zpow_nsmul_e25329407784 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (t : ℕ) (a : K → ℤ) :
    ∏ k, y ⟨k, c k⟩ ^ (-(t • a) k) = ∏ _l : Fin t, ∏ k, y ⟨k, c k⟩ ^ (-a k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftSpread».«prod_zpow_nsmul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftSpread_prod_zpow_nsmul_e25329407784
