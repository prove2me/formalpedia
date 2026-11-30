-- Prove2me | Theorems.hex_33.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_log_tensor_constLine_70f1c395d8fd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_log_tensor_constLine_70f1c395d8fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:07.159206+00:00
-- url     : https://prove2.me/theorems/332290bc-45dc-5a5d-98ec-b867d223eec8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 log tensor const Line 70f1c395d8fd: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 log tensor const Line 70f1c395d8fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 log tensor const Line 70f1c395d8fd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 log tensor const Line 70f1c395d8fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/WhittakerFunctional.lean#L63-L66

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_log_tensor_constLine_70f1c395d8fd (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (c : ℝ) (z : (Σ k, ι k) → ℂ) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log ((A.tensor (constLine c)).h z) = Real.log (A.h z) + -c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«log_tensor_constLine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_log_tensor_constLine_70f1c395d8fd
