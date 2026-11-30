-- Prove2me | Theorems.hex_43.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_shift_succ_sub_one_6f4d1562099a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_shift_succ_sub_one_6f4d1562099a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:41:28.39887+00:00
-- url     : https://prove2.me/theorems/43a6b037-2c38-5bf1-b6a6-be22d56d0110
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel shift succ sub one 6f4d1562099a: P2 M Ground Theory Heights  Heights Hilbert Samuel shift succ sub one 6f4d1562099a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel shift succ sub one 6f4d1562099a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel shift succ sub one 6f4d1562099a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionBound.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionBound.lean#L22-L27

import Mathlib
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω}
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_shift_succ_sub_one_6f4d1562099a (b : K → ℤ) (j : ℕ) :
    (b + fun _ => ((j + 1 : ℕ) : ℤ)) - 1 = b + fun _ => (j : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«shift_succ_sub_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_shift_succ_sub_one_6f4d1562099a
