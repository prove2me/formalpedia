-- Prove2me | Theorems.hex_20.hex_ac.Thm_GlobalTheory_T_thinSize_dominates_at_large_scale
-- name    : GlobalTheory.T.thinSize_dominates_at_large_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:35:38.164801+00:00
-- url     : https://prove2.me/theorems/20ac4eee-bd76-519b-93d3-2f307cd20b10
-- title:
--   T: thin Size dominates at large scale
-- statement:
--   The T construction uses the thin Size dominates at large scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThinSizeDominatesAtLargeScaleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThinSizeDominatesAtLargeScaleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_92.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThinSizeDominatesAtLargeScale
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_8b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThinSizeDominatesAtLargeScaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thinSize_dominates_at_large_scale : ∀ eps : ℝ, 0 < eps → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (_ : ParameterChoice' D L), L.sc.eps = eps → x0 ≤ L.sc.x → (100 : ℝ) ≤ L.sc.w'' D.R.n ∧ 100 * (L.etaSz + L.Sc + D.R.t + 2) ≤ L.sc.w'' D.R.n ∧ L.sc.w'' D.R.n ≤ L.sc.b' := by sorry
