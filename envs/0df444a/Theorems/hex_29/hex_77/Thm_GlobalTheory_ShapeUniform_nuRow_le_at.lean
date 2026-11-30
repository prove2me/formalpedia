-- Prove2me | Theorems.hex_29.hex_77.Thm_GlobalTheory_ShapeUniform_nuRow_le_at
-- name    : GlobalTheory.ShapeUniform.nuRow_le_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:44.040324+00:00
-- url     : https://prove2.me/theorems/2977c0ac-adc6-51a9-b909-ddd9f0f00984
-- title:
--   Shape Uniform: nu Row le at
-- statement:
--   The Shape Uniform construction uses the nu Row le at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L96-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L96-L121

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_05.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeUniform
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ}

theorem GlobalTheory.ShapeUniform.nuRow_le_at (hx2 : 2 ≤ x) (hx1 : Fm.x1 < x) (i : Fm.Ix x) : ∀ u, ∀ j ∈ SizeData₂.lifts (Fm.D x i), ∀ τ, ∀ l < (Fm.D x i).R.N (j - 1), 0 ≤ DV.nuRow (Fm.D x i) u j τ l ∧ DV.nuRow (Fm.D x i) u j τ l ≤ 10 * x * (Fm.L x i).sc.b := by sorry
