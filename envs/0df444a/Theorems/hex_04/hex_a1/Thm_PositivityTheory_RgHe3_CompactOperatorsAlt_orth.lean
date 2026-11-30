-- Prove2me | Theorems.hex_04.hex_a1.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_orth
-- name    : PositivityTheory.RgHe3.CompactOperatorsAlt.orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:07.802393+00:00
-- url     : https://prove2.me/theorems/04a1418e-3920-54b4-ba91-4d5c653ddeb0
-- title:
--   Compact Operators Alt: orth
-- statement:
--   The Compact Operators Alt construction uses the orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L102-L114

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem PositivityTheory.RgHe3.CompactOperatorsAlt.orth {A P : Module.End ℂ M} (hA : ∀ x y : M, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (hP : Commute A P) {y z : M} {α β : ℂ}
    (hy : A y = α • y) (hz : A z = β • z) (hαβ : α ≠ β) : ⟪y, P z⟫_ℂ = 0 := by sorry
