-- Prove2me | Theorems.hex_20.hex_4c.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_Qop_eq
-- name    : PositivityTheory.RgHe3.CompactOperatorsAlt.Qop_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:19.750162+00:00
-- url     : https://prove2.me/theorems/204cd06e-7101-4cb5-ba7b-169918126662
-- title:
--   Compact Operators Alt: Qop eq
-- statement:
--   The Compact Operators Alt construction uses the Qop eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L57-L75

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

theorem PositivityTheory.RgHe3.CompactOperatorsAlt.Qop_eq (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (μ : Fin n → ℝ) :
    Qop ε E μ = ((2 : ℂ) • casimirK ε E - casimir E) +
      ∑ a, ((E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) * (E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) - E a a * E a a) := by sorry
