-- Prove2me | Theorems.hex_2b.hex_a0.Thm_DiscreteGroups_T1_G_tsum_shift_le
-- name    : DiscreteGroups.T1.G.tsum_shift_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:34:28.884582+00:00
-- url     : https://prove2.me/theorems/2ba0f7d9-5c9b-5bfa-b066-5a16579df330
-- title:
--   G: tsum shift le
-- statement:
--   The G construction uses the tsum shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L96-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L96-L137

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] borelSpace_H

theorem DiscreteGroups.T1.G.tsum_shift_le (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ s : ℝ, ∑' m : ℤ, ‖u (s + m * c)‖ₑ ^ (2 : ℝ) ≤ K := by sorry
