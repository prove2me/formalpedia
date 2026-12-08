-- Prove2me | Theorems.hex_33.hex_30.Thm_DiscreteGroups_T1_G_CP_bound_of_hasCompactSupport
-- name    : DiscreteGroups.T1.G.CP.bound_of_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:18:19.930709+00:00
-- url     : https://prove2.me/theorems/333084f2-a769-520d-9dc8-6bad83d57db6
-- title:
--   CP: bound of has Compact Support
-- statement:
--   The CP construction uses the bound of has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPairB.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPairB.lean#L17-L22

import Definitions.hex_a3.hex_ce.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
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
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.CP.bound_of_hasCompactSupport {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∃ R0 : ℝ, ∀ s, u s ≠ 0 → |s| ≤ R0 := by sorry
