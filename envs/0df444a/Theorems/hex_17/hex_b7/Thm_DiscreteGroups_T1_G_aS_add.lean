-- Prove2me | Theorems.hex_17.hex_b7.Thm_DiscreteGroups_T1_G_aS_add
-- name    : DiscreteGroups.T1.G.aS_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:52.704858+00:00
-- url     : https://prove2.me/theorems/17b76e48-09ea-52f3-a26b-7757b37a92fd
-- title:
--   G: a S add
-- statement:
--   The G construction uses the a S add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/ExistsBumpOne.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/ExistsBumpOne.lean#L18-L19

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_1f.hex_ba.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ExistsBumpOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.CuspRep.CuspidalL2GL

theorem DiscreteGroups.T1.G.aS_add (s t : ℝ) : aS E n (s + t) = aS E n s * aS E n t := by sorry
