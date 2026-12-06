-- Prove2me | Theorems.hex_20.hex_0d.Thm_DiscreteGroups_T1_G_isFundamentalDomain_pre
-- name    : DiscreteGroups.T1.G.isFundamentalDomain_pre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:18.1849+00:00
-- url     : https://prove2.me/theorems/200d9576-58d3-5a07-9e7d-f3508052907c
-- title:
--   G: is Fundamental Domain pre
-- statement:
--   The G construction uses the is Fundamental Domain pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L77-L81

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem DiscreteGroups.T1.G.isFundamentalDomain_pre (D : Dom E n 0) :
    IsFundamentalDomain (ratGL E n).range ((eH (E := E) (n := n)) ⁻¹' D.F) (muG D) := by sorry
