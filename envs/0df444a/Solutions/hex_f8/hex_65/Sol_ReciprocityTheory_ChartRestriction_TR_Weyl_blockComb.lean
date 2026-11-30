-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.blockComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:19.555062+00:00
-- url     : https://prove2.me/submissions/0ba5b3eb-ade1-44b8-a44c-a439220501c9

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
import Theorems.hex_b9.hex_cf.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_wden
import Theorems.hex_59.hex_04.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_rho
import Theorems.hex_d5.hex_fc.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution : BlockCombStatement := by
  intro K _ n ε a t
  exact ⟨bp_wden ε t, bp_num ε a t, bp_rho ε⟩
end ReciprocityTheory.ChartRestriction.TR.Weyl
