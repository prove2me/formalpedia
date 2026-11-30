-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Proj.kIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:25.10714+00:00
-- url     : https://prove2.me/submissions/3324dd1f-3f56-4802-8331-99065a95b7ad

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Theorems.hex_2b.hex_ef.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kM_mul
import Theorems.hex_ea.hex_6a.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kM_one
import Theorems.hex_99.hex_d3.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_first_unitary_block_of_pair
import Theorems.hex_27.hex_1f.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_second_unitary_block_of_pair
import Theorems.hex_0c.hex_cc.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kM_low
import Theorems.hex_2a.hex_55.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kM_of_unitary
import Theorems.hex_5d.hex_5c.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_KR_shape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.Proj
theorem _root_.solution : KIso := by
  intro n
  exact ⟨fun a b ha hb => kM_of_unitary a b ha hb, kM_mul, kM_one, fun a b => ⟨first_unitary_block_of_pair a b, second_unitary_block_of_pair a b⟩,
    kM_low, KR_shape⟩
end PositivityTheory.Rg.Sw.AbsSt.Proj
