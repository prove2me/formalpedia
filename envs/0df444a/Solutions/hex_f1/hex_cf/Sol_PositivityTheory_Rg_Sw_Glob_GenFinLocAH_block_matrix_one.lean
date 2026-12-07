-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GenFinLocAH.block_matrix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:53:12.422472+00:00
-- url     : https://prove2.me/submissions/d5174436-4eb3-48ca-afc3-416c62e5e161

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_37.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocA
import Theorems.hex_d2.hex_7b.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_block_matrix_to_fromBlocks
import Theorems.hex_54.hex_f3.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_bf_one
import Theorems.hex_89.hex_1e.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_bf_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.GenFinLocAH
theorem _root_.solution : GlobalTheory.StdUnn.blk4 (1 : Matrix (Fin n) (Fin n) R) 0 0 1 = 1 :=
  bf_injective (by rw [block_matrix_to_fromBlocks, bf_one, fromBlocks_one])
end PositivityTheory.Rg.Sw.Glob.GenFinLocAH
