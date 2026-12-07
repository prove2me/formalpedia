-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GenFinLocAH.det_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:19.335631+00:00
-- url     : https://prove2.me/submissions/de16b913-b336-4dac-bc1b-c1716f6fd880

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_37.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map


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
theorem _root_.solution (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) : f M.det = (M.map f).det := by
  rw [RingHom.map_det]; rfl
end PositivityTheory.Rg.Sw.Glob.GenFinLocAH
