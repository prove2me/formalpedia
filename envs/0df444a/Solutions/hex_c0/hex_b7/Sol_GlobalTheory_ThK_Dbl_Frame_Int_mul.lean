-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Frame.Int.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:00.171303+00:00
-- url     : https://prove2.me/submissions/e69655a8-aa0d-43a7-b116-facebef6a770

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
variable {S β : Type} [CommRing S] [Fintype β] [DecidableEq β]
omit [DecidableEq β]
namespace GlobalTheory.ThK.Dbl.Frame
namespace Int
theorem _root_.solution {A : Subring S} {X Y : Matrix β β S} (h : Int A X) (h' : Int A Y) : Int A (X * Y) :=
  fun _ _ => sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
end Int
end GlobalTheory.ThK.Dbl.Frame
