-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.IsTransv.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:33.507131+00:00
-- url     : https://prove2.me/submissions/d3748f60-5aa1-4efc-ae6f-a8a9a818efb5

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
namespace IsTransv
theorem _root_.solution {S : HSp D} {w v : VA S} {g h : GA D S} (hg : IsTransv S w v g) (hh : IsTransv S w v h) :
    g = h := by
  refine mt_injective S (Matrix.ext_of_mulVec_single fun i => ?_)
  exact (hg _).trans (hh _).symm
end IsTransv
end GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
