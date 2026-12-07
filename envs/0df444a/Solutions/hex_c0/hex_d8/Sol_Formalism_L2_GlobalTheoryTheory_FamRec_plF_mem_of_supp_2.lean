-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.plF_mem_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:52:32.612263+00:00
-- url     : https://prove2.me/submissions/07e2d606-6cd9-4131-b1fd-4d15f73aca05

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_b1.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf_plF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {w : D.what₂.places.Pl} (hw : w ∈ L.supp) : plF D w ∈ SOf L :=
  (mem_SOf_plF L w).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
end Formalism.L2.GlobalTheoryTheory.FamRec
