-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.place_mem_of_twist_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:52:41.632145+00:00
-- url     : https://prove2.me/submissions/d691307a-a1a7-47f9-833f-25a5ed3249f9

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_b1.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf_plF
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution {w : D.what₂.places.Pl} {u : D.what₂.Word} (hw : D.what₂.places.resChar w = (D.mem u).A.T) :
    plF D w ∈ SOf L :=
  (mem_SOf_plF L w).2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_univ _, hw.symm⟩))
end Formalism.L2.GlobalTheoryTheory.FamRec
