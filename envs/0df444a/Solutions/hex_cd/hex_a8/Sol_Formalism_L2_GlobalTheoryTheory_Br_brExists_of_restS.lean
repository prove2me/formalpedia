-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.brExists_of_restS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:59:43.500824+00:00
-- url     : https://prove2.me/submissions/a98ec3fe-2531-41f6-9f53-f8ae4de4f72b

import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_ca.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrExistsOfRestS
import Theorems.hex_0c.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_Br_brExists_of_tiedS
import Theorems.hex_32.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_Br_coM_mem_ofS
import Theorems.hex_06.hex_23.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_coP_mem_of_isUnit_det__01da89431a3f
import Theorems.hex_1c.hex_dd.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_coP_inj_of_isUnit_det__6a94cae05b1a
import Theorems.hex_88.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_Br_coM_inj_ofS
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
variable (Tf : FormsTiedSym D u Ch chOf)
  (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
  (hB : ∀ w c, IsUnit (B w c).det)
include hB
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (hL : LowerSymmetricCompatible Tf)
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ) (h : PendRestS Tf B gP) :
    ∃ P : Pend D u, ArchimedeanSignatureMatching P :=
  brExists_of_tiedS Tf hL B gP
    { coM_mem := coM_mem_ofS Tf B hB, coM_inj := coM_inj_ofS Tf B hB, coP_mem := coP_mem_of_isUnit_det' Tf B hB,
      coP_inj := coP_inj_of_isUnit_det' Tf B hB, exP := h.exP, lat_co := h.lat_co, pt_co := h.pt_co, ipV_co := h.ipV_co,
      re_petersson_self_eq_sum_coord := h.re_petersson_self_eq_sum_coord }
end Formalism.L2.GlobalTheoryTheory.Br
