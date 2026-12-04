-- Prove2me | solution 1 for Formalism.L2.G.cmpRec_lat_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:04:34.387683+00:00
-- url     : https://prove2.me/submissions/33bee86f-aefb-4c05-b82c-1b92b9e79726

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLat
import Theorems.hex_9f.hex_63.Thm_Formalism_L2_G_Cmp_cmpC_mem_M_iff
import Theorems.hex_9e.hex_93.Thm_Formalism_L2_G_Cmp_embT_conj
import Theorems.hex_1f.hex_98.Thm_Formalism_L2_G_Cmp_locAt_UJ
import Theorems.hex_79.hex_10.Thm_Formalism_L2_G_Cmp_locAt_actB
import Theorems.hex_b1.hex_f0.Thm_Formalism_L2_G_Cmp_locAt_std
import Theorems.hex_93.hex_cd.Thm_Formalism_L2_G_Cmp_locWCrit_proved
import Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb
import Theorems.hex_47.hex_8d.Thm_Formalism_L2_G_awayEx_rec
import Theorems.hex_bd.hex_00.Thm_Formalism_L2_G_evInj_rec
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_G_ptAll_rec
import Theorems.hex_c8.hex_fb.Thm_Formalism_L2_G_ptEx_rec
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
variable {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X}
set_option maxHeartbeats 1000000
namespace Formalism.L2.G
theorem _root_.solution (H : CmpCore T Gt I) (hloc : ValIntRec T Gt I)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (x : ((D.fm u).lat 0).V) :
    cmpRec T Gt I u w hg x ∈ (D.gat u w hg).M ↔ x ∈ locW D.what₂.places w ((D.fm u).lat 0).L := by
  rw [locWCrit_proved T u w x]
  exact cmpC_mem_M_iff (tEL D) (tEL_emb D) (embT_conj D) (locAt_std u w hg I.B I.B_std)
    (locAt_actB u w hg I.B (I.fr_B u w hg)) (H.ex u w hg)
    (H.pos u w hg) (H.chi u w hg) (evInj_rec Gt I u w hg) (ptEx_rec X T u w hg I.B) (ptAll_rec X T u (H.same u) w hg I.B)
    (locAt_UJ u w hg I.B) (awayEx_rec X T u (H.same u) w hg I.B) (IntAtW T u w) (hloc u w hg) x
end Formalism.L2.G
