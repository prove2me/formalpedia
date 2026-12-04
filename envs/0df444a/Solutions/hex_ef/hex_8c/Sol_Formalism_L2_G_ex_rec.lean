-- Prove2me | solution 1 for Formalism.L2.G.ex_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:41:07.36507+00:00
-- url     : https://prove2.me/submissions/975863f3-1293-4cd6-8efd-c5ad8fe5adbb

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Theorems.hex_86.hex_90.Thm_Formalism_L2_G_adExt_rec
import Theorems.hex_18.hex_98.Thm_Formalism_L2_G_chiRatAll_rec
import Theorems.hex_9e.hex_93.Thm_Formalism_L2_G_Cmp_embT_conj
import Theorems.hex_b1.hex_f0.Thm_Formalism_L2_G_Cmp_locAt_std
import Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb
import Theorems.hex_c8.hex_fb.Thm_Formalism_L2_G_ptEx_rec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_66.hex_01.Thm_P2M_Formalism_L2_G_Cmp_valEx_of_rep__73d6ba696d7b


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
variable {D : D7}
variable {X : Formalism.L2.Herm.Herm0 D}
set_option maxHeartbeats 4000000
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (Gt : GatTies D) (I : CmpIn D X) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hO : PtOne ((T u).cls0).lev (D.gat u w hg) (locAt X u w hg I.B))
    (h1 : EvRatRep (embT D) D.what₂.embLL (D.gat u w hg) (locAt X u w hg I.B) (Gt.gat_pos u w hg) (embFr T u))
    (h2 : LevelZeroCharacterRational T u) :
    ValEx ((T u).cls0).lev (embT D) D.what₂.embLL (D.gat u w hg)
      (locAt X u w hg I.B) (Gt.gat_pos u w hg) (embFr T u) ((T u).cls0).y :=
  valEx_of_rep' (tEL D) (tEL_emb D) (embT_conj D) (locAt_std u w hg I.B I.B_std) (adExt_rec T u)
    (ptEx_rec X T u w hg I.B) hO h1 (chiRatAll_rec T u h2)
end Formalism.L2.G
