-- Prove2me | solution 1 for Formalism.L2.G.Cmp.CmpHyp0.toHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:35:53.057563+00:00
-- url     : https://prove2.me/submissions/72581a82-a0f2-4219-aad1-acd7f0e90783

import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Theorems.hex_41.hex_51.Thm_Formalism_L2_G_Cmp_embFr_inj
import Theorems.hex_cf.hex_80.Thm_Formalism_L2_G_Cmp_cmpC_li
import Theorems.hex_9e.hex_93.Thm_Formalism_L2_G_Cmp_embT_conj
import Theorems.hex_9b.hex_7a.Thm_Formalism_L2_G_Cmp_valUniq_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.Cmp
namespace CmpHyp0
theorem _root_.solution {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X} (H : CmpHyp0 T Gt I) :
    CmpHyp T Gt I where
  ex := H.ex
  uniq := fun u w hg => valUniq_of (embT_conj D) (H.evInj u w hg) (H.ptEx u w hg)
  pos := H.pos
  chi := H.chi
  li := fun u w hg => cmpC_li (e := I.embW u w hg) (embT_conj D) (H.ex u w hg)
    (valUniq_of (embT_conj D) (H.evInj u w hg) (H.ptEx u w hg)) (H.ptAll u w hg) (embFr_inj T u)
    ((D.fm u).lat 0).b ((D.fm u).lat 0).b.linearIndependent
  latM := H.latM
end CmpHyp0
end Formalism.L2.G.Cmp
