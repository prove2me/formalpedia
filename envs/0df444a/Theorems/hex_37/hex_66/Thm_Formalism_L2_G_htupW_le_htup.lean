-- Prove2me | Theorems.hex_37.hex_66.Thm_Formalism_L2_G_htupW_le_htup
-- name    : Formalism.L2.G.htupW_le_htup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:32.102091+00:00
-- url     : https://prove2.me/theorems/37663a5a-1359-5f29-b02c-906e1885dd70
-- title:
--   G: htup W le htup
-- statement:
--   The G construction uses the htup W le htup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieLatFin.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieLatFin.lean#L17-L26

import Definitions.hex_96.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieSurj
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Definitions.hex_66.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLatFin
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
variable {D : D7}

theorem Formalism.L2.G.htupW_le_htup (Gt : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (L : (D.gat u w hg).P.Tup) :
    (D.gat u w hg).P.HtupW L ≤ (D.gat u w hg).P.Htup L := by sorry
