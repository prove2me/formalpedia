-- Prove2me | solution 1 for Formalism.L2.G.Cmp.CmpMaps.inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:57:47.674965+00:00
-- url     : https://prove2.me/submissions/84033a63-ec02-46e2-81ff-3e1d84c205cf

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Theorems.hex_1a.hex_d1.Thm_Formalism_L2_G_Cmp_inj_of_li


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}
namespace Formalism.L2.G.Cmp
namespace CmpMaps
theorem _root_.solution (M : CmpMaps c Tw u w h Lv) (j : ℕ) (hj : j ≤ D.R.m) : Function.Injective (M.cmp j) :=
  inj_of_li (M.cmp j) ((Tw.fm u (D.what₂.muAt w)).lat j).b (M.li j hj)
end CmpMaps
end Formalism.L2.G.Cmp
