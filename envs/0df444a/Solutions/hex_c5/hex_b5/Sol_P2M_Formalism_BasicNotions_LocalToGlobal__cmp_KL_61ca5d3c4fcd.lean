-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_LocalToGlobal__cmp_KL_61ca5d3c4fcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:22:45.432433+00:00
-- url     : https://prove2.me/submissions/7d4bb34f-7ae5-47a1-b14a-6dfdd50a8070

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Theorems.hex_f0.hex_61.Thm_Formalism_BasicNotions_MemberForms_KL_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace LocalToGlobal₂
theorem _root_.solution {D : D7} {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word}
    {w : D.what₂.places.Pl} [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    {Ch : Chain Lv} (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch) (j : ℕ) (hj : j < D.R.m)
    (hK : (Tw.fm u (D.what₂.muAt w)).KRat j) (x : ((Tw.fm u (D.what₂.muAt w)).lat j).V) :
    Kp.cmp (j + 1) ((Tw.fm u (D.what₂.muAt w)).KL j hK x) = Ch.Kz j (Kp.cmp j x) :=
  Kp.cmp_K j hj x _ ((Tw.fm u (D.what₂.muAt w)).KL_spec j hK x)
end LocalToGlobal₂
end Formalism.BasicNotions
