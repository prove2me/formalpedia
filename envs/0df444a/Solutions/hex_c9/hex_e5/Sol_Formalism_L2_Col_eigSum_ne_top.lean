-- Prove2me | solution 1 for Formalism.L2.Col.eigSum_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:02:47.776323+00:00
-- url     : https://prove2.me/submissions/4e5ebdfe-d773-4651-9e80-d61682a0f79a

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_ca.hex_68.Thm_Formalism_L2_Col_eigSum_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) {C : (I → K) → Prop} {x : I → K}
    (hC : ¬ C x) (hx : Occurs op x) : eigSum op C ≠ ⊤ := by
  intro h
  have hd : Disjoint (eigSum op C) (eigSum op fun x => ¬ C x) := disjoint_eigSum hc fun x h h' => h' h
  rw [h, top_disjoint] at hd
  exact eigSum_ne_bot (C := fun x => ¬ C x) hC hx hd
end Formalism.L2.Col
