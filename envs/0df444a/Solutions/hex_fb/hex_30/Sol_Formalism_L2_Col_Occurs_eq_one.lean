-- Prove2me | solution 1 for Formalism.L2.Col.Occurs.eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:05:56.168756+00:00
-- url     : https://prove2.me/submissions/d6a0cd20-c74d-4327-919a-2de99dbf0918

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_4b.hex_55.Thm_Formalism_L2_Col_eq_of_occurs_of_le
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_NCov_maxGen_smul_one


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
namespace Occurs
theorem _root_.solution {x : I → K} (hx : Occurs op x) {i : I} (hi : op i = 1) : x i = 1 := by
  refine eq_of_occurs_of_le hx ?_
  have := maxGen_smul_one (K := K) (V := V) 1
  rw [one_smul] at this
  rw [hi, this]
  exact le_top
end Occurs
end Formalism.L2.Col
