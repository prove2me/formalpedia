-- Prove2me | solution 1 for Formalism.L2.Col.ex_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:31:34.550803+00:00
-- url     : https://prove2.me/submissions/297a0d3a-5c21-49d9-ba02-f6e00d5b0c00

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_46.hex_e4.Thm_Formalism_L2_Col_ex_blockSum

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
open Polynomial
namespace Formalism.L2.Col
theorem _root_.solution : finrank ℚ (blockSum 2 (fun _ : Unit => 2) 2 [fun _ => (1 : ℚ)] exOp) = 1 := by
  rw [ex_blockSum]
  exact finrank_span_singleton ((Pi.basisFun ℚ (Fin 2)).ne_zero 0)
end Formalism.L2.Col
