-- Prove2me | solution 1 for Formalism.L2.Col.hd_Ld_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:08.009225+00:00
-- url     : https://prove2.me/submissions/4d08a51a-a71f-441d-b527-730fd9aaa7ef

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_de.hex_fc.Thm_Formalism_L2_Col_clsCrd_eq
import Theorems.hex_2f.hex_c2.Thm_Formalism_L2_Col_gramN_eq
import Theorems.hex_aa.hex_87.Thm_Formalism_L2_Col_rlc_span_dualSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m) (c : StCl (Pr := d.Pr) d.W d.lev u i) :
    CF.Ld (d.colRec a) u i hi c = (d.repr u i c).1.Lsh := by
  show Formalism.L2.Forms.dualL (d.sp.cm.sig : d.X.E →+* d.X.E) (CF.gramN (d.colRec a) i hi) (CF.clsCrd (d.colRec a) u i hi c) = _
  rw [gramN_eq a hS i hi, clsCrd_eq a u i hi c]
  exact rlc_span_dualSet d.sp.cm (d.R.N i) _
end Formalism.L2.Col
