-- Prove2me | solution 1 for Formalism.L2.Col.recGLevP_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:17.762998+00:00
-- url     : https://prove2.me/submissions/ade959e7-55b9-4fbd-9e2d-41e992f6ce57

import Definitions.hex_c4.hex_c5.Def_Formalism_LocalToGlobal_Columns_TiedCls
import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_49.hex_67.Def_Formalism_LocalToGlobal_Columns_TiedGlev
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Theorems.hex_bf.hex_e9.Thm_Formalism_L2_Col_glevPG_fr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (aOf skipOf fcOf InJ)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (S : GSplit (Pr := d.Pr) d.sp.cm) (hCh : d.Ch.Ok)
  (hl : d.lev = colLevS d.Ch) (hlP : d.levP = (rowTyG d.Ch (rPsharp d.Ch)).inv)
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (u : d.what₂.Word) :
    (recGLevP a S hCh hlP hS hH hP u).fr = fun _ _ _ => 1 :=
  glevPG_fr d.hPr S d.Ch d.σ₀ hCh d.levP.inv _ _ _ _ _ _ _ _ _ _ _ _
end Formalism.L2.Col
