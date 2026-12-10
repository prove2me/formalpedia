-- Prove2me | solution 1 for Formalism.L2.Col.tilMove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:52.802755+00:00
-- url     : https://prove2.me/submissions/12d762ae-4768-44a8-a7f4-15f967717cd3

import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_Columns_TiedTilC
import Theorems.hex_a0.hex_ad.Thm_Formalism_L2_Col_til_tmv_rec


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (hP : PtSurjP d) (hQ : PtSurj d) (u : d.what₂.Word) : TilMove a u :=
  fun c => til_tmv_rec a hS hP hQ u c
end Formalism.L2.Col
