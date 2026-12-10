-- Prove2me | solution 1 for Formalism.L2.Col.iwAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:46:52.84362+00:00
-- url     : https://prove2.me/submissions/170dbff0-3716-47bf-a867-8b1f4baef211

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw
import Theorems.hex_9f.hex_1e.Thm_Formalism_L2_Col_iwLoc
import Theorems.hex_23.hex_2c.Thm_Formalism_L2_Col_colLevS_of_lt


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
open Formalism.L2.Forms (kv redM InJ aOf fcOf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution (d : ColDat) (S : GSplit (Pr := d.Pr) d.sp.cm) : IwAll d S :=
  fun u => by
    rw [d.lev0, ← colLevS_of_lt d.Ch (Nat.lt_of_lt_of_le (by norm_num) d.R.two_le_m)]
    exact iwLoc d.sp.cm d.hX d.hPr d.Ch S u
end Formalism.L2.Col
