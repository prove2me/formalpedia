-- Prove2me | solution 1 for Formalism.L2.Col.colDecoPtSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:05.338498+00:00
-- url     : https://prove2.me/submissions/7a40d113-3d8f-49cb-ad45-5785b07030cc

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Theorems.hex_fb.hex_a7.Thm_Formalism_L2_Col_isSplitSet_of_ok
import Theorems.hex_b3.hex_b4.Thm_Formalism_L2_Col_disjoint_of_ok
import Theorems.hex_69.hex_ba.Thm_Formalism_L2_DIV_reduction_surjective_bis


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
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok) (u : Pr.Word) (n : ℕ) [NeZero n] (hG : UnimodGenus hc n) :
    DecoPtSurj hc n (Pr.vT u) Pr.vGs :=
  decoPtSurj_of hc n (Pr.vT u) Pr.vGs hG Formalism.L2.DIV.reduction_surjective_bis (isSplitSet_of_ok hPr u) (disjoint_of_ok hPr u)
end Formalism.L2.Col
