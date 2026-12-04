-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.sqrtH_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:56:25.202813+00:00
-- url     : https://prove2.me/submissions/1aee2ea4-f95b-4ac9-87fc-e6736fb54b4c

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution : star (sqrtH H ι LL hE) = -sqrtH H ι LL hE := by
  have hd : 0 < H.d := H.hyp.2.1.pos
  unfold sqrtH
  split_ifs
  · exact star_hwE H.toHostRaw ι LL hE hd
  · rw [star_neg, star_hwE H.toHostRaw ι LL hE hd, neg_neg]
end Formalism.L2.Col.HeckeExHost
