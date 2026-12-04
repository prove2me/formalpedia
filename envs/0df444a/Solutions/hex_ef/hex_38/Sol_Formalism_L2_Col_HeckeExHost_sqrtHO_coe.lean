-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.sqrtHO_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:56:39.134812+00:00
-- url     : https://prove2.me/submissions/7a31f6f4-af0d-49d9-a629-28cfe6ce3ce0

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
theorem _root_.solution : ((sqrtHO H ι LL hE : 𝓞 (hostFields H.toHostRaw ι LL hE).E) : (hostFields H.toHostRaw ι LL hE).E) =
    sqrtH H ι LL hE := by
  unfold sqrtHO sqrtH
  split_ifs
  · rfl
  · push_cast
    rfl
end Formalism.L2.Col.HeckeExHost
