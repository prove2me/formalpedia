-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.algebraMap_ne_imaginary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:55:48.307932+00:00
-- url     : https://prove2.me/submissions/c46859ea-1953-4dae-9b40-7cafb4b3cd4a

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {X : Fields}
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hX : X.Ok) {s0 : X.E} (hne : s0 ≠ 0) (hc : star s0 = -s0) (a : X.F) : algebraMap X.F X.E a ≠ s0 := by
  intro h
  have h1 := hX.star_F a
  rw [h, hc] at h1
  apply hne
  have h2 : s0 + s0 = 0 := by
    nth_rewrite 1 [← h1]
    exact neg_add_cancel s0
  exact add_self_eq_zero.mp h2
end Formalism.L2.Col.HeckeExHost
