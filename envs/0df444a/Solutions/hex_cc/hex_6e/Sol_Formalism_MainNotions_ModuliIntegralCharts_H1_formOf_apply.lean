-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.formOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:02:14.812216+00:00
-- url     : https://prove2.me/submissions/8c4be1b9-9043-4316-b959-72f9d014ca8a

import Mathlib
import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField Formalism.MainNotions.ModuliIntegralCharts
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ Y)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (f : (ι × ι → ℤ) →ₗ[ℤ] ℤ) (x y : Y) :
    formOf b f x y = ((f (coordT b x y) : ℤ) : ℝ) := rfl
end Formalism.MainNotions.ModuliIntegralCharts.H1
