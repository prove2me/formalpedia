-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pi_diagCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:31:04.964129+00:00
-- url     : https://prove2.me/submissions/df6fe309-60e4-4610-b61c-2c9f5adbc91b

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution (Z₁ Z₂ : (Loc.pi L).Mdl) (c : (ExtA.pi G).Corr Z₁ Z₂) (v : ι) :
    (ExtA.pi G).diagCl Z₁ Z₂ c v = (G v).diagCl (Z₁ v) (Z₂ v) (c v) := rfl
end ExtA
end GlobalTheory.LocM
