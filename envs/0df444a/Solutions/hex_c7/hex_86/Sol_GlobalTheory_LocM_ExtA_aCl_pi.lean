-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aCl_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:26.471429+00:00
-- url     : https://prove2.me/submissions/72709fed-1325-465f-9703-7c59d0f69e36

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
theorem _root_.solution (H : ∀ v, (G v).aCl) : (ExtA.pi G).aCl := by
  refine ⟨fun Z s y e χ => (H y.1).1 (Z y.1) (s y.1) y.2 e χ,
    fun Z I y e χ hχ hp => (H y.1).2.1 (Z y.1) (I y.1) y.2 e χ hχ (hp y.1),
    fun Z₁ Z₂ c y e => (H y.1).2.2.1 (Z₁ y.1) (Z₂ y.1) (c y.1) y.2 e, fun b d y e => ?_⟩
  cases b with
  | none => exact (H y.1).2.2.2 none (d y.1) y.2 e
  | some n => exact (H y.1).2.2.2 (some n) (d y.1) y.2 e
end ExtA
end GlobalTheory.LocM
