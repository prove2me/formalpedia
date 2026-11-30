-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.perf_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:44.825377+00:00
-- url     : https://prove2.me/submissions/fd8c9c36-e066-4f65-bfdf-68429ae49fc5

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_LocM_Loc_exists_pi_unim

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
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)
omit [Nonempty ι]
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution : BoundaryLocalData.LocB.Perf (Loc.pi L) ↔ ∀ v, BoundaryLocalData.LocB.Perf (L v) := by
  refine ⟨fun H v y La => ?_, fun H y La => H y.1 y.2 (La y.1)⟩
  obtain ⟨La, rfl⟩ := Loc.exists_pi_unim L v La
  exact H ⟨v, y⟩ La
end Loc
end GlobalTheory.LocM
