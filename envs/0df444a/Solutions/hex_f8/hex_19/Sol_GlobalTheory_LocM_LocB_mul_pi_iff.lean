-- Prove2me | solution 1 for GlobalTheory.LocM.LocB.mul_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:18.450896+00:00
-- url     : https://prove2.me/submissions/8a597bbf-ded5-4cc2-a08d-042fc58b5435

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_2a.hex_c4.Thm_GlobalTheory_LocM_Loc_exists_pi_mdl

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
namespace GlobalTheory.LocM
namespace LocB
theorem _root_.solution : (LocB.pi B α hα).Mul ↔ ∀ v, (B v).Mul := by
  refine ⟨fun H v Z y => ?_, fun H Z y => H y.1 y.2⟩
  obtain ⟨Z, rfl⟩ := Loc.exists_pi_mdl L v Z
  exact H (Z := Z) ⟨v, y⟩
end LocB
end GlobalTheory.LocM
