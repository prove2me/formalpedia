-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aHT_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:34.028406+00:00
-- url     : https://prove2.me/submissions/1c9ebca0-bdc4-443f-8e5d-febfe12b1705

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
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution : (ExtA.pi G).aHT ↔ ∀ v, (G v).aHT := by
  refine ⟨fun H v Z y => ?_, fun H Z y => H y.1 (Z y.1) y.2⟩
  obtain ⟨Z, rfl⟩ := Loc.exists_pi_mdl L v Z
  exact H Z ⟨v, y⟩
end ExtA
end GlobalTheory.LocM
