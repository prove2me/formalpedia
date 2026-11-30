-- Prove2me | solution 1 for GlobalTheory.LocM.LocB.exists_secOf_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:52.321926+00:00
-- url     : https://prove2.me/submissions/45fa8282-1a4b-41af-a4b4-da780ea46785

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
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)
namespace GlobalTheory.LocM
namespace LocB
theorem _root_.solution {F : (Loc.pi L).Sh (Loc.pi L).Xm} (s : (Loc.pi L).Sec F) :
    (∃ φ : (Loc.pi L).GIso (LocB.pi B α hα).oX F, (LocB.pi B α hα).secOf φ = s) ↔
      ∀ v, ∃ φ : (L v).GIso (B v).oX (F v), (B v).secOf φ = s v :=
  ⟨fun ⟨φ, h⟩ v => ⟨φ v, congrFun h v⟩, fun H => ⟨fun v => (H v).choose, funext fun v => (H v).choose_spec⟩⟩
end LocB
end GlobalTheory.LocM
