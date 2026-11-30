-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pGG_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:16.271574+00:00
-- url     : https://prove2.me/submissions/7cc82ab7-3be5-4e60-ab78-8a2764db9179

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
theorem _root_.solution : (ExtA.pi G).pGG ↔ ∀ v, (G v).pGG := by
  constructor
  · rintro ⟨B, h₁, h₂⟩ v
    exact ⟨fun n hn => B n hn v, fun n hn => h₁ n hn v, fun n hn => h₂ n hn v⟩
  · intro H
    choose B h₁ h₂ using H
    exact ⟨fun n hn v => B v n hn, fun n hn v => h₁ v n hn, fun n hn v => h₂ v n hn⟩
end ExtA
end GlobalTheory.LocM
