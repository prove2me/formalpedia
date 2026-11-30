-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pi_isHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:38.668646+00:00
-- url     : https://prove2.me/submissions/7cde19b8-9810-4c00-b28c-c330fd4c5b9e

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
theorem _root_.solution {n : ℕ} (h : (ExtA.pi G).HTn n) : (ExtA.pi G).IsHT h ↔ ∀ v, (G v).IsHT (h v) :=
  ⟨fun H v y => H ⟨v, y⟩, fun H y => H y.1 y.2⟩
end ExtA
end GlobalTheory.LocM
