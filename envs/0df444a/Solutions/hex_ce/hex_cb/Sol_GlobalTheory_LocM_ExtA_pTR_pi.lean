-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pTR_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:37.471733+00:00
-- url     : https://prove2.me/submissions/8914baf9-a9a2-435c-8c71-4a9c65e8d6ec

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_1f.hex_e9.Thm_GlobalTheory_LocM_ExtA_zz_of_pi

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
theorem _root_.solution (H : ∀ v, (G v).pTR) : (ExtA.pi G).pTR := by
  intro N Z hZ
  refine ⟨fun F hF f => ?_, fun F₁ F₂ h₁ h₂ φ a b h y =>
    (H y.1 N (Z y.1) (ExtA.zz_of_pi G hZ y.1)).2 (F₁ y.1) (F₂ y.1) (h₁ y.1) (h₂ y.1) (φ y.1) a b
      (fun y' => h ⟨y.1, y'⟩) y.2⟩
  choose y₀ hg hle using fun v => (H v N (Z v) (ExtA.zz_of_pi G hZ v)).1 (F v) (hF v) (f v)
  obtain ⟨v, hv⟩ := Finite.exists_max fun v => (L v).nrm (F v) (f v) (y₀ v)
  exact ⟨⟨v, y₀ v⟩, hg v, fun y => (hle y.1 y.2).trans (hv y.1)⟩
end ExtA
end GlobalTheory.LocM
