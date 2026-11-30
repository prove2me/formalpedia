-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.defect_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:54.523338+00:00
-- url     : https://prove2.me/submissions/fffba6fd-7dfc-47d7-894e-68ca4305e78e

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Theorems.hex_53.hex_94.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Deg2_IsTwoCocycle_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {t : G → ℚ} (ht : IsLocallyConstant t) {m : (Fin 2 → G) → ℤ}
    (hm : ∀ g, (m g : ℚ) = t (g 0) + t (g 1) - t (g 0 * g 1)) : IsLocallyConstant m := by
  have h : IsLocallyConstant (fun g : Fin 2 → G => t (g 0) + t (g 1) - t (g 0 * g 1)) :=
    ((ht.comp_continuous (continuous_apply 0)).add (ht.comp_continuous (continuous_apply 1))).sub
      (ht.comp_continuous ((continuous_apply 0).mul (continuous_apply 1)))
  refine IsLocallyConstant.desc m (fun n : ℤ => (n : ℚ)) ?_ Int.cast_injective
  have e : (fun n : ℤ => (n : ℚ)) ∘ m = fun g : Fin 2 → G => t (g 0) + t (g 1) - t (g 0 * g 1) := funext hm
  rw [e]; exact h
end ReciprocityTheory.DiscreteGroups.LocalClassField
