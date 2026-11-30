-- Prove2me | solution 1 for PI.ZuckTensorWork.cjSubInv_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:18:34.825144+00:00
-- url     : https://prove2.me/submissions/50754521-1121-48c0-a00c-73c6d0f6a4cf

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_01.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DualDefs
import Definitions.hex_79.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DualChoice
import Definitions.hex_6a.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_ConjRep
import Theorems.hex_ab.hex_83.Thm_PI_ZuckTensorWork_Cj_un_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.ZuckTensorWork
open PI.UpqRep PI.ZuckTensor
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {n : ℕ}
namespace PI.ZuckTensorWork
theorem _root_.solution (s : Set (Cj H)) :
    cjSubInv (Submodule.span ℂ s) = Submodule.span ℂ (Cj.un '' s) := by
  apply le_antisymm
  · intro x hx
    have key : ∀ y ∈ Submodule.span ℂ s, Cj.un y ∈ Submodule.span ℂ (Cj.un '' s) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [Cj.un_smul]; exact Submodule.smul_mem _ _ ha
    exact key (Cj.mk x) hx
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    show y ∈ Submodule.span ℂ s
    exact Submodule.subset_span hy
end PI.ZuckTensorWork
