-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.genSub_le_perpPerp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:55:54.596136+00:00
-- url     : https://prove2.me/submissions/d8130c0b-5c74-46e6-85b4-cc049fa723dc

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
import Theorems.hex_69.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_inG_sub
import Theorems.hex_e6.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_inG_add
import Theorems.hex_6f.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_mx_add
import Theorems.hex_a1.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_mx_smul
import Theorems.hex_b8.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_mx_single
import Theorems.hex_b8.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_mat_decomp
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_actM_mem_perpPerp
import Theorems.hex_4d.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_umat_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (V : Submodule ℂ D) :
    genSub E V ≤ perpPerp ε σ V := by
  refine sInf_le ⟨fun y hy u hu => ?_, fun a b v hv => ?_⟩
  · have := hu 1 y hy
    rw [umat_one, hσ.1.1] at this
    exact this
  · have hE : E a b = (1 / 2 : ℂ) • actM E (Matrix.single a b 1 - Jm ε * (Matrix.single a b 1)ᴴ * Jm ε) +
        (-(Complex.I / 2)) • actM E (Complex.I • (Matrix.single a b 1 + Jm ε * (Matrix.single a b 1)ᴴ * Jm ε)) := by
      have h1 : actM E = mx E := rfl
      rw [h1, ← mx_smul, ← mx_smul, ← mx_add, ← mat_decomp, mx_single]
    rw [hE, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    exact add_mem (Submodule.smul_mem _ _ (actM_mem_perpPerp hσ hD V (inG_sub _) hv))
      (Submodule.smul_mem _ _ (actM_mem_perpPerp hσ hD V (inG_add _) hv))
end ReciprocityTheory.ChartRestriction.DS.UnitB
