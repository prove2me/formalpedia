-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.YY_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:52:42.641053+00:00
-- url     : https://prove2.me/submissions/80cb01a1-9dea-4bcd-be8c-e63c9706d051

import Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
import Definitions.hex_7e.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ProjectionCommutesDerivedAction
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Theorems.hex_be.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_diracSquare_mem_layer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
variable {E : Fin n → Fin n → Module.End ℂ N} {V : Submodule ℂ N}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hE : IsGlRep E) (hVk : IsKStableSub ε E V) {c : ℂ} (hc : ∀ v ∈ genSub E V, casimir E v = c • v)
    (J : ℕ) {y : TensorProduct ℂ N (Fock n)} (hy : y ∈ YY ε E V J) :
    (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y ∈ YY ε E V J := by
  obtain ⟨y0, hy0, y1, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨y0, hy0, rfl⟩)
    (Submodule.mem_sup_left (diracSquare_mem_layer hE hVk hc J hx))
end ReciprocityTheory.ChartRestriction.DS.TRGap
