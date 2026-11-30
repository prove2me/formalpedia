-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.IsSmoothVecU.kStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:27:04.785758+00:00
-- url     : https://prove2.me/submissions/05524c02-6a82-405c-bac4-93d874ea4259

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Theorems.hex_89.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_smd_inUJ_mul
import Theorems.hex_be.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_smd_inUJ_of_Kset
import Theorems.hex_48.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_smd_contDiff_rmul
import Theorems.hex_e2.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_smd_continuous_rmul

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
namespace IsSmoothVecU
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε)
    {v : H} (hv : IsSmoothVecU ε σ v) : IsSmoothVecU ε σ (σ k v) := by
  unfold IsSmoothVecU S7.SmoothOnGV at *
  intro g₀ hg₀
  have hkJ := smd_inUJ_of_Kset hk
  obtain ⟨U, F, hU, hg, hF, hE⟩ := hv (g₀ * k) (smd_inUJ_mul hg₀ hkJ)
  refine ⟨(fun g => g * k) ⁻¹' U, fun g => F (g * k),
    (smd_continuous_rmul k).isOpen_preimage U hU, hg,
    hF.comp (smd_contDiff_rmul k).contDiffOn (Set.mapsTo_preimage _ _), fun g hg' hgJ => ?_⟩
  have hmul := hσ.1.2 g hgJ k hkJ
  calc σ g (σ k v) = σ (g * k) v := by rw [hmul, ContinuousLinearMap.comp_apply]
    _ = F (g * k) := hE (g * k) hg' (smd_inUJ_mul hgJ hkJ)
end IsSmoothVecU
end ReciprocityTheory.ChartRestriction.DS
