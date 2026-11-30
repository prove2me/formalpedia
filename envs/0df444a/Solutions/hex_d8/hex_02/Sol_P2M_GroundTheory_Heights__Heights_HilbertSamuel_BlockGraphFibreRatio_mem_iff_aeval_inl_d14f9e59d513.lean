-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_mem_iff_aeval_inl_d14f9e59d513
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:01.100862+00:00
-- url     : https://prove2.me/submissions/6415a049-9ad1-4499-9b09-8afd8a084bea

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
import Theorems.hex_00.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_rename_inlV_062464da3d70

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
theorem _root_.solution {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
    (G : GenFibre (inrV (ι := ι) (ι₂ := ι₂)) (graphIdeal P g)) (f : MRing ι) :
    f ∈ P ↔ aeval (fun p => G.x' (inlV p)) f = 0 := by
  have h : aeval (fun p => G.x' (inlV p)) f = aeval G.x' (rename inlV f) := by
    rw [aeval_rename]
    rfl
  rw [h, ← RingHom.mem_ker, G.genericFibre_ker_target, graphIdeal, RingHom.mem_ker, graphMap_rename_inlV, C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
