-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:35.692443+00:00
-- url     : https://prove2.me/submissions/25a9a2fe-0cc2-4d15-ba4b-c2782a41c6d8

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
namespace CoverDenseAlt.Rename₂
theorem _root_.solution (V : Ideal (MRing ι)) :
    (V.map (ren e)).comap (C : ℤ →+* MRing ι') = V.comap (C : ℤ →+* MRing ι) := by
  ext n
  rw [Ideal.mem_comap, Ideal.mem_comap, ← mem_map_ringEquiv_iff (ren e) V, ren_apply, rename_C]
end CoverDenseAlt.Rename₂
