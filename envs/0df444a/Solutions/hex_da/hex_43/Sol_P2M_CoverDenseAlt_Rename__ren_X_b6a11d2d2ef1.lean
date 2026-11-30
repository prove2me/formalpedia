-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__ren_X_b6a11d2d2ef1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:43.036901+00:00
-- url     : https://prove2.me/submissions/b28654f5-2689-4a24-9cad-f70a630c1ee1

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
theorem _root_.solution (k : K) (i : ι k) : ren e (X ⟨k, i⟩) = X ⟨k, e k i⟩ := by
  rw [ren_apply, rename_X]
  rfl
end CoverDenseAlt.Rename₂
