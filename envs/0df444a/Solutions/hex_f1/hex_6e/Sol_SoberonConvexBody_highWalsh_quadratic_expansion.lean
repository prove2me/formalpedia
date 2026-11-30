-- Prove2me | solution 1 for SoberonConvexBody.highWalsh_quadratic_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:18:48.488405+00:00
-- url     : https://prove2.me/submissions/69fa4265-08f3-46d4-9418-d5301e174366

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_6b.hex_35.Thm_SoberonConvexBody_highWalsh_quadratic_expansion_robust

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          walsh (radialMeasure tau eps) c I = 0) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          ‖highWalsh (radialMeasure tau eps) c -
            eps • scaledObstruction tau q‖ ≤ C * eps^2 := by
  rcases highWalsh_quadratic_expansion_robust tau 0 (le_refl 0) with
    ⟨eps0, C, heps0, hC, hexp⟩
  refine ⟨eps0, C, heps0, hC, ?_⟩
  intro eps c heps hunit hlow
  apply hexp eps c heps hunit
  intro I hI hcard
  rw [hlow I hI hcard, abs_zero, zero_mul]
end SoberonConvexBody
