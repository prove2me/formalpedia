-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmC_good_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:15.016139+00:00
-- url     : https://prove2.me/submissions/1e439be7-c79b-4508-a8be-e0c84f4287c0

import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
import Theorems.hex_b0.hex_d2.Thm_Formalism_REAL_smooth_on_group_congr
import Theorems.hex_e3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_eword_congr
import Theorems.hex_9b.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_inUJ_inv
import Theorems.hex_af.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_inUJ_mul
import Theorems.hex_23.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmB_eab_coef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {x₀ : Mat k r}
    (hx₀ : x₀ ∈ UJset ε) (w : H) {a : ℝ} {m : D} (hm : TmGood ε σ x₀ w a (m : H))
    (a' b' : Fin (2 * r + k + 1)) : TmGood ε σ x₀ w a ((E a' b' m : D) : H) := by
  have e : ∀ g, Formalism.REAL.inUJ ε g →
      Formalism.REAL.Eab ε a' b' (coefX σ x₀ w (m : H)) g = coefX σ x₀ w ((E a' b' m : D) : H) g :=
    fun g hg => tmB_eab_coef hσ hD (tmA_inUJ_mul (tmA_inUJ_inv hx₀) hg) w m a' b'
  refine ⟨Formalism.REAL.smooth_on_group_congr (Formalism.REAL.smooth_lie_derivative a' b' hm.1) e, fun wd => ?_⟩
  obtain ⟨C, hC⟩ := hm.2 (wd ++ [(a', b')])
  refine ⟨C, fun g hg => ?_⟩
  have h3 := eword_append_Eab ε (coefX σ x₀ w (m : H)) (a', b') wd
  rw [← tmA_eword_congr e wd g hg, h3]
  exact hC g hg
end ReciprocityTheory.ChartRestriction.DS.Lap
