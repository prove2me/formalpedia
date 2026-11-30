-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.exp_entry_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:26:39.470419+00:00
-- url     : https://prove2.me/submissions/e74a86f8-d384-4399-bef5-354325617326

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_8d.hex_94.Thm_Formalism_MainNotions_GrowthW_ExpUp_pow_entry_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.GrowthW.ExpUp
theorem _root_.solution {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) (i j : Fin m) :
    (NormedSpace.exp X) i j = ∑ n ∈ range (m + 1 + 1), ((n.factorial : ℂ)⁻¹) * (X ^ n) i j := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * (X ^ n) i j) ((NormedSpace.exp X) i j) :=
    L.hasSum h
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * (X ^ n) i j)
      (∑ n ∈ range (m + 1 + 1), ((n.factorial : ℂ)⁻¹) * (X ^ n) i j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_range] at hn
    have hj := j.isLt
    rw [pow_entry_zero hX n i j (by omega), mul_zero]
  exact h1.unique h2
end Formalism.MainNotions.GrowthW.ExpUp
