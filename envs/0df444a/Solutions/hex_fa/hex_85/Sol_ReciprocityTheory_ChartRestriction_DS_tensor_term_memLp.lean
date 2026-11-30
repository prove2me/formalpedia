-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tensor_term_memLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:41.874352+00:00
-- url     : https://prove2.me/submissions/777f8b15-5d52-4a63-9a4e-a987fb219c6c

import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_c4.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ContinuousUnitaryMatrix
import Theorems.hex_46.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_norm_tensor_phi_le_sqrt_hs
import Theorems.hex_e8.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_rep_orbit
import Theorems.hex_d5.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_tensor_phi
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {S : Submodule ℂ D}
    (hW : ∀ v ∈ S, ∀ w ∈ S, MemLp (fun g : Formalism.REAL.UJ ε =>
      ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) * inner ℂ ((w : D) : H) (σ (Formalism.MainNotions.S.umat g) ((v : D) : H)))
      2 (Formalism.REAL.muG ε)) (dual : Bool) {w v : D} (hw : w ∈ S) (hv : v ∈ S) (c d : Fin n) :
    MemLp (fun g : Formalism.REAL.UJ ε =>
      oa1Phi dual (Formalism.MainNotions.S.umat g) c d * inner ℂ ((w : D) : H) (σ (Formalism.MainNotions.S.umat g) ((v : D) : H)))
      2 (Formalism.REAL.muG ε) := by
  refine MemLp.of_le (hW v hv w hw) ?_ (Filter.Eventually.of_forall fun g => ?_)
  · exact ((continuous_tensor_phi dual c d).mul (continuous_const.inner (continuous_rep_orbit hσ _))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (norm_tensor_phi_le_sqrt_hs (show inUJ ε (Formalism.MainNotions.S.umat g) from g.2) dual c d) (norm_nonneg _)
end ReciprocityTheory.ChartRestriction.DS
