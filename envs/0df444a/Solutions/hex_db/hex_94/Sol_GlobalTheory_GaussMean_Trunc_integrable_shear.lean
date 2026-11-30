-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.integrable_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:55.134583+00:00
-- url     : https://prove2.me/submissions/3cbe8ce9-c45b-4196-9ed6-69db07e9219b

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_GaussMean_Trunc_measurePreserving_sgn
import Theorems.hex_6e.hex_be.Thm_GlobalTheory_GaussMean_Trunc_integrable_prodFun
import Theorems.hex_46.hex_48.Thm_GlobalTheory_GaussMean_Trunc_integrable_cut
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_GaussMean_Density_continuous_qEps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc h0 h1
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (s : Bool) : Integrable (fun p : (Fin n → ℂ) × ℝ =>
    prodFun g p.1 * (Set.Ioi (0 : ℝ)).indicator g (sgn ℝ s * (p.2 - qEps ε p.1))) (volume.prod volume) := by
  have hq := continuous_qEps ε
  have hp : MeasurePreserving (fun p : (Fin n → ℂ) × ℝ => (id p.1, sgn ℝ s * (p.2 - qEps ε p.1)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun y t => sgn ℝ s * (t - qEps ε y))
      (by apply Continuous.measurable; unfold Function.uncurry; fun_prop)
      (Filter.Eventually.of_forall fun y => (measurePreserving_sgn s _).map_eq)
  exact hp.integrable_comp_of_integrable ((integrable_prodFun hc h0 h1 n).mul_prod (integrable_cut hc h0 h1))
end GlobalTheory.GaussMean.Trunc
