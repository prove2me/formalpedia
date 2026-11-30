-- Prove2me | solution 1 for PI.PolynomialProperness.GN.zhat_norm_linear_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:19:10.448129+00:00
-- url     : https://prove2.me/submissions/4c4f0fce-dd31-4dcb-ace6-b60c80d906b9

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_d0.hex_5a.Thm_PI_PolynomialProperness_GN_gN_hpk_mul
import Theorems.hex_08.hex_6c.Thm_PI_PolynomialProperness_GN_entry_le_gN
import Theorems.hex_a4.hex_02.Thm_PI_PolynomialProperness_GN_mx_le_iff
import Theorems.hex_58.hex_98.Thm_PI_PolynomialProperness_GN_dot_bound
import Theorems.hex_3a.hex_2e.Thm_PI_PolynomialProperness_GN_fvec_sum_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.GN
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace PI.PolynomialProperness.GN
theorem _root_.solution : C2.ZhatBound := by
  intro k r z z'
  refine ⟨(1 + ∑ i, ‖z i‖) * (1 + ∑ i, ‖z' i‖), fun g => ?_⟩
  have hz : 0 ≤ ∑ i, ‖z i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hz' : 0 ≤ ∑ i, ‖z' i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC : 0 ≤ (1 + ∑ i, ‖z i‖) * (1 + ∑ i, ‖z' i‖) * B.gN g := by
    have := gN_nonneg g; positivity
  refine (mx_le_iff _ hC).2 fun a b => ?_
  show ‖herm (Hpk k r) (g *ᵥ fvec k r z' b) (fvec k r z a)‖ ≤ _
  unfold herm
  rw [mulVec_mulVec]
  have hE : ∀ i j, ‖(Hpk k r * g) i j‖ ≤ B.gN g := by
    intro i j; rw [← gN_hpk_mul g]; exact entry_le_gN _ i j
  refine (dot_bound _ _ _ hE).trans ?_
  have h1 := fvec_sum_le k r z a
  have h2 := fvec_sum_le k r z' b
  have h3 : 0 ≤ ∑ i, ‖fvec k r z a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : 0 ≤ ∑ i, ‖fvec k r z' b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h5 := gN_nonneg g
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h4 (by linarith)) h5
end PI.PolynomialProperness.GN
