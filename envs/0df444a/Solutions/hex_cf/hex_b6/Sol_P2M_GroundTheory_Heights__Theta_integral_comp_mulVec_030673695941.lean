-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_integral_comp_mulVec_030673695941
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:08:06.625142+00:00
-- url     : https://prove2.me/submissions/b4770ceb-7f8f-41eb-ac31-aa614116b59d

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Theorems.hex_1d.hex_14.Thm_P2M_GroundTheory_Heights__Theta_integral_comp_linearEquiv_334dffea2e8c
import Theorems.hex_7b.hex_c0.Thm_GroundTheory_Automorphic_Measures_det_glEquiv
import Theorems.hex_b0.hex_0e.Thm_GroundTheory_Automorphic_Measures_glEquiv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution {P : Matrix ι ι F} (hP : P.det ≠ 0) (g : (ι → F) → ℂ) :
    ∫ x, g (P *ᵥ x) ∂selfDualPi ι ψ =
      (((modulus P.det)⁻¹ : ℝ≥0) : ℝ) * ∫ x, g x ∂selfDualPi ι ψ := by
  set G := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
  have h1 : ∀ x, GroundTheory.Automorphic.Measures.glEquiv G x = P *ᵥ x := fun x =>
    GroundTheory.Automorphic.Measures.glEquiv_apply G x
  have h2 : (LinearEquiv.det (GroundTheory.Automorphic.Measures.glEquiv G) : F) = P.det := by
    rw [GroundTheory.Automorphic.Measures.det_glEquiv]
    rfl
  have := integral_comp_linearEquiv (ψ := ψ) (GroundTheory.Automorphic.Measures.glEquiv G) g
  simp_rw [h1, h2] at this
  exact this
end GroundTheory.Heights₂.Theta
