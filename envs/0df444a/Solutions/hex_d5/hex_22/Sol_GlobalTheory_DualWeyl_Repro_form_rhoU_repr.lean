-- Prove2me | solution 1 for GlobalTheory.DualWeyl.Repro.form_rhoU_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:15:49.101419+00:00
-- url     : https://prove2.me/submissions/56b3a29a-d8bf-41a9-8d26-201e06b69e12

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
import Theorems.hex_83.hex_b3.Thm_GlobalTheory_DualWeyl_evalAt_rho
import Theorems.hex_a4.hex_ed.Thm_GlobalTheory_DualWeyl_form_rhoU
import Theorems.hex_65.hex_19.Thm_GlobalTheory_DualWeyl_rhoU_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.DualWeyl GlobalTheory.DualWeyl.Repro
variable {N : ℕ} {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl.Repro
theorem _root_.solution {k : nabla la ℂ} (hk : ∀ f : nabla la ℂ, form la f.1 k.1 = evalAt 1 f.1)
    (u : UN N) (f : nabla la ℂ) :
    form la f.1 (rhoU la u⁻¹ k : Pol N ℂ) = evalAt u.1ᵀ f.1 := by
  rw [← form_rhoU u, Representation.self_inv_apply, hk, rhoU_apply, evalAt_rho, Matrix.mul_one]
end GlobalTheory.DualWeyl.Repro
