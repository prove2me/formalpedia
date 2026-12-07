-- Prove2me | solution 3 for NewtonianLipschitz.physicalNewtonianAcceleration_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:24.303475+00:00
-- url     : https://prove2.me/submissions/f5d8a69c-b08a-407d-ab27-ecc977ca12a2

module
public import Definitions.hex_f7.hex_0f.Def_NewtonianLipschitz_Field
public import Definitions.hex_53.hex_33.Def_NewtonianLipschitz_Smoothness
set_option autoImplicit true
@[expose] public section
public section
open scoped NNReal Topology InnerProductSpace
open NewtonianLipschitz
theorem solution (μ : ℝ) (q : PhysicalVec3) :
    physicalNewtonianAcceleration μ q = (-(μ) / ‖q‖ ^ 3) • q := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
