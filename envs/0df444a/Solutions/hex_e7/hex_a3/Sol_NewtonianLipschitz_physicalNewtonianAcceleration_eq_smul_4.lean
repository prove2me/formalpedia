-- Prove2me | solution 4 for NewtonianLipschitz.physicalNewtonianAcceleration_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:53:19.663621+00:00
-- url     : https://prove2.me/submissions/b34ae297-7f91-4a70-ab8e-cb213b9d5ae8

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold physicalNewtonianAcceleration; first | rfl | ring | abel | norm_num | simp_all | grind)
