-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.form_equation_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:07:06.622118+00:00
-- url     : https://prove2.me/submissions/df3058de-b2ce-4e1e-ac59-a4c4127e4e2f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4c.hex_54.Thm_PolyaBridge_CoerciveForm_solution_form

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : V) (f : H) :
    (∀ v : V, B u v = ⟪f, J v⟫_ℝ) ↔ u = solution J B hB f := by
  constructor
  · intro hu
    apply hB.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro v
    rw [hB.continuousLinearEquivOfBilin_apply,
      hB.continuousLinearEquivOfBilin_apply]
    exact (hu v).trans (solution_form J B hB f v).symm
  · rintro rfl
    exact solution_form J B hB f
end PolyaBridge.CoerciveForm
