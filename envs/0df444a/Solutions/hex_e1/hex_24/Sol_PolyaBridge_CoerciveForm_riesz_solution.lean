-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.riesz_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:59:26.23271+00:00
-- url     : https://prove2.me/submissions/5921ec3b-f5e2-41ce-920b-fbccc479d838

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
    (hB : IsCoercive B) (f : H) :
    hB.continuousLinearEquivOfBilin (solution J B hB f) =
      ContinuousLinearMap.adjoint J f := by
  exact hB.continuousLinearEquivOfBilin.apply_symm_apply _
end PolyaBridge.CoerciveForm
