-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.associatedOperator_selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:36.474957+00:00
-- url     : https://prove2.me/submissions/21435510-2751-46de-9e61-5eabb826823a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_8c.hex_fc.Thm_PolyaBridge_InverseOperator_selfAdjoint
public import Theorems.hex_87.hex_4d.Thm_PolyaBridge_CoerciveForm_formInverse_symmetric
public import Theorems.hex_77.hex_cd.Thm_PolyaBridge_CoerciveForm_formInverse_injective
public import Theorems.hex_c9.hex_33.Thm_PolyaBridge_CoerciveForm_formInverse_denseRange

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
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hBsym : ∀ u v, B u v = B v u) : IsSelfAdjoint (associatedOperator J B hB) :=
  InverseOperator.selfAdjoint _ (formInverse_injective J hJdense B hB)
    (formInverse_symmetric J B hB hBsym) (formInverse_denseRange J hJdense B hB hBsym)
end PolyaBridge.CoerciveForm
