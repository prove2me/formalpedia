-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_denseRange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:39.423123+00:00
-- url     : https://prove2.me/submissions/143590a3-95df-46da-826b-0aca65a763f6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_0c.hex_07.Thm_PolyaBridge_InverseOperator_denseRange_of_symmetric_injective
public import Theorems.hex_87.hex_4d.Thm_PolyaBridge_CoerciveForm_formInverse_symmetric
public import Theorems.hex_77.hex_cd.Thm_PolyaBridge_CoerciveForm_formInverse_injective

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
    (hBsym : ∀ u v, B u v = B v u) : DenseRange (formInverse J B hB) :=
  InverseOperator.denseRange_of_symmetric_injective _
    (formInverse_symmetric J B hB hBsym) (formInverse_injective J hJdense B hB)
end PolyaBridge.CoerciveForm
