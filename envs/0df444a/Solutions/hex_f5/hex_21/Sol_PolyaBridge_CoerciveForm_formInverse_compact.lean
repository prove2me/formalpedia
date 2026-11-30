-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:06.105394+00:00
-- url     : https://prove2.me/submissions/6762784d-d989-434a-8fb4-efed1fafb953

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
theorem _root_.solution (J : V →L[ℝ] H) (hJcompact : IsCompactOperator J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    IsCompactOperator (formInverse J B hB) :=
  hJcompact.comp_clm (PolyaBridge.CoerciveForm.solution J B hB)
end PolyaBridge.CoerciveForm
