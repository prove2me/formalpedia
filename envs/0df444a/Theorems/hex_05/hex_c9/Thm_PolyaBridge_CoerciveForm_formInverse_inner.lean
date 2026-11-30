-- Prove2me | Theorems.hex_05.hex_c9.Thm_PolyaBridge_CoerciveForm_formInverse_inner
-- name    : PolyaBridge.CoerciveForm.formInverse_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:51.116222+00:00
-- url     : https://prove2.me/theorems/05c91c4f-c871-5b16-bedd-0cfe681f667e
-- title:
--   Coercive Form: form Inverse inner
-- statement:
--   The Coercive Form construction uses the form Inverse inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5051-L5054
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5051-L5054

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

theorem PolyaBridge.CoerciveForm.formInverse_inner (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (f g : H) :
    ⟪formInverse J B hB f, g⟫_ℝ = B (solution J B hB g) (solution J B hB f) := by sorry
