-- Prove2me | Theorems.hex_09.hex_03.Thm_PolyaBridge_CoerciveForm_form_self_pos
-- name    : PolyaBridge.CoerciveForm.form_self_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:35.342502+00:00
-- url     : https://prove2.me/theorems/09039ad4-2a2e-46c2-9ef9-5431ad31bf7b
-- title:
--   Coercive Form: form self pos
-- statement:
--   The Coercive Form construction uses the form self pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5073-L5076
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5073-L5076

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
omit [CompleteSpace V]

theorem PolyaBridge.CoerciveForm.form_self_pos (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : V) (hu : u ≠ 0) : 0 < B u u := by sorry
