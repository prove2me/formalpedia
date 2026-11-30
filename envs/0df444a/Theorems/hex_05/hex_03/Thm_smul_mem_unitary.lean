-- Prove2me | Theorems.hex_05.hex_03.Thm_smul_mem_unitary
-- name    : smul_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:04.116367+00:00
-- url     : https://prove2.me/theorems/050306f9-b448-5d5e-9598-68dcc43f05be
-- title:
--   smul mem unitary: smul mem unitary
-- statement:
--   The smul mem unitary construction uses the smul mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4820-L4826
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4820-L4826

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem smul_mem_unitary {c : ℂ} (hc : star c * c = 1) {V : F →L[ℂ] F}
    (hV : V ∈ unitary (F →L[ℂ] F)) : c • V ∈ unitary (F →L[ℂ] F) := by sorry
