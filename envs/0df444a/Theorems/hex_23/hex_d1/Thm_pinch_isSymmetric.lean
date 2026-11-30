-- Prove2me | Theorems.hex_23.hex_d1.Thm_pinch_isSymmetric
-- name    : pinch_isSymmetric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:41.876686+00:00
-- url     : https://prove2.me/theorems/23d18fe8-8d13-5c25-8d34-a523770bff6d
-- title:
--   pinch is Symmetric: pinch is Symmetric
-- statement:
--   The pinch is Symmetric construction uses the pinch is Symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4062-L4066
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4062-L4066

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)

theorem pinch_isSymmetric {D : F →ₗ[ℂ] F} (hD : D.IsSymmetric) : (pinch hT hn D).IsSymmetric := by sorry
