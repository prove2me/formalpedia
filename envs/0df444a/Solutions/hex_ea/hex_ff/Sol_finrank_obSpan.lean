-- Prove2me | solution 1 for finrank_obSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:05:58.242629+00:00
-- url     : https://prove2.me/submissions/c1d992d3-3dc2-46e3-852f-15aed33ce6df

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ F) (s : Finset ι) :
    finrank ℂ (obSpan u s) = s.card := by
  unfold obSpan
  rw [Set.image_eq_range, finrank_span_eq_card]
  · simp
  · exact (u.orthonormal.linearIndependent).comp _ Subtype.val_injective
