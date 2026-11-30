-- Prove2me | solution 1 for pinch_blockProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:07.896225+00:00
-- url     : https://prove2.me/submissions/5c46f588-8e49-4091-bb6a-3945bae751b0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f6.hex_86.Thm_blockProj_blockProj
public import Theorems.hex_7e.hex_0e.Thm_pinch_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
theorem _root_.solution (D : F →ₗ[ℂ] F) {w : ℝ} (hw : w ∈ Finset.univ.image (hT.eigenvalues hn))
    (x : F) : pinch hT hn D (blockProj hT hn w x) =
      blockProj hT hn w (D (blockProj hT hn w x)) := by
  rw [pinch_apply, Finset.sum_eq_single w]
  · rw [blockProj_blockProj, if_pos rfl]
  · intro v _ hv
    rw [blockProj_blockProj, if_neg hv, map_zero, map_zero]
  · intro h; exact absurd hw h
