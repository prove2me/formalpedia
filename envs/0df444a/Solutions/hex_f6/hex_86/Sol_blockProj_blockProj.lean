-- Prove2me | solution 1 for blockProj_blockProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:21.623045+00:00
-- url     : https://prove2.me/submissions/fcb2f99e-b204-41c4-853d-ca51ff0f52b2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_0e.hex_4b.Thm_ob_ext
public import Theorems.hex_96.hex_3a.Thm_inner_blockProj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
theorem _root_.solution (v w : ℝ) (x : F) :
    blockProj hT hn v (blockProj hT hn w x) = if v = w then blockProj hT hn v x else 0 := by
  refine ob_ext (hT.eigenvectorBasis hn) fun j => ?_
  rw [inner_blockProj, inner_blockProj]
  split_ifs with h1 h2 h3 h3 <;> simp_all [inner_blockProj]
