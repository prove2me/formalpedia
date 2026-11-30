-- Prove2me | solution 1 for kyFan_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:00.523298+00:00
-- url     : https://prove2.me/submissions/c29cf382-6020-430c-9fe4-69ce911aad4e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c0.hex_b4.Thm_diagSum_conj
public import Theorems.hex_75.hex_b8.Thm_orthonormal_star_comp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m (M * A * star M) ≤ kyFan m A := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun v => iSup_le fun hv => ?_
  rw [diagSum_conj]
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le _
    (le_iSup_of_le (orthonormal_star_comp hM hv) le_rfl)))
