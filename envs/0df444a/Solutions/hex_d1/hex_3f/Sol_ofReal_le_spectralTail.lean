-- Prove2me | solution 1 for ofReal_le_spectralTail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:03.864339+00:00
-- url     : https://prove2.me/submissions/faf890b7-4646-4955-8867-427e4d77cb55

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_de.hex_e7.Thm_kyFan_le_mul_norm
public import Theorems.hex_f8.hex_1c.Thm_exists_unit_orthogonal
public import Theorems.hex_81.hex_a2.Thm_orthonormal_cons

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {m : ℕ} {A : E →L[ℂ] E} {V : Submodule ℂ E}
    [FiniteDimensional ℂ V] (hV : m < Module.finrank ℂ V) {δ : ℝ}
    (hδ : ∀ z ∈ V, ‖z‖ = 1 → δ ≤ RCLike.re ⟪z, A z⟫_ℂ) :
    ENNReal.ofReal δ ≤ spectralTail m A := by
  have key : ∀ (n : ℕ), n ≤ m → ∀ v : Fin n → E, Orthonormal ℂ v →
      diagSum A v + ENNReal.ofReal δ ≤ posTrace A := by
    intro n hn v hv
    obtain ⟨z, hzV, hz1, hzv⟩ := exists_unit_orthogonal (lt_of_le_of_lt hn hV) v
    have hon := orthonormal_cons hv hz1 hzv
    refine le_trans ?_ (le_iSup_of_le (n + 1) (le_iSup_of_le _ (le_iSup_of_le hon le_rfl)))
    unfold diagSum
    rw [Fin.sum_univ_succ, add_comm]
    simp only [Fin.cons_zero, Fin.cons_succ]
    gcongr
    exact hδ z hzV hz1
  have hfin : kyFan m A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (kyFan_le_mul_norm m A)
  have hδP : ENNReal.ofReal δ ≤ posTrace A := by
    have := key 0 (Nat.zero_le _) Fin.elim0 (by simp [Orthonormal])
    simpa [diagSum] using this
  have hle : kyFan m A ≤ posTrace A - ENNReal.ofReal δ := by
    refine iSup_le fun n => iSup_le fun hn => iSup_le fun v => iSup_le fun hv => ?_
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (key n hn v hv)
  unfold spectralTail
  refine ENNReal.le_sub_of_add_le_left hfin ?_
  calc kyFan m A + ENNReal.ofReal δ ≤ (posTrace A - ENNReal.ofReal δ) + ENNReal.ofReal δ := by
        gcongr
    _ = posTrace A := tsub_add_cancel_of_le hδP
