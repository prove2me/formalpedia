-- Prove2me | solution 1 for inner_apply_sq_le_of_psd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:38.767233+00:00
-- url     : https://prove2.me/submissions/d74485c3-905e-471d-bcb6-44f595c08e6b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]
theorem _root_.solution {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x y : H) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have h : ∀ s : ℝ, 0 ≤ ⟪T y, y⟫_ℝ * (s * s) + 2 * ⟪T x, y⟫_ℝ * s + ⟪T x, x⟫_ℝ := by
    intro s
    have := hp (x + s • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at this
    have e : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by rw [hs, real_inner_comm]
    rw [e] at this
    nlinarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith
