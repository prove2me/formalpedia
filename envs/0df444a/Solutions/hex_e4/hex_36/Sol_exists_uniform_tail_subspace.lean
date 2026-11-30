-- Prove2me | solution 1 for exists_uniform_tail_subspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:18.359251+00:00
-- url     : https://prove2.me/submissions/f4adb3c8-7fd2-4fbb-94c8-659bb572be8f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_6d.hex_8b.Thm_re_inner_le_norm_mul_sq
public import Theorems.hex_3f.hex_8c.Thm_exists_tail_subspace

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {L : ℝ → E →L[ℂ] E} {b : ℝ}
    (hLc : ContinuousOn L (Icc 0 b)) (hLp : ∀ t ∈ Icc 0 b, IsPosTraceClass (L t))
    (X₀ : Submodule ℂ E) [FiniteDimensional ℂ X₀] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Submodule ℂ E, FiniteDimensional ℂ K ∧ X₀ ≤ K ∧
      ∀ t ∈ Icc 0 b, ∀ y ∈ Kᗮ, RCLike.re ⟪y, L t y⟫_ℂ ≤ ε * ‖y‖ ^ 2 := by
  classical
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hLc) (ε / 2) (half_pos hε)
  obtain ⟨T, hTsub, hTfin, hcover⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := 0) (b := b)) hδ
  have hW : ∀ τ, ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧
      (τ ∈ Icc 0 b → ∀ y ∈ Wᗮ, RCLike.re ⟪y, L τ y⟫_ℂ ≤ ε / 2 * ‖y‖ ^ 2) := by
    intro τ
    by_cases hτ : τ ∈ Icc 0 b
    · obtain ⟨W, hW1, hW2⟩ := exists_tail_subspace (hLp τ hτ) (half_pos hε)
      exact ⟨W, hW1, fun _ => hW2⟩
    · exact ⟨⊥, inferInstance, fun h => absurd h hτ⟩
  choose W hWfin hWtail using hW
  set K : Submodule ℂ E := X₀ ⊔ hTfin.toFinset.sup W with hK
  haveI : ∀ τ, FiniteDimensional ℂ (W τ) := hWfin
  have hKfin : FiniteDimensional ℂ K := by
    rw [hK]; infer_instance
  refine ⟨K, hKfin, le_sup_left, fun t ht y hy => ?_⟩
  obtain ⟨τ, hτT, htτ⟩ := mem_iUnion₂.1 (hcover ht)
  have hτ : τ ∈ Icc 0 b := hTsub hτT
  have hWK : W τ ≤ K :=
    le_sup_of_le_right (Finset.le_sup (f := W) (hTfin.mem_toFinset.2 hτT))
  have hyW : y ∈ (W τ)ᗮ := Submodule.orthogonal_le hWK hy
  have h1 := hWtail τ hτ y hyW
  have h2 : ‖L t - L τ‖ < ε / 2 := by
    have := hunif t ht τ hτ (by rwa [mem_ball] at htτ)
    rwa [dist_eq_norm] at this
  have h3 : RCLike.re ⟪y, (L t - L τ) y⟫_ℂ ≤ ‖L t - L τ‖ * ‖y‖ ^ 2 :=
    re_inner_le_norm_mul_sq _ _
  have h4 : RCLike.re ⟪y, L t y⟫_ℂ = RCLike.re ⟪y, L τ y⟫_ℂ + RCLike.re ⟪y, (L t - L τ) y⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub]; ring
  rw [h4]
  have : ‖L t - L τ‖ * ‖y‖ ^ 2 ≤ ε / 2 * ‖y‖ ^ 2 := by gcongr
  linarith
