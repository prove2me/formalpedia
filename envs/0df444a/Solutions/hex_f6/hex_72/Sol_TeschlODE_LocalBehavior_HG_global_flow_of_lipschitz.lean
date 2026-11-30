-- Prove2me | solution 1 for TeschlODE.LocalBehavior.HG.global_flow_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:22:11.993513+00:00
-- url     : https://prove2.me/submissions/a6b406c0-9a38-4818-8487-a1fe8e49cfaf

import Mathlib
import Theorems.hex_65.hex_9c.Thm_TeschlODE_IVP_global_existence_linear_growth
import Theorems.hex_d1.hex_c5.Thm_TeschlODE_IVP_picard_lindelof

open scoped NNReal

theorem solution {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (K : ℝ≥0) (hF : LipschitzWith K F) :
    ∃ ψ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), (∀ x, ψ 0 x = x) ∧
      ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t := by
  set e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  set f2 : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q => e.symm (F (e q.2))
  have hc : Continuous f2 :=
    e.symm.continuous.comp (hF.continuous.comp (e.continuous.comp continuous_snd))
  have hlip : TeschlODE.IVP.LocallyLipschitzSecond Set.univ f2 := by
    intro V _ _
    refine ⟨‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * K *
      ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖, fun t x y _ _ => ?_⟩
    simp only [f2]
    rw [← map_sub]
    calc ‖e.symm (F (e x) - F (e y))‖
        ≤ ‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖F (e x) - F (e y)‖ :=
          (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm _
      _ ≤ ‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * (K * ‖e x - e y‖) := by
          gcongr; rw [← dist_eq_norm, ← dist_eq_norm]; exact hF.dist_le_mul _ _
      _ ≤ ‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * (K *
            (‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖ * ‖x - y‖)) := by
          gcongr; rw [← map_sub]
          exact (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).le_opNorm _
      _ = _ := by ring
  have hgrowth : ∀ T : ℝ, 0 < T → ∃ M L : ℝ, ∀ t ∈ Set.Icc (-T) T,
      ∀ x : EuclideanSpace ℝ (Fin n), ‖f2 (t, x)‖ ≤ M + L * ‖x‖ := by
    intro T _
    set a := ‖(e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
    set b := ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖
    refine ⟨a * ‖F 0‖, a * K * b, fun t _ x => ?_⟩
    simp only [f2]
    have h1 : ‖F (e x)‖ ≤ ‖F 0‖ + K * (b * ‖x‖) := by
      have := hF.dist_le_mul (e x) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
      have h2 : ‖e x‖ ≤ b * ‖x‖ := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).le_opNorm _
      have h3 := norm_le_norm_add_norm_sub' (F (e x)) (F 0)
      have : (K : ℝ) * ‖e x‖ ≤ K * (b * ‖x‖) := mul_le_mul_of_nonneg_left h2 K.2
      linarith [norm_sub_rev (F (e x)) (F 0)]
    calc ‖e.symm (F (e x))‖ ≤ a * ‖F (e x)‖ :=
          (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm _
      _ ≤ a * (‖F 0‖ + K * (b * ‖x‖)) := by gcongr
      _ = a * ‖F 0‖ + a * K * b * ‖x‖ := by ring
  have key : ∀ x0 : Fin n → ℝ, ∃ γ : ℝ → (Fin n → ℝ), γ 0 = x0 ∧
      ∀ t, HasDerivAt γ (F (γ t)) t := by
    intro x0
    obtain ⟨⟨ε, hε, x, hx0, hx⟩, -⟩ := TeschlODE.IVP.picard_lindelof Set.univ isOpen_univ f2
      hc.continuousOn 0 (e.symm x0) trivial hlip
    obtain ⟨ψ2, hψ2, heq⟩ := TeschlODE.IVP.global_existence_linear_growth f2 hc hgrowth 0
      (e.symm x0) (Set.Ioo (0 - ε) (0 + ε)) isOpen_Ioo Set.ordConnected_Ioo (by simp [hε]) x hx hx0
    refine ⟨fun t => e (ψ2 t), ?_, fun t => ?_⟩
    · simp only
      rw [heq (by simp [hε]), hx0, ContinuousLinearEquiv.apply_symm_apply]
    · have h1 : HasDerivAt ψ2 (f2 (t, ψ2 t)) t := (hψ2 t trivial).2.hasDerivAt Filter.univ_mem
      have := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t h1
      simpa [f2, Function.comp_def] using this
  choose γ hγ0 hγ using key
  exact ⟨fun t x => γ x t, hγ0, fun x t => hγ x t⟩
