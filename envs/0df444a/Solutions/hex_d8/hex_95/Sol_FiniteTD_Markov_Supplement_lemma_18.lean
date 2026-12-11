-- Prove2me | solution 1 for FiniteTD.Markov.Supplement.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:52:02.724048+00:00
-- url     : https://prove2.me/submissions/46aa9054-405c-4fb1-985b-2aa66afd3f94

import Theorems.hex_08.hex_7d.Thm_FiniteTD_Markov_Supplement_lemma_16
import Theorems.hex_72.hex_e9.Thm_FiniteTD_Markov_Supplement_lemma_17

open FiniteTD.Markov FiniteTD.Markov.Supplement
open scoped InnerProductSpace

private theorem projBall_norm_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin d)) : ‖projBall R x‖ ≤ R := by
  unfold projBall
  split_ifs with hx
  · exact hx
  · have hxpos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hxpos.le),
      div_mul_cancel₀ _ hxpos.ne']

private theorem projBall_dist_sq_le {d : ℕ} {R : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ R) :
    ‖x - projBall R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  unfold projBall
  split_ifs with hy
  · rfl
  · have hR : 0 ≤ R := (norm_nonneg x).trans hx
    have hypos : 0 < ‖y‖ := hR.trans_lt (lt_of_not_ge hy)
    let c : ℝ := R / ‖y‖
    have hc0 : 0 ≤ c := div_nonneg hR hypos.le
    have hc1 : c ≤ 1 := (div_le_one hypos).2 (lt_of_not_ge hy).le
    have hcR : c * ‖y‖ = R := div_mul_cancel₀ _ hypos.ne'
    have hinner : ⟪x, y⟫_ℝ ≤ c * ‖y‖ ^ 2 := by
      calc
        ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        _ ≤ R * ‖y‖ := mul_le_mul_of_nonneg_right hx hypos.le
        _ = c * ‖y‖ ^ 2 := by rw [← hcR]; ring
    change ‖x - c • y‖ ^ 2 ≤ ‖x - y‖ ^ 2
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc0]
    have hgap : 0 ≤ (1 - c) * ((1 - c) * ‖y‖ ^ 2 +
        2 * (c * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ)) := by
      exact mul_nonneg (sub_nonneg.mpr hc1)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg _))
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hinner)))
    linarith only [hgap]

theorem solution {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (P : S → S → ℝ) (π : S → ℝ) (Rw : S → S → ℝ) (rmax γ lam : ℝ)
    (φ : S → EuclideanSpace ℝ (Fin d)) (ω R : ℝ) (α : ℕ → ℝ)
    (θstar θ0 : EuclideanSpace ℝ (Fin d))
    (hP : IsStochastic P) (hπ : IsStationaryDist P π) (hRw : ∀ s s', |Rw s s'| ≤ rmax)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hφ : ∀ s, ‖φ s‖ ≤ 1) (hω : IsMinEig π φ ω) (hω0 : 0 < ω)
    (hfix : valFn φ θstar = projD π φ (Tlam P γ lam Rw (valFn φ θstar)))
    (hR : ‖θstar‖ ≤ R) (hθ0 : ‖θ0‖ ≤ R) (hα : ∀ t, 0 ≤ α t) :
    ∀ (w : ℕ → S) (t : ℕ),
      ‖θstar - ptdLam γ lam Rw φ R α θ0 w (t + 1)‖ ^ 2 ≤
        ‖θstar - ptdLam γ lam Rw φ R α θ0 w t‖ ^ 2
          - 2 * α t * (1 - kappa γ lam) * dNormSq π φ (θstar - ptdLam γ lam Rw φ R α θ0 w t)
          + 2 * α t * zetaLam π P γ lam Rw φ θstar (ptdLam γ lam Rw φ R α θ0 w t)
              (traceN φ (γ * lam) w t) (w t) (w (t + 1))
          + α t ^ 2 * ((rmax + 2 * R) / (1 - γ * lam)) ^ 2 := by
  intro w t
  let θ := ptdLam γ lam Rw φ R α θ0 w t
  let e := θstar - θ
  let z := traceN φ (γ * lam) w t
  let u := tdErr γ Rw φ θ (w t) (w (t + 1)) • z
  let B := (rmax + 2 * R) / (1 - γ * lam)
  have hR0 : 0 ≤ R := (norm_nonneg θstar).trans hR
  have hθ : ‖θ‖ ≤ R := by
    cases t with
    | zero => exact hθ0
    | succ n =>
        change ‖ptdLam γ lam Rw φ R α θ0 w (n + 1)‖ ≤ R
        rw [ptdLam]
        exact projBall_norm_le hR0 _
  have hu : ‖u‖ ≤ B :=
    (lemma_17 P π Rw rmax γ lam φ R hP hπ hRw hγ0 hγ1 hlam0 hlam1 hφ θ hθ).1 w t
  have hmean : (1 - kappa γ lam) * dNormSq π φ e ≤ ⟪e, xbar π P γ lam Rw φ θ⟫_ℝ :=
    lemma_16 P π Rw γ lam φ ω θstar hP hπ hγ0 hγ1 hlam0 hlam1 hω hω0 hfix θ
  have hζ : zetaLam π P γ lam Rw φ θstar θ z (w t) (w (t + 1)) =
      ⟪e, xbar π P γ lam Rw φ θ⟫_ℝ - ⟪e, u⟫_ℝ := by
    have he : θ - θstar = -e := by dsimp [e]; abel
    change ⟪u - xbar π P γ lam Rw φ θ, θ - θstar⟫_ℝ = _
    rw [he, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_comm u e,
      real_inner_comm (xbar π P γ lam Rw φ θ) e]
    ring
  have hstep : ‖θstar - (θ + α t • u)‖ ^ 2 =
      ‖e‖ ^ 2 - 2 * α t * ⟪e, u⟫_ℝ + α t ^ 2 * ‖u‖ ^ 2 := by
    rw [← sub_sub, ← show e = θstar - θ from rfl, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα t)]
    ring
  have hsq : ‖u‖ ^ 2 ≤ B ^ 2 := by gcongr
  change ‖θstar - projBall R (θ + α t • u)‖ ^ 2 ≤
    ‖e‖ ^ 2 - 2 * α t * (1 - kappa γ lam) * dNormSq π φ e +
      2 * α t * zetaLam π P γ lam Rw φ θstar θ z (w t) (w (t + 1)) + α t ^ 2 * B ^ 2
  refine (projBall_dist_sq_le θstar _ hR).trans ?_
  rw [hstep, hζ]
  have hmean' := mul_le_mul_of_nonneg_left hmean (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hα t))
  have hsq' := mul_le_mul_of_nonneg_left hsq (sq_nonneg (α t))
  linarith only [hmean', hsq']
