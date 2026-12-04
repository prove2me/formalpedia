-- Prove2me | Theorems.hex_3a.hex_96.Thm_InvariantEKF_kalman_block_lyapunov_contraction
-- name    : InvariantEKF.kalman_block_lyapunov_contraction
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-03T18:11:49.401399+00:00
-- url     : https://prove2.me/theorems/3a96c111-91ae-5b34-843a-b4e621282ac1
-- title:
--   Discrete Lyapunov monotonicity and (M+1)-step contraction for bounded Kalman Riccati runs
-- statement:
--   Under the Deyst--Price observability and controllability conditions with horizon $M \ge 1$ and intra-step transition bound $(\Phi_s^t)^T \Phi_s^t \preceq c I$, fix any positive covariance bounds $0 < \gamma_{\min}, \gamma_{\max}$. Then there exists a uniform contraction factor $\rho \in [0, 1)$ — independent of $t_0 \ge 0$, $P_0$, $k \ge \lfloor t_0 / \Delta t \rfloor$, and the perturbed tuning matrices $Q_{\mathrm{est}}, N_{\mathrm{est}}$ — such that on any block of $M+1$ consecutive steps $j \in [k, k+M]$ where $Q_{\mathrm{est}}, N_{\mathrm{est}}$ are factor-$2$ comparable to $Q_{\mathrm{true}}, N_{\mathrm{true}}$ and the Riccati prior/posterior covariances satisfy $\gamma_{\min} I \preceq P \preceq \gamma_{\max} I$:
--
--   1. **Single-step Lyapunov non-increase:** For every $j \in [k, k+M]$ and $u \in \mathbb{R}^d$, the linearized propagate-and-update map $u' = (I - L_{j+1} H)\Phi_{a_j}^{t_{j+1}} u$ satisfies
--   $$(u')^T (P_{j+1}^+)^{-1} u' \le u^T (P_j^+)^{-1} u.$$
--   2. **Strict $(M+1)$-step block contraction:** Every linear error trajectory $y_{j+1} = (I - L_{j+1} H)\Phi_{a_j}^{t_{j+1}} y_j$ ($j = k, \dots, k+M$) satisfies
--   $$y_{k+M+1}^T (P_{k+M+1}^+)^{-1} y_{k+M+1} \le \rho\, y_k^T (P_k^+)^{-1} y_k.$$
-- source:
--   Barrau and Bonnabel, The invariant extended Kalman filter as a stable observer, arXiv:1410.1465v4 (2015), Appendix C, Section C.2 eqs. (47)-(48) and Lemma 7, pp. 27-30; Deyst and Price (1968)

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem kalman_block_lyapunov_contraction {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hPhi : IsTransitionMatrix A Phi) (H : Matrix ι (Fin d) ℝ)
    (Q_true : ℝ → Matrix (Fin d) (Fin d) ℝ) (N_true : ℕ → Matrix ι ι ℝ)
    (dt : ℝ) (hdt : 0 < dt)
    (α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hM : 1 ≤ M)
    (hDP : DeystPriceConditions dt Phi Q_true H N_true α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M)
    (hbdd : BoundedTransition dt Phi c)
    (γmin γmax : ℝ) (hγmin : 0 < γmin) (hγmax : 0 < γmax) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (t0 : ℝ), 0 ≤ t0 → ∀ (P0 : Matrix (Fin d) (Fin d) ℝ), P0.PosDef →
        ∀ (Q_est : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) (N_est : ℕ → Matrix ι ι ℝ)
          (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ),
          IsRiccatiRun A H Q_est (fun n => N_est (n + 1)) dt t0 P0 Ps →
          ∀ (k : ℕ), ⌊t0 / dt⌋₊ ≤ k →
            (∀ j ∈ Set.Icc k (k + M), ∀ t ∈ segIcc t0 dt j,
              (Q_est j t).PosSemidef ∧
              LoewnerLE ((2 : ℝ)⁻¹ • Q_true t) (Q_est j t) ∧
              LoewnerLE (Q_est j t) ((2 : ℝ) • Q_true t)) →
            (∀ j ∈ Set.Icc k (k + M),
              LoewnerLE ((2 : ℝ)⁻¹ • N_true (j + 1)) (N_est (j + 1)) ∧
              LoewnerLE (N_est (j + 1)) ((2 : ℝ) • N_true (j + 1))) →
            (∀ j ∈ Set.Icc k (k + M + 1),
              (Ps j (max t0 ((j : ℝ) * dt))).PosDef ∧
              LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps j (max t0 ((j : ℝ) * dt))) ∧
              LoewnerLE (Ps j (max t0 ((j : ℝ) * dt))) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) →
            (∀ j ∈ Set.Icc k (k + M),
              (Ps j (((j : ℝ) + 1) * dt)).PosDef ∧
              LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps j (((j : ℝ) + 1) * dt)) ∧
              LoewnerLE (Ps j (((j : ℝ) + 1) * dt)) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) →
            (∀ j ∈ Set.Icc k (k + M), ∀ u : Fin d → ℝ,
              let u' := (1 - kalmanGain (Ps j (((j : ℝ) + 1) * dt)) H (N_est (j + 1)) * H) *ᵥ
                (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ u)
              u' ⬝ᵥ ((Ps (j + 1) (max t0 (((j + 1 : ℕ) : ℝ) * dt)))⁻¹ *ᵥ u') ≤
                u ⬝ᵥ ((Ps j (max t0 ((j : ℝ) * dt)))⁻¹ *ᵥ u)) ∧
            (∀ (y : ℕ → Fin d → ℝ),
              (∀ j ∈ Set.Icc k (k + M),
                y (j + 1) = (1 - kalmanGain (Ps j (((j : ℝ) + 1) * dt)) H (N_est (j + 1)) * H) *ᵥ
                  (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ y j)) →
              y (k + M + 1) ⬝ᵥ ((Ps (k + M + 1) (max t0 (((k + M + 1 : ℕ) : ℝ) * dt)))⁻¹ *ᵥ y (k + M + 1)) ≤
                ρ * (y k ⬝ᵥ ((Ps k (max t0 ((k : ℝ) * dt)))⁻¹ *ᵥ y k))) := by sorry

end InvariantEKF
