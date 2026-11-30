-- Prove2me | Theorems.hex_31.hex_44.Thm_MuonLastIterate110_Stochastic_pathwise_energy
-- name    : MuonLastIterate110.Stochastic.pathwise_energy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:16:23.022992+00:00
-- url     : https://prove2.me/theorems/3144d9b1-5fc0-5f87-979a-504cb300b297
-- title:
--   Pathwise energy bounds for finite-step Muon (C.8), (C.11), (C.12), (5.7)
-- statement:
--   Let $F$ satisfy Assumption 3.1 with constants $L>0$ and $F_{\inf}$, and consider a deterministic run of finite-step Muon with $J\ge1$ Newton–Schulz steps, stabilizer $\varepsilon\ge0$, step sizes $\eta_t>0$, momentum $\beta_t\in[0,1)$ and mixing $\theta_t\in[0,1]$, driven by a fixed perturbation sequence $(\zeta_t)$. Write $g_t=\nabla F(W_t)$, $r_t=N_t-g_t$ for the Newton–Schulz input discrepancy, and $B=u_J$. Assume $\sum_t\eta_t^2<\infty$ and
--
--   $$\sum_{t\ge1}\eta_t\|r_t\|<\infty .$$
--
--   Then:
--
--   1. (C.12) for every $t\ge1$,
--   $$F(W_t)-F_{\inf}\le F(W_1)-F_{\inf}+(\ell_J+B)\sum_{j\ge1}\eta_j\|r_j\|+\frac{LB^2}{2}\sum_{j\ge1}\eta_j^2;$$
--   2. (C.8) $\bigl|\|g_{t+1}\|-\|g_t\|\bigr|\le LB\eta_t$ for every $t\ge1$;
--   3. (C.11) $\sum_{t\ge1}\eta_t\psi_\varepsilon(\|g_t\|)<\infty$;
--   4. (5.7) $\sum_{t\ge1}\eta_t\|g_t\|^2<\infty$.
--
--   These are the pathwise ingredients of the proofs of Theorem C.1 and Theorem 5.2: the telescoped inexact-input descent inequality (C.7) bounds the objective gap uniformly and makes the weighted $\psi_\varepsilon$-energy summable, and the gradient self-bound (A.3) together with $x^2=(x+\varepsilon)\psi_\varepsilon(x)$ upgrades it to weighted square-summability.
--
--   **Formalization Note** Series are indexed from $t=1$ (written with index $t+1$, $t\in\mathbb N$).
-- source:
--   Ping Li and Vincent Y. F. Tan, Last-Iterate Stationarity of Muon with Finitely Many Newton-Schulz Iterations, STOC 2027 submission #110, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/110.pdf, Appendix C.2.3 (proof of Theorem C.1, eqs. (C.11), (C.12)) and Appendix C.4 (proof of Theorem 5.2, eq. (5.7)), pp. 23 and 25; (C.8) of Lemma C.2, p. 21

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

open Filter Topology

namespace MuonLastIterate110.Stochastic

/-- Pathwise energy bounds (C.11), (C.12), (C.8) and the pathwise part of (5.7). -/
theorem pathwise_energy {m n : ℕ} (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hS : S.Admissible) (hsq : Summable (fun t : ℕ => S.η (t + 1) ^ 2)) (ζ : ℕ → Mat m n)
    (hr : Summable (fun t : ℕ => S.η (t + 1) * ‖S.r ζ (t + 1)‖)) :
    (∀ t : ℕ, 1 ≤ t → S.F (S.W ζ t) - Finf ≤
        S.F S.W₁ - Finf + (ellJ S.J + uJ S.J) * ∑' t : ℕ, S.η (t + 1) * ‖S.r ζ (t + 1)‖
          + L * uJ S.J ^ 2 / 2 * ∑' t : ℕ, S.η (t + 1) ^ 2) ∧
    (∀ t : ℕ, 1 ≤ t → |‖S.g ζ (t + 1)‖ - ‖S.g ζ t‖| ≤ L * uJ S.J * S.η t) ∧
    Summable (fun t : ℕ => S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) ∧
    Summable (fun t : ℕ => S.η (t + 1) * ‖S.g ζ (t + 1)‖ ^ 2) := by sorry

end MuonLastIterate110.Stochastic
