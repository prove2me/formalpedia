-- Prove2me | Theorems.hex_35.hex_a7.Thm_ConstructiveBundling_corollary_5
-- name    : ConstructiveBundling.corollary_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:10.098201+00:00
-- url     : https://prove2.me/theorems/35a768f5-1002-503f-a38a-7354d644e596
-- title:
--   Corollary 5 — minimal optimal menu: coverage, endpoint order and the strict chord inequalities (18)
-- statement:
--   Under Assumptions 1 and 2, $M = \{b_1,\dots,b_m\}$ is the minimal optimal menu if and only if $\{t \mid \exists b_i \in M,\ b_i \in \arg\max_{b \in B} \varphi(b,t)\} = T$ and there is a bijection $\rho$ of $\{1,\dots,m\}$ with $\varphi(b_{\rho(1)},\underline t) < \dots < \varphi(b_{\rho(m)},\underline t)$, $\varphi(b_{\rho(1)},\overline t) > \dots > \varphi(b_{\rho(m)},\overline t)$, and for $i \in \{2,\dots,m-1\}$
--   $$\frac{\varphi(b_{\rho(i-1)},\overline t) - \varphi(b_{\rho(i)},\overline t)}{\varphi(b_{\rho(i)},\overline t) - \varphi(b_{\rho(i+1)},\overline t)} < \frac{\varphi(b_{\rho(i-1)},\underline t) - \varphi(b_{\rho(i)},\underline t)}{\varphi(b_{\rho(i)},\underline t) - \varphi(b_{\rho(i+1)},\underline t)}. \qquad (18)$$
--   The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "is a (the) minimal optimal menu" → IsMinimalOptimalMenuMP M (of problem (MP)); reason: the corollaries of Online Appendix K.3 are about the monopolist's problem (proofs via Theorems 1, 2)
--   - encoding: bijection ρ : {1,…,m} → {1,…,m} listing b_ρ(1), …, b_ρ(m) → ρ : ℕ → B, a bijection from {0, …, m − 1} onto M; i ∈ {2, …, m − 1} becomes 1 ≤ i, i + 1 < m; reason: 0-based relabelling of the same enumeration
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Corollary 5, OA p. 22, PDF p. 68

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope

namespace ConstructiveBundling

/-- **Corollary 5** (arXiv:2502.07863v4, Corollary 5, OA p. 22). Under Assumptions 1 and 2,
`{b₁, …, b_m}` is the minimal optimal menu if and only if
• `{t | ∃ bᵢ ∈ {b₁, …, b_m}, bᵢ ∈ argmax_{b∈B} ϕ(b, t)} = T`, and
• there is a bijection `ρ` of `{1, …, m}` with `ϕ(b_{ρ(1)}, t̲) < ⋯ < ϕ(b_{ρ(m)}, t̲)`,
  `ϕ(b_{ρ(1)}, t̄) > ⋯ > ϕ(b_{ρ(m)}, t̄)` and, for all `i ∈ {2, …, m − 1}`, (18):
  `(ϕ(b_{ρ(i−1)}, t̄) − ϕ(b_{ρ(i)}, t̄)) / (ϕ(b_{ρ(i)}, t̄) − ϕ(b_{ρ(i+1)}, t̄)) <
   (ϕ(b_{ρ(i−1)}, t̲) − ϕ(b_{ρ(i)}, t̲)) / (ϕ(b_{ρ(i)}, t̲) − ϕ(b_{ρ(i+1)}, t̲))`.

**Formalization Note** The enumeration `b_{ρ(1)}, …, b_{ρ(m)}` is `ρ 0, …, ρ (m − 1)` for a map
`ρ : ℕ → B` that is a bijection from `{0, …, m − 1}` onto `M` (`m = |M|`); the paper's
`i ∈ {2, …, m − 1}` is `1 ≤ i`, `i + 1 < m`. "The minimal optimal menu" is a minimal optimal menu of
(MP) (unique under Assumptions 1 and 2). The standing assumptions of Section 2 are in force. -/
theorem corollary_5 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (M : Finset (Bundle n)) :
    IsMinimalOptimalMenuMP tlo thi f v M ↔
      {t | t ∈ (typeSpace tlo thi) ∧ ∃ b ∈ M, IsVirtualMaximizer tlo thi f v b t} = (typeSpace tlo thi) ∧
        ∃ ρ : ℕ → Bundle n, Set.BijOn ρ (Set.Iio M.card) (M : Set (Bundle n)) ∧
          StrictMonoOn (fun i => virtualValue tlo thi f v (ρ i) tlo) (Set.Iio M.card) ∧
          StrictAntiOn (fun i => virtualValue tlo thi f v (ρ i) thi) (Set.Iio M.card) ∧
          ∀ i : ℕ, 1 ≤ i → i + 1 < M.card →
            (virtualValue tlo thi f v (ρ (i - 1)) thi - virtualValue tlo thi f v (ρ (i)) thi) /
                (virtualValue tlo thi f v (ρ (i)) thi - virtualValue tlo thi f v (ρ (i + 1)) thi) <
              (virtualValue tlo thi f v (ρ (i - 1)) tlo - virtualValue tlo thi f v (ρ (i)) tlo) /
                (virtualValue tlo thi f v (ρ (i)) tlo - virtualValue tlo thi f v (ρ (i + 1)) tlo) := by sorry

end ConstructiveBundling
