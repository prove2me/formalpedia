-- Prove2me | Theorems.hex_1d.hex_ab.Thm_StratMisrep_theorem_4
-- name    : StratMisrep.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:26.608464+00:00
-- url     : https://prove2.me/theorems/1dab86f2-3d1a-5c84-a7b3-fb3e4e5dddd4
-- title:
--   Theorem 4 — in large economies the optimal contest randomizes around the cutoff $\theta_c$
-- statement:
--   Under Assumption 1, for every $\alpha \in (0,1)$ and fixed integers $n > k > 0$ there is $Z$ such that for every integer $z \ge Z$, in the economy with $zn$ agents and $zk$ items, every optimal contest has cutoff types $\underline\theta \le \theta^{(1)} < \theta_c < \theta^{(2)} \le \theta^{(3)} \le \bar\theta$ such that $(\underline\theta, \theta^{(1)})$ and $(\theta^{(3)}, \bar\theta)$ comprise the no-tension region, $(\theta^{(1)}, \theta^{(2)})$ is the no-effort region and $(\theta^{(2)}, \theta^{(3)})$ the efficient region; here $\Pr[\theta \ge \theta_c] = k/n$.
--
--   Differences from the source:
--   - reading: the optimal contest in a setting with z·n agents and z·k items → every optimal solution of (P̂_α) with (n, k) := (zn, zk), regions taken with Q_{E,z}; reason: Section 4.2 replicates agents and items; the proof treats an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Theorem 4, p. 17

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Definitions.hex_c8.hex_a3.Def_StratMisrep_Replica
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

namespace StratMisrep

/-- **Theorem 4** (arXiv:2603.04173v1, Theorem 4, p. 17). Under Assumption 1, for every
`α ∈ (0, 1)` and fixed integers `n > k > 0` there is `Z` such that for every integer `z ≥ Z`, in
the economy with `z·n` agents and `z·k` items, every optimal contest has cutoff types
`θ̲ ≤ θ⁽¹⁾ < θ_c < θ⁽²⁾ ≤ θ⁽³⁾ ≤ θ̄` such that `(θ̲, θ⁽¹⁾)` and `(θ⁽³⁾, θ̄)` comprise the no-tension
region, `(θ⁽¹⁾, θ⁽²⁾)` is the no-effort region and `(θ⁽²⁾, θ⁽³⁾)` the efficient region, where
`Pr[θ ≥ θ_c] = k/n`.

**Formalization Note** "The optimal contest" of the `(zn, zk)` economy is every optimal solution of
`(P̂_α)` with `(n, k) := (zn, zk)`, whose regions are taken with `Q_{E,z}`. -/
theorem theorem_4 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (b1lo b1hi b2 : ℝ) (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (θc : ℝ) (hθc : IsCutoff D n k θc) :
    ∃ Z : ℕ, ∀ z ≥ Z, ∀ Q U : ℝ → ℝ, IsOptimal D η α (z * n) (z * k) Q U →
      ∃ θ1 θ2 θ3 : ℝ, D.lo ≤ θ1 ∧ θ1 < θc ∧ θc < θ2 ∧ θ2 ≤ θ3 ∧ θ3 ≤ D.hi ∧
        NoTension D η (z * n) (z * k) Q U D.lo θ1 ∧ NoTension D η (z * n) (z * k) Q U θ3 D.hi ∧
        NoEffort D η (z * n) (z * k) Q U θ1 θ2 ∧ Efficient D η (z * n) (z * k) Q U θ2 θ3 := by sorry

end StratMisrep
