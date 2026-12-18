-- Prove2me | Theorems.hex_30.hex_c9.Thm_WaterFillingMinimax_fact_2
-- name    : WaterFillingMinimax.fact_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:15.937553+00:00
-- url     : https://prove2.me/theorems/30c949c0-97ab-5206-8097-80f202b40e8d
-- title:
--   Fact 2 — a unique majorization-minimal feasible load $\mathrm{OPT}(E)$ exists and is optimal for every Schur-monotone objective
-- statement:
--   Let $E=((N_t,q_t))_{t\in[m]}$ be a request sequence with non-empty neighbourhoods and nonnegative quantities. Then:
--   1. there is a unique $\ell^*\in\Delta(E)$ with $\ell^*\preceq\ell$ for every $\ell\in\Delta(E)$;
--   2. $\mathrm{OPT}(E)$ is this $\ell^*$;
--   3. $f(\ell)\le f(\mathrm{OPT}(E))$ for every Schur-concave $f$ and every $\ell\in\Delta(E)$;
--   4. $g(\mathrm{OPT}(E))\le g(\ell)$ for every Schur-convex $g$ and every $\ell\in\Delta(E)$.
--
--   Differences from the source:
--   - generalization: a request sequence E (of the game, q_t > 0) → every E with N_t ≠ ∅ and q_t ≥ 0; reason: zero-quantity nodes add the factor {0} to Δ(E); the statement specializes to E_{n,m,q}
--   - encoding: the shorthand OPT(E) = ℓ* → OPT E (Classical.choose of ∃ ℓ, IsOPT E ℓ) and the clause IsOPT E (OPT E); reason: names the unique ℓ* as the mission's OPT
--   - encoding: Schur-concave/convex f, g (Definition 3, on ℝⁿ) → SchurConcaveOn / SchurConvexOn: the monotonicity only between nonnegative vectors; reason: Δ(E) ⊆ ℝⁿ_{≥0}; a weaker hypothesis on f, g, so the statement covers the source's
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Fact 2, p. 7

import Mathlib
import Definitions.hex_d4.hex_22.Def_WaterFillingMinimax_Model

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Fact 2** (Existence of a Majorization Minimal Hindsight Solution; Banerjee, Deo-Campo Vuong
and Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Fact 2, p. 7).
For a request sequence `E = ((N_t, q_t))_{t ∈ [m]}` there is a unique load vector `ℓ* ∈ Δ(E)` with
`ℓ* ⪯ ℓ` for every feasible `ℓ ∈ Δ(E)`; `OPT(E) = ℓ*`, and `ℓ*` maximizes every Schur-concave `f`
and minimizes every Schur-convex `g` over `Δ(E)`.

Formalization Note: `E` is any sequence with non-empty neighbourhoods and nonnegative quantities
(this contains `E_{n,m,q}` for every `q`, and also allows zero-quantity nodes). `OPT E` is the
mission's `Classical.choose` of `∃ ℓ, IsOPT E ℓ`; the second clause says it is the `ℓ*` of the
first. Schur-concavity/convexity are on `ℝⁿ_{≥0}` (Definition 3 restricted to the orthant, where
all loads live). -/
theorem fact_2 {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    (∃! ℓ, IsOPT E ℓ) ∧ IsOPT E (OPT E) ∧
    (∀ f : (Fin n → ℝ) → ℝ, SchurConcaveOn f → ∀ ℓ ∈ loadSet E, f ℓ ≤ f (OPT E)) ∧
    (∀ g : (Fin n → ℝ) → ℝ, SchurConvexOn g → ∀ ℓ ∈ loadSet E, g (OPT E) ≤ g ℓ) := by sorry

end WaterFillingMinimax
