-- Prove2me | Theorems.hex_32.hex_3e.Thm_TargetingNoTransfers_fact_4
-- name    : TargetingNoTransfers.fact_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:57:46.000989+00:00
-- url     : https://prove2.me/theorems/323edda8-11a0-5712-be17-4ad5cf6e7624
-- title:
--   Fact 4 — J is invertible and the supply costs c = J⁻¹A are strictly positive
-- statement:
--   Under the standing assumptions, for the pure option mechanism $(q,x)$ the matrix $J$ built from $M_i$, $T_{ij}$ and $q$ is invertible and every supply cost $c_i=(J^{-1}A)_i$ is strictly positive.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism (unique by Fact 1) and its regions Γ_i, θ*, c, µ → a hypothesis IsPureOptionMech P.G P.s q x; Γ_i, θ*, c, µ are built from this q; reason: Fact 1: the mechanism exists and q is unique, x unique up to a G-null set of ties; every tie-breaking is feasible with the same welfare
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Fact 4, p. 15

import Mathlib
import Definitions.hex_e4.hex_55.Def_TargetingNoTransfers_RentMeasure

open MeasureTheory

namespace TargetingNoTransfers

/-- **Fact 4** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Fact 4, p. 15). The supply costs `c = J⁻¹A` are well-defined and strictly
positive.

**Formalization Note.** `J` and `A` (p. 15) are built from the pure options `q` of the pure
option mechanism `(q, x)`; "well-defined" is `J` invertible (`det J` a unit), and every `c_i > 0`.
-/
theorem fact_4 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    IsUnit (matJ P q).det ∧ ∀ i, 0 < supplyCost P q i := by sorry

end TargetingNoTransfers
