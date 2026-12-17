-- Prove2me | Theorems.hex_34.hex_9d.Thm_TargetingNoTransfers_proposition_3
-- name    : TargetingNoTransfers.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:17.019558+00:00
-- url     : https://prove2.me/theorems/349d5a14-e469-59f3-84b9-96776fc893dc
-- title:
--   Proposition 3 — upper-set slack at smooth baseline primitives makes optimality of the pure option mechanism stable
-- statement:
--   Let baseline primitives $(\lambda^*,g^*,s^*)$ satisfy the standing assumptions (in particular $g^*$ satisfies Assumption 1 and $s^*\gg0$), with $\lambda^*\in C^1(\Gamma)$ and $g^*\in C^2(\Gamma)$. If $(\lambda^*,g^*,s^*)$ has upper-set slack (Definition 8, for the regions and rent measure of its pure option mechanism), then the optimality of the pure option mechanism is stable at $(\lambda^*,g^*,s^*)$ (Definition 7): for some $\varepsilon>0$ it holds at every admissible $(e^\ell\lambda^*,\,e^hg^*/\int_\Gamma e^hg^*dm,\,s)$ with $\|\ell\|_{C^1}+\|h\|_{C^2}+\|s-s^*\|<\varepsilon$.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism is optimal → PureIsOptimal P: a pure option mechanism exists and every pure option mechanism solves Problem 1; reason: by Fact 1 the mechanism exists and all tie-breakings are feasible with equal welfare, so this is the paper's phrase
--   - encoding: C^k(Γ) functions and their norms ‖·‖_{C^k(Γ)} → restrictions to Γ of C^k functions on R^N; ckNorm k f = Σ_{j≤k} sup_Γ ‖D^j f restricted to TH‖; reason: every C^k(Γ) function on the polytope Γ extends (Whitney); the norm uses intrinsic derivatives only, so it depends only on f on Γ
--   - reading: 'admissible primitive vector' (undefined in the paper) → primitives satisfying the standing assumptions (Primitives.Standing, resp. GroupPrimitives.Standing); reason: the captain brief records this reading; it is the only notion of admissibility the paper uses
--   - encoding: upper-set slack with 'the associated pure-option regions Γ_i and rent measure µ' → HasUpperSetSlack P₀ q for the pure options q of a pure option mechanism of P₀; reason: q is unique by Fact 1
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 3, p. 20

import Mathlib
import Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 3** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 3, p. 20). Fix baseline primitives `(λ*, g*, s*)` with
`g*` satisfying Assumption 1, `λ* ∈ C¹(Γ)`, `g* ∈ C²(Γ)` and `s* ≫ 0`. If `(λ*, g*, s*)` has
upper-set slack, then the optimality of the pure option mechanism is stable at `(λ*, g*, s*)`.

**Formalization Note.**
* `λ* ∈ C¹(Γ)`, `g* ∈ C²(Γ)`: each agrees on `Γ` with a `C¹` (resp. `C²`) function on `ℝ^N`.
* Upper-set slack (Definition 8) is taken with the pure options `q` of the baseline pure option
  mechanism (unique by Fact 1).
* Stability is Definition 7 with "admissible" read as "satisfying the standing assumptions".
-/
theorem proposition_3 {N : ℕ} (P₀ : Primitives N) (hP : P₀.Standing)
    (hlam : ∃ l : Pt N → ℝ, ContDiff ℝ 1 l ∧ ∀ θ ∈ simplex N, l θ = P₀.lam θ)
    (hg : ∃ g : Pt N → ℝ, ContDiff ℝ 2 g ∧ ∀ θ ∈ simplex N, g θ = P₀.g θ)
    (hslack : ∃ (q : Pt N) (x : Pt N → Pt N), IsPureOptionMech P₀.G P₀.s q x ∧
      HasUpperSetSlack P₀ q) :
    IsStableAt P₀ PureIsOptimal := by sorry

end TargetingNoTransfers
