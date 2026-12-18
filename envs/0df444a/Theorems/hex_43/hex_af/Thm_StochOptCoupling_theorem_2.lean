-- Prove2me | Theorems.hex_43.hex_af.Thm_StochOptCoupling_theorem_2
-- name    : StochOptCoupling.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:29.534287+00:00
-- url     : https://prove2.me/theorems/43af971a-6cac-5209-afb1-6780bbe7cb74
-- title:
--   Theorem 2 — an order is Blackwell-consistent iff it is ⪯_C for a max-closed regular test cone C
-- statement:
--   Let $X$ be a compact Polish space and $\preceq$ a relation on $\Delta(X)$. Then $\preceq$ is Blackwell-consistent if and only if $\preceq=\preceq_C$ for some max-closed $C$ that satisfies the cone half of regularity. Blackwell-consistent means that $\preceq_C=\preceq=\preceq^{\mathcal P}$ for some regular pair $(C,\mathcal P)$. The cone half of regularity asks that $C$ be a convex cone of bounded lower semicontinuous functions that contains the constants, with $C\cap C(X)$ sup-norm closed, continuous approximations from below, and closure under bounded increasing pointwise limits.
--
--   Differences from the source:
--   - generalization: X = Δ(Ω) with Ω compact Polish (Section 4, p. 23) → an arbitrary compact Polish space X; reason: Δ(Ω) is compact Polish, and the statement and proof never use its simplex structure; taking X = Δ(Ω) recovers the paper's statement
--   - reading: "for a max-closed C" → for a max-closed C satisfying the cone half of regularity (IsRegularCone C); reason: the section imposes regularity on C throughout (p. 23), and the proof's "if" direction needs it (footnote 11)
--   - encoding: an order ⪯ on Δ(X) (a preorder) → an arbitrary relation R on ProbabilityMeasure X; reason: both sides force R to be a preorder, so the statement is the same on preorders and trivially false for other relations on both sides
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Theorem 2, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Theorem 2** (arXiv:2603.11448v1, Theorem 2, p. 24). An order `⪯` on `Δ(X)` is
Blackwell-consistent (`⪯_C = ⪯ = ⪯^Ps` for some regular pair `(C, Ps)`) if and only if `⪯ = ⪯_C` for a
max-closed `C` satisfying the cone half of regularity. -/
theorem theorem_2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsBlackwellConsistent R ↔
      ∃ C : Set (X → ℝ), IsRegularCone C ∧ MaxClosed C ∧ ∀ μ ν, (R μ ν ↔ ValueLE C μ ν) := by sorry

end StochOptCoupling
