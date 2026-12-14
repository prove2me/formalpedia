-- Prove2me | Theorems.hex_22.hex_b5.Thm_QFTLocalOps_proposition_49
-- name    : QFTLocalOps.proposition_49
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:14.634487+00:00
-- url     : https://prove2.me/theorems/22b5f42b-7851-538a-a581-06438226d0e3
-- title:
--   Proposition 49 — locality of normal instruments via their Kraus operators
-- statement:
--   Let $A$ be an AQFT on $B(H)$ and $\Omega_a(\bullet)=\sum_jK^j_a\bullet(K^j_a)^*$ a normal instrument with $K^j_a\in A(M)$. Then $\Omega$ is local to a compact $O$ iff every $K^j_a$ lies in the commutant $A(O^\perp)'$. In particular, if all $K^j_a\in A(O)$ then $\Omega$ is local to $O$. If $\Omega$ is local to $O$ and $A$ has the Haag property, then $K^j_a\in A(R)$ for every connected region $R\supset O$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - encoding: normal instruments: Kraus form Ω_a(•) = Σ_j K^j_a • (K^j_a)^* (16), Heisenberg picture → ℕ-indexed Kraus families with unconditionally (strongly) convergent sums; `IsNormalInstrument`; reason: eq. (16); finite families are padded with zeros
--   - encoding: an AQFT A (⋆-algebra or von Neumann algebra, footnote 17) → an AQFT on B(H): net of von Neumann algebras with (1), isotony, microcausality, timeslice; countable Kraus families; reason: the represented setting of Section II B; footnote 17 allows countable sums for von Neumann algebras
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 47, Proposition 49

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_f2.hex_d7.Def_QFTLocalOps_AQFT

open scoped Manifold Topology ContDiff
open Set Filter

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Proposition 49, p. 47. Let `Ω` be a normal instrument on an AQFT `A` on
`B(H)`, `Ω_a(•) = Σ_j K^j_a • (K^j_a)^*` with `K^j_a ∈ A`. Then `Ω` is local to a compact `O` iff
every `K^j_a` lies in the commutant `A(O^⊥)'`. In particular, if all `K^j_a ∈ A(O)`, then `Ω` is
local to `O`. If `Ω` is local to `O` and `A` has the Haag property, then `K^j_a ∈ A(R)` for every
connected region `R ⊃ O`. -/
theorem proposition_49 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {st : Spacetime E M} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : AQFTNet st H) {A : ℕ}
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) (hΩ : IsNormalInstrument Ω)
    (K : Fin A → ℕ → H →L[ℂ] H) (hK : IsKrausDecomposition Ω K)
    (hKA : ∀ a j, K a j ∈ N.alg univ) (O : Set M) (hO : IsCompact O) :
    (N.IsLocalTo O (fun x => ∑ a, Ω a x) ↔
      ∀ a j, K a j ∈ Set.centralizer (N.alg (st.perp O) : Set (H →L[ℂ] H))) ∧
    ((∀ a j, K a j ∈ N.alg O) → N.IsLocalTo O (fun x => ∑ a, Ω a x)) ∧
    (N.IsLocalTo O (fun x => ∑ a, Ω a x) → N.HasHaag →
      ∀ R : Set M, st.IsRegion R → IsConnected R → O ⊆ R → ∀ a j, K a j ∈ N.alg R) := by sorry

end QFTLocalOps
