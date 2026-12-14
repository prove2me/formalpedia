-- Prove2me | Theorems.hex_0d.hex_78.Thm_WitnessExpansion_lemma_2
-- name    : WitnessExpansion.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:45.409185+00:00
-- url     : https://prove2.me/theorems/0d78f40d-b93b-5af7-b73c-3b6cb1be8913
-- title:
--   Lemma 2 — essential supremum equals supremum on a compact group
-- statement:
--   Let $G$ be a compact (closed) subgroup of $U(D)$, $O$ a seed operator and $\rho$ a state. Then $U\mapsto\mathrm{Tr}(U^\dagger OU\rho)$ is continuous on $G$, and $\|f\|_{L^\infty(\mu_G)}=\operatorname{ess\,sup}_{U\in G}\mathrm{Tr}(U^\dagger OU\rho)=\sup_{U\in G}\mathrm{Tr}(U^\dagger OU\rho)$ (A25).
--
--   Differences from the source:
--   - generalization: G a compact subgroup of the free unitaries; seed the standard witness W̃ → G any closed subgroup of U(D); seed any matrix O; reason: neither freeness nor the form of W̃ is used; the source's case is a special case
--   - encoding: G a compact subgroup of U(D) → G : Subgroup (unitaryGroup D ℂ) with IsClosed G; reason: closed subgroups of the compact group U(D) are exactly its compact subgroups
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: ‖f‖_{L^∞(μ)} for the ensemble {U†W̃U}_{U∈G} → weNormInf O G ρ (essSup under haarProb G); reason: same quantity by definition (A3)
-- source:
--   arXiv:2606.27105v1, Lemma 2, p. 23

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Lemma 2** (essential supremum equals supremum), arXiv:2606.27105v1, p. 23. For a compact
(closed) subgroup `G` of the unitary group, a seed `O` and a state `ρ`, the map
`U ↦ Tr(U†OUρ)` is continuous on `G`, and its essential supremum under the Haar measure (the
`L^∞(μ_G)` norm) equals its supremum over `G` (A25). -/
theorem lemma_2 {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (O ρ : Matrix D D ℂ) (hρ : IsState ρ) :
    Continuous (fun U : G => wexp O (U : unitaryGroup D ℂ) ρ) ∧
    weNormInf O G ρ = ⨆ U : G, wexp O (U : unitaryGroup D ℂ) ρ := by sorry

end WitnessExpansion
