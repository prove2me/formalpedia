-- Prove2me | Theorems.hex_15.hex_cb.Thm_DCPSim_corollary_1
-- name    : DCPSim.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:39.00804+00:00
-- url     : https://prove2.me/theorems/15cb8b7d-54ce-5bb1-95e1-e72f648bfa8e
-- title:
--   Corollary 1 — $\Sigma_\Delta(G)$ is a union of $X(G)$-cosets
-- statement:
--   For $G\le D_n$, the set $\Sigma_\Delta(G)$ is a disjoint union of cosets of $X(G)$: $x\in\Sigma_\Delta(G)$ and $v\in X(G)$ imply $x+v\in\Sigma_\Delta(G)$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Corollary 1, p. 12

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Corollary 1, p. 12. For `G ≤ D_n`, the set `Σ_Δ(G)` is a (disjoint)
union of cosets of `X(G)`. -/
theorem corollary_1 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) :
    ∀ x ∈ SigmaDelta G, ∀ v ∈ XG G, x + v ∈ SigmaDelta G := by sorry

end DCPSim
