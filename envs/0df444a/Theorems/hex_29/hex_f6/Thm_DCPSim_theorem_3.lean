-- Prove2me | Theorems.hex_29.hex_f6.Thm_DCPSim_theorem_3
-- name    : DCPSim.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:31.213218+00:00
-- url     : https://prove2.me/theorems/29f6379d-5021-5a9d-b166-c5ba7d937c5c
-- title:
--   Theorem 3 — the atomic states $\psi_{x^{(j)}}$ form a basis of $\mathrm{Fix}(G)$
-- statement:
--   Let $G\le D_n$, let $C_1,\dots,C_m$ be the distinct cosets of $X(G)$ contained in $\Sigma_\Delta(G)$ and pick $x^{(j)}\in C_j$. For any choice of lifts $g_v\in G$ with $\pi(g_v)=v$ ($v\in X(G)$) and $g_0=I$, the atomic states $\psi_{x^{(j)}}=|X(G)|^{-1/2}\sum_{v\in X(G)}g_v|x^{(j)}\rangle$ of (4.46) form a basis of $\mathrm{Fix}(G)$ (linearly independent and spanning).
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
--   - encoding: the points x^{(1)}, …, x^{(m)}, one per coset in Σ_Δ(G) → a set R ⊆ Σ_Δ(G) meeting every coset x + X(G) ⊆ Σ_Δ(G) in exactly one point; the family indexed by R; reason: the same choice of representatives
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem 3, p. 12

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem 3, p. 12 (atomic basis). Let `G ≤ D_n`, let `C₁, …, C_m` be the
distinct cosets of `X(G)` contained in `Σ_Δ(G)` and pick `x⁽ʲ⁾ ∈ C_j` (the set `R` of the chosen
points meets every such coset exactly once). Then the atomic states `ψ_{x⁽¹⁾}, …, ψ_{x⁽ᵐ⁾}` of
(4.46), built from any choice of lifts `g_v ∈ G`, `π(g_v) = v`, `g_0 = I`, form a basis of
`Fix(G)`. -/
theorem theorem_3 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n)
    (g : Bits n → (Mat n)ˣ) (hg : IsLiftChoice G g) (R : Set (Bits n))
    (hR : R ⊆ SigmaDelta G) (hRrep : ∀ x ∈ SigmaDelta G, ∃! y, y ∈ R ∧ y - x ∈ XG G) :
    LinearIndependent ℂ (fun y : R => psiX G g (y : Bits n)) ∧
      Submodule.span ℂ (Set.range fun y : R => psiX G g (y : Bits n)) = FixG G := by sorry

end DCPSim
