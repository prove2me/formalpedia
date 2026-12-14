-- Prove2me | Theorems.hex_13.hex_d1.Thm_DCPSim_proposition_5
-- name    : DCPSim.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:32.525626+00:00
-- url     : https://prove2.me/theorems/13d1e5a3-bb31-5e73-848f-d2a3871235d7
-- title:
--   Proposition 5 — generators of $\Delta(G)$ and lifts of a basis of $X(G)$ generate $G$
-- statement:
--   Let $G\le D_n$, let $x^{(1)},\dots,x^{(r)}$ be a basis of $X(G)$ and choose $h_j\in G$ with $\pi(h_j)=x^{(j)}$. If $\delta_1,\dots,\delta_m$ generate $\Delta(G)$, then $G=\langle\delta_1,\dots,\delta_m,h_1,\dots,h_r\rangle$ (4.20).
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 5, p. 9

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 5, p. 9 (generating sets for DCP subgroups). Let `G ≤ D_n`,
let `x⁽¹⁾, …, x⁽ʳ⁾` be a basis of `X(G)` and `h_j ∈ G` with `π(h_j) = x⁽ʲ⁾`. If `δ₁, …, δ_m`
generate `Δ(G)`, then `G = ⟨δ₁, …, δ_m, h₁, …, h_r⟩` (4.20). -/
theorem proposition_5 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) {r m : ℕ}
    (x : Fin r → Bits n) (hx : LinearIndependent (ZMod 2) x)
    (hxspan : Submodule.span (ZMod 2) (Set.range x) = XG G)
    (h : Fin r → (Mat n)ˣ) (hhG : ∀ j, h j ∈ G) (hhπ : ∀ j, piX (h j : Mat n) = x j)
    (δ : Fin m → (Mat n)ˣ) (hδ : Subgroup.closure (Set.range δ) = DeltaG G) :
    G = Subgroup.closure (Set.range δ ∪ Set.range h) := by sorry

end DCPSim
