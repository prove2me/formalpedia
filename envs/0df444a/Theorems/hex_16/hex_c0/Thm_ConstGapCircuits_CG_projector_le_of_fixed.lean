-- Prove2me | Theorems.hex_16.hex_c0.Thm_ConstGapCircuits_CG_projector_le_of_fixed
-- name    : ConstGapCircuits.CG.projector_le_of_fixed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:34.548953+00:00
-- url     : https://prove2.me/theorems/16c0c7ed-84dc-5b83-8c8a-aabcf2fdf0b9
-- title:
--   Comparison of orthogonal projectors through their ranges
-- statement:
--   Let $E,F$ be orthogonal projectors on $\mathbb C^d$ ($E^2=E=E^\dagger$, $F^2=F=F^\dagger$) such that every vector fixed by $F$ is fixed by $E$, i.e. $\operatorname{ran}F\subseteq\operatorname{ran}E$. Then
--
--   $$EF=F,\qquad FE=F,\qquad F\preceq E.$$
--
--   Applied to subgroup projectors this is the statement $\Pi(\rho|H')\preceq\Pi(\rho|H)$ for $H\le H'$ used in the proof of Theorem 4.1 of the source ([CHH+25, Lemma 2.21]).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), proof of Theorem 4.1, before eq. (4.13)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.projector_le_of_fixed {d : ℕ} (E F : Matrix (Fin d) (Fin d) ℂ)
    (hE : E * E = E ∧ E.IsHermitian) (hF : F * F = F ∧ F.IsHermitian)
    (hfix : ∀ v : Fin d → ℂ, Matrix.mulVec F v = v → Matrix.mulVec E v = v) :
    E * F = F ∧ F * E = F ∧ (E - F).PosSemidef := by sorry

end ConstGapCircuits
