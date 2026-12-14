-- Prove2me | Theorems.hex_03.hex_80.Thm_DCPSim_proposition_4
-- name    : DCPSim.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:32.269365+00:00
-- url     : https://prove2.me/theorems/03801560-22fe-5116-a674-8563ea0256bd
-- title:
--   Proposition 4 — $\mathrm{Fix}(G)=\mathrm{Fix}(H)$ iff $\bar G=\bar H$
-- statement:
--   For any groups $G,H\le D_n$, $\mathrm{Fix}(G)=\mathrm{Fix}(H)$ if and only if their stabilizing closures coincide, $\bar G=\bar H$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 4, p. 9

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 4, p. 9. For any groups `G, H ≤ D_n`, `Fix(G) = Fix(H)` iff
their stabilizing closures coincide, `Ḡ = H̄`. -/
theorem proposition_4 {n : ℕ} (G H : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n)
    (hH : H ≤ DCPGroup n) :
    FixG G = FixG H ↔ stabClosure G = stabClosure H := by sorry

end DCPSim
