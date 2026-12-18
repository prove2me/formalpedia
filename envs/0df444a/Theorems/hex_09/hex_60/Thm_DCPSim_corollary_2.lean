-- Prove2me | Theorems.hex_09.hex_60.Thm_DCPSim_corollary_2
-- name    : DCPSim.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:35.911603+00:00
-- url     : https://prove2.me/theorems/09600608-adc8-522e-a22f-62f9ff8bc50d
-- title:
--   Corollary 2 — $\dim\mathrm{Fix}(G)=|\Sigma_\Delta(G)|/2^r$
-- statement:
--   For $G\le D_n$ with $r=\dim X(G)$, $\dim\mathrm{Fix}(G)=|\Sigma_\Delta(G)|/2^r$ (4.54); in particular $|\Sigma_\Delta(G)|$ is a multiple of $2^r$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Corollary 2, p. 12

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Corollary 2, p. 12. For `G ≤ D_n` with `r = dim X(G)`,
`dim Fix(G) = |Σ_Δ(G)| / 2^r` (4.54); in particular `|Σ_Δ(G)|` is a multiple of `2^r`. -/
theorem corollary_2 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) :
    Module.finrank ℂ (FixG G) =
        (SigmaDelta G).ncard / 2 ^ Module.finrank (ZMod 2) (XG G) ∧
      2 ^ Module.finrank (ZMod 2) (XG G) ∣ (SigmaDelta G).ncard := by sorry

end DCPSim
