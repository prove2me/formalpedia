-- Prove2me | Theorems.hex_00.hex_7b.Thm_DCPSim_proposition_7
-- name    : DCPSim.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:31.018159+00:00
-- url     : https://prove2.me/theorems/007ba288-06d8-5261-a49d-e4f04c4cbe22
-- title:
--   Proposition 7 — $D_n$ is stable under conjugation by CNOT-dihedral gates (first sentence)
-- statement:
--   For every CNOT-dihedral gate $U$ (every element of $\langle\omega_8I,X_j,\mathrm{CNOT}_{ij},T_j\rangle$, which contains $T_j^\dagger=T_j^7$ and all Pauli, $S$, CZ gates) and every invertible $g$: $g\in D_n$ iff $UgU^{-1}\in D_n$, i.e. $UD_nU^\dagger=D_n$.
--
--   The second sentence of Proposition 7 (conjugation of a normal form by an elementary gate in $O(n^2)$ time) is a running-time claim and is not part of the mission (veto V3).
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: CNOT-dihedral gates (elements of G_3 = ⟨X_j, CNOT_ij, T_j⟩/⟨ω_8 I⟩) → elements of the preimage CDGroup n = ⟨ω_8 I, X_j, CNOT_ij, T_j⟩ in the unitary group; reason: conjugation by U and by ω_8^kU agree, so stability for G_3 is stability for its preimage
--   - reading: second sentence 'its conjugate … can be computed in O(n²) time' → not stated; reason: a running-time claim without a fixed cost model, excluded from the mission under veto V3 in the plan (BRIEF.json, CAPTAIN_BRIEF.json)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 7, p. 13

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 7, p. 13 (stability of `D_n` under conjugation), first
sentence: `D_n` is stable under conjugation by CNOT-dihedral gates, `U D_n U^† = D_n` for every
CNOT-dihedral gate `U` (every element of `⟨ω₈I, X_j, CNOT_{ij}, T_j⟩`, which contains `T_j^†`).
The second sentence (an `O(n²)` running time) is not part of this item. -/
theorem proposition_7 {n : ℕ} (U : (Mat n)ˣ) (hU : U ∈ CDGroup n) (g : (Mat n)ˣ) :
    g ∈ DCPGroup n ↔ U * g * U⁻¹ ∈ DCPGroup n := by sorry

end DCPSim
