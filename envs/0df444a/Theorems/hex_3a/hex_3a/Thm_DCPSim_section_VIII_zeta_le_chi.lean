-- Prove2me | Theorems.hex_3a.hex_3a.Thm_DCPSim_section_VIII_zeta_le_chi
-- name    : DCPSim.section_VIII_zeta_le_chi
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:39.933656+00:00
-- url     : https://prove2.me/theorems/3a3a5e97-4d51-5c59-8fd0-751f21298918
-- title:
--   Section VIII — DCP rank at most stabilizer rank, $\zeta(\psi)\le\chi(\psi)$
-- statement:
--   For every vector $\psi\in\mathbb C^{2^n}$, the DCP rank is at most the stabilizer rank: $\zeta(\psi)\le\chi(\psi)$ (Definitions 14-15), because stabilizer states are DCP states.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: χ(ψ) of Definition 14 → the published StabilizerRank.stabRank (Clifford images of |0…0⟩, vectors indexed by Fin n → Bool), applied to ψ read through true ↦ 1; reason: the same stabilizer states and the same minimum; the bit relabelling is a bijection
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Section VIII, ζ(ψ) ≤ χ(ψ), p. 22

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Section VIII, p. 22: since stabilizer states are DCP states, the DCP rank
is at most the stabilizer rank, `ζ(ψ) ≤ χ(ψ)`. The stabilizer rank is `StabilizerRank.stabRank`,
whose basis is indexed by Boolean strings; `ψ` is read there through `true ↦ 1`. -/
theorem section_VIII_zeta_le_chi {n : ℕ} (ψ : Bits n → ℂ) :
    dcpRank ψ ≤ StabilizerRank.stabRank (fun b : Fin n → Bool => ψ (toZ2Bits b)) := by sorry

end DCPSim
