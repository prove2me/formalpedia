-- Prove2me | Theorems.hex_43.hex_86.Thm_DCPSim_proposition_8
-- name    : DCPSim.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:46.765329+00:00
-- url     : https://prove2.me/theorems/43864e25-e4e7-57a5-ab99-7d514e96bbc6
-- title:
--   Proposition 8 — $USU^\dagger$ stabilizes $U\psi$ and $\dim\mathrm{Fix}(S)=\dim\mathrm{Fix}(USU^\dagger)$
-- statement:
--   Let a set $S$ of matrices stabilize $\psi$ ($L\psi=\psi$ for $L\in S$) and let $U$ be unitary. Then $USU^\dagger=\{ULU^\dagger:L\in S\}$ stabilizes $U\psi$, and $\dim\mathrm{Fix}(S)=\dim\mathrm{Fix}(USU^\dagger)$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 8, p. 14

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 8, p. 14. Let a set `S` of matrices stabilize `ψ` and let `U`
be unitary. Then `USU^† = {UgU^† : g ∈ S}` stabilizes `Uψ`, and `dim Fix(S) = dim Fix(USU^†)`. -/
theorem proposition_8 {n : ℕ} (ψ : Bits n → ℂ) (S : Set (Mat n))
    (hS : ∀ L ∈ S, L.mulVec ψ = ψ) (U : Mat n) (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    (∀ L ∈ S, (U * L * star U).mulVec (U.mulVec ψ) = U.mulVec ψ) ∧
      Module.finrank ℂ (FixSet S) = Module.finrank ℂ (FixSet ((fun L => U * L * star U) '' S)) := by sorry

end DCPSim
