-- Prove2me | Theorems.hex_18.hex_21.Thm_DCPSim_theorem_6
-- name    : DCPSim.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:07.156842+00:00
-- url     : https://prove2.me/theorems/1821eba9-cacc-5488-ac65-c7e457936574
-- title:
--   Theorem 6 — an $X(m)$ measurement anticommuting with a $Z(z)$ stabilizer is compatible case (1)
-- statement:
--   Let $\psi$ be a 3PP state with $Z(z)\psi=(-1)^c\psi$. Then any measurement of $X(m)$ anticommuting with $Z(z)$ ($X(m)Z(z)=-Z(z)X(m)$) is compatible and of case (1).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem 6, p. 17

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem 6, p. 17 (anticommuting Z constraint). Let `ψ` be a 3PP state with
`Z(z)ψ = (−1)^c ψ`. Then any measurement of `X(m)` anticommuting with `Z(z)` is a compatible case
(1). -/
theorem theorem_6 {n : ℕ} (ψ : Bits n → ℂ) (h3 : Is3PP ψ) (z : Bits n) (c : ZMod 2)
    (hstab : (Zs z).mulVec ψ = ((-1 : ℂ) ^ c.val) • ψ) (m : Bits n)
    (hanti : Xs m * Zs z = -(Zs z * Xs m)) :
    MeasCompatible (Xs m) ψ ∧ XCase1 ψ m := by sorry

end DCPSim
