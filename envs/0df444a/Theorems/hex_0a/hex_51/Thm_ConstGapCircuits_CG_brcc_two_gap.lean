-- Prove2me | Theorems.hex_0a.hex_51.Thm_ConstGapCircuits_CG_brcc_two_gap
-- name    : ConstGapCircuits.CG.brcc_two_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:48:15.037229+00:00
-- url     : https://prove2.me/theorems/0a511705-7732-54ef-99a7-cd9ca7f1077e
-- title:
--   Two-qubit brickwork Clifford circuit has spectral gap $1$
-- statement:
--   On $n=2$ qubits the brickwork random Clifford circuit consists of a single Haar-random gate from the local Clifford group $\mathrm{LCl}(\{0,1\},2)$, which is the whole special Clifford group $\mathrm{Cl}(2)$. Hence its law $\nu_{\mathrm{BRCC}}$ is the Haar probability measure on $\mathrm{Cl}(2)$, its moment operator in every continuous unitary representation $\rho$ equals the invariant projector $\Pi_\rho$, and
--
--   $$\Delta(\nu_{\mathrm{BRCC}},\mathrm{Cl}(2)) = \inf_{\rho}\bigl(1-\|M(\nu_{\mathrm{BRCC}},\rho)-\Pi_\rho\|\bigr)=1.$$
--
--   This is the boundary case $n=2$ of clause (4) of Theorem 1.3 of the source (the theorem's proof, Theorem 2.14, treats $n\ge3$; the mission description notes that the two-qubit Clifford case is Haar).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 1.3(4) and Definition 1.2 (Brickwork Random Clifford Circuit); mission note: the two-qubit Clifford case is Haar.

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks

namespace ConstGapCircuits

theorem CG.brcc_two_gap : spectralGap (brcc 2) = 1 := by sorry

end ConstGapCircuits
