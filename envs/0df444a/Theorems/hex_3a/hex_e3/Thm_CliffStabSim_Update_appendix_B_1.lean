-- Prove2me | Theorems.hex_3a.hex_e3.Thm_CliffStabSim_Update_appendix_B_1
-- name    : CliffStabSim.Update.appendix_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:30.704505+00:00
-- url     : https://prove2.me/theorems/3ae3fd7f-8cd0-5182-a551-4b3dd1c300a5
-- title:
--   Appendix B.1 — Eq. (91) implies Eq. (81): dressings commute or anticommute with every Clifford factor
-- statement:
--   Let $G_1,\dots,G_n$ be generators with fixed factorizations into Pauli and Clifford factors, $L_C$ the set of Clifford factors, $\mathcal D_P$ the set of Pauli dressings $D_C(E_P)=[E_P,C]$ of Clifford factors $C\in L_C$ by single-qubit Pauli errors $E_P$, and $\mathcal D\supseteq\mathcal D_P$ the set of all possible Pauli dressings: $[E,U]$ for every Pauli-or-hook error $E$ (a single-qubit Pauli or a Clifford factor) and every factor $U$, together with $(C^\dagger)^2$ for $C\in L_C$. If all elements of $\mathcal D_P$ mutually commute (Eq. (91)), then for every Clifford factor $C\in L_C$ and every $D\in\mathcal D$
--   $$[C,D]=CDC^\dagger D^\dagger=\pm I\qquad\text{(Eq. (81))}.$$
--
--   This removes the need to impose Eq. (90) separately: commuting dressings already (anti)commute with every Clifford factor.
--
--   Differences from the source:
--   - generalization: hypothesis Eq. (91): [D, D'] = I for all D, D' ∈ D → Eq. (91) only for the dressings D_C(E_P) of Clifford factors by single-qubit Pauli errors (`pauliDressings F`); reason: Definition 2 condition 2 imposes Eq. (91) on exactly these; Eq. (91) on all of D implies it, so the source's claim is the special case
--   - reading: D, 'the set of possible Pauli dressings produced by any single-qubit Pauli error or any Clifford error on the data qubits' (p. 15), with the (C†)² dressings of Sec. VI B 2 → `dressings F` = {[E, U] : E a Pauli-or-hook error, U a factor} ∪ {(C†)² : C ∈ L_C}; reason: Eqs. (77)-(80) and (92) give the dressings [E, U]; Sec. VI B 2 adds (C†)²
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Appendix B.1, Eqs. (B1)-(B4), p. 42; Eqs. (81), (91), pp. 15-16

import Mathlib
import Definitions.hex_8a.hex_7e.Def_CliffStabSim_Update_Factorization

open Matrix

namespace CliffStabSim.Update

/-- Appendix B.1 (arXiv:2609.16929v1, p. 42), Eq. (91) implies Eq. (81): if all Pauli dressings
`D_C(E_P)` of Clifford factors by single-qubit Pauli errors mutually commute, then every possible
Pauli dressing `D ∈ D` (including dressings by Clifford errors and the `(C†)²` dressings)
commutes or anticommutes with every Clifford factor: `[C, D] = ±I` (Eq. (81)). -/
theorem appendix_B_1 {n : ℕ} (F : FactoredGens n)
    (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D') :
    ∀ C ∈ LC F, ∀ D ∈ dressings F, gcomm C D = 1 ∨ gcomm C D = -1 := by sorry

end CliffStabSim.Update
