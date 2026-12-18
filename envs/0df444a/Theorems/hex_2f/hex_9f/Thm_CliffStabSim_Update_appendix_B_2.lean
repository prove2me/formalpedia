-- Prove2me | Theorems.hex_2f.hex_9f.Thm_CliffStabSim_Update_appendix_B_2
-- name    : CliffStabSim.Update.appendix_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:30.837677+00:00
-- url     : https://prove2.me/theorems/2f9f2f14-a76b-5375-b133-8ddc1e6ec867
-- title:
--   Appendix B.2 — Eq. (91) implies Eq. (93): $[C,C']$ is a Pauli commuting with every dressing
-- statement:
--   With $L_C$, $\mathcal D_P$ and $\mathcal D$ as in Appendix B.1, suppose all elements of $\mathcal D_P$ mutually commute (Eq. (91)). Then for any two Clifford factors $C,C'\in L_C$:
--
--   1. the group commutator $[C,C']$ is a Pauli operator up to a phase;
--   2. $[C,C']$ commutes with every possible Pauli dressing $D\in\mathcal D$:
--   $$[[C,C'],D]=I\qquad\text{(Eq. (93))}.$$
--
--   Since $CC'C^\dagger=[C,C']C'$, this says the dressing of a Clifford factor by a Clifford (hook) error is again a Pauli dressing compatible with Eq. (91), without assuming Eq. (76).
--
--   Differences from the source:
--   - generalization: hypothesis Eq. (91): [D, D'] = I for all D, D' ∈ D → Eq. (91) only for the dressings D_C(E_P) of Clifford factors by single-qubit Pauli errors (`pauliDressings F`); reason: Definition 2 condition 2 imposes Eq. (91) on exactly these; Eq. (91) on all of D implies it, so the source's claim is the special case
--   - reading: D, 'the set of possible Pauli dressings produced by any single-qubit Pauli error or any Clifford error on the data qubits' (p. 15), with the (C†)² dressings of Sec. VI B 2 → `dressings F` = {[E, U] : E a Pauli-or-hook error, U a factor} ∪ {(C†)² : C ∈ L_C}; reason: Eqs. (77)-(80) and (92) give the dressings [E, U]; Sec. VI B 2 adds (C†)²
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Appendix B.2, Eqs. (B5)-(B13), p. 42; Eqs. (92)-(93), p. 16

import Mathlib
import Definitions.hex_8a.hex_7e.Def_CliffStabSim_Update_Factorization

open Matrix

namespace CliffStabSim.Update

/-- Appendix B.2 (arXiv:2609.16929v1, p. 42), Eq. (91) implies Eq. (93): if all Pauli dressings
`D_C(E_P)` mutually commute, then for any two Clifford factors `C, C'` the commutator `[C, C']`
is a Pauli operator up to a phase and commutes with every possible Pauli dressing `D ∈ D`
(Eq. (93)). -/
theorem appendix_B_2 {n : ℕ} (F : FactoredGens n)
    (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D') :
    ∀ C ∈ LC F, ∀ C' ∈ LC F,
      IsPauliUpToPhase (gcomm C C') ∧ ∀ D ∈ dressings F, Commute (gcomm C C') D := by sorry

end CliffStabSim.Update
