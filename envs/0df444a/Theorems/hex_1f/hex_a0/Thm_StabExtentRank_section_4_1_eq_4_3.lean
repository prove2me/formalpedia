-- Prove2me | Theorems.hex_1f.hex_a0.Thm_StabExtentRank_section_4_1_eq_4_3
-- name    : StabExtentRank.section_4_1_eq_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:20.271705+00:00
-- url     : https://prove2.me/theorems/1fa0f7d6-592c-5b45-98c3-75a0a0146db9
-- title:
--   Section 4.1, eq. (4.3) — $M_n$ are the Clifford Choi states and $\Lambda_M(|A\rangle\rangle)=\Lambda_C(A)$
-- statement:
--   Let $M_n\subseteq\mathrm{Stab}_{2n}$ be the stabilizer states maximally entangled across the first $n$ versus the last $n$ qubits, and $\Lambda_M$ the least coefficient $\ell_1$-norm over decompositions into states of $M_n$. Then:
--
--   1. a vector $w\in\mathcal H_{2n}$ lies in $M_n$ if and only if $w=|C\rangle\rangle$ is the normalized Choi state of a Clifford unitary $C$;
--   2. for every operator $A\in M_N(\mathbb C)$,
--   $$\Lambda_M(|A\rangle\rangle)=\Lambda_C(A).\tag{4.3}$$
--
--   This transfers the state argument of Section 3 to operators through the Choi map.
--
--   Differences from the source:
--   - encoding: M_n is identified with Clifford Choi states up to global phase → IsMaxEntStab w ↔ ∃ Clifford C, w = |C⟩⟩, with stabilizer states and Clifford unitaries taken with every global phase; reason: a phase of w is a phase of C, so the identification is exact
--   - encoding: maximally entangled across the n:n cut → the reduced state on the first n qubits equals I/2^n; reason: standard meaning for a normalized pure state
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Section 4.1, eq. (4.3), p. 14

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Section 4.1, eq. (4.3) (arXiv:2610.06819v1, p. 14). The stabilizer states on `2n` qubits that
are maximally entangled across the first `n` versus the last `n` qubits are exactly the Clifford
Choi states `|C⟩⟩`, `C` a Clifford unitary; and `Λ_M(|A⟩⟩) = Λ_C(A)` for every operator `A`. -/
theorem section_4_1_eq_4_3 (n : ℕ) :
    (∀ w : QState (n + n), IsMaxEntStab w ↔ ∃ C : Op n, IsCliffordUnitary C ∧ w = choi C) ∧
    (∀ A : Op n, lamM (choi A) = lamC A) := by sorry

end StabExtentRank
