-- Prove2me | Theorems.hex_47.hex_a8.Thm_BHPRindler_qp_eq_ea_complement
-- name    : BHPRindler.qp_eq_ea_complement
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:33.329194+00:00
-- url     : https://prove2.me/theorems/47a88437-72a2-5134-9955-0560347224f9
-- title:
--   Main result (Sec. 2.2) — $Q_p(\mathrm{id},E)$ equals the entanglement-assisted quantum capacity $Q_E(E_c)$
-- statement:
--   For every finite-dimensional channel $E:A\to E$ with isometric extension $V:A\to E\otimes E_c$, the private quantum capacity of the wiretap channel $(\mathrm{id}_A,E)$ equals the operational entanglement-assisted quantum capacity of the complementary channel: $Q_p(\mathrm{id},E)=Q_E(E_c)$ (the paper obtains it from Theorem 5 and the formula $Q_E(N)=\frac12\max I(A';B)$ of Bennett–Shor–Smolin–Thapliyal [6]).
--
--   Differences from the source:
--   - reading: Hilbert spaces of Section 2 (dimension unstated) → finite index types (finite-dimensional systems); reason: Section 2 is read for finite dimensions: the converse uses Lemma 9 (Alicki–Fannes), stated for finite-dimensional systems, and the max of Theorem 5 is attained; declared in the plan
--   - encoding: Q_E(E_c), the entanglement-assisted quantum capacity of [6] → eaQuantumCapacity: supremum of rates achievable with entanglement-assisted entanglement transmission codes (assistance Φ_e of any finite dimension); reason: the operational definition of [6]; not defined by its formula
--   - encoding: Hilbert space A → nonempty finite index type a; reason: dim A ≥ 1
--   - encoding: quantum channels (completely positive trace-preserving maps) → Kraus families: WildeQIT.QChannel for the given finite-dimensional channels, the countable KrausChannel for encoders and decoders; reason: Choi–Kraus theorem: the same channels
--   - encoding: capacity = supremum of achievable rates, codes with ⌊nQ⌋ qubits → sSup in EReal of the real achievable rates, ⌊nQ⌋ as Nat.floor (every rate ≤ 0 is achieved by the trivial 0-qubit code); reason: Lean convention; the set is nonempty and the value is the same; EReal avoids the junk value of a real sSup
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Main result (Sec. 2.2, PDF 8): Qp(id, E) = Q_E(E_c), p. 8

import Mathlib
import Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Main result, Sec. 2.2** (arXiv:1007.0997v3, p. 8; introduction p. 4). For every
finite-dimensional channel `E : A → E` with isometric extension `V : A → E ⊗ E_c`, the private
quantum capacity of the wiretap channel `(id_A, E)` equals the (operational)
entanglement-assisted quantum capacity of the complementary channel:
`Q_p(id, E) = Q_E(E_c)`. -/
theorem qp_eq_ea_complement {a e f : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (E : WildeQIT.QChannel a e) (V : Matrix (e × f) a ℂ) (hV : IsIsoExt V E) :
    privateQuantumCapacity (idFam a) (qfam E) = eaQuantumCapacity (compFam V) := by sorry

end BHPRindler
