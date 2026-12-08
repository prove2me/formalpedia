-- Prove2me | Theorems.hex_2e.hex_85.Thm_QACTC0_theorem_24
-- name    : QACTC0.theorem_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:43.832611+00:00
-- url     : https://prove2.me/theorems/2e85318e-23ca-5e72-9675-0363f628d70d
-- title:
--   Theorem 24 — $\mathsf{BQAC}^0\not\subseteq\mathsf{AC}^0[p]$; if $\mathsf{ACC}^0\ne\mathsf{TC}^0$ then $\mathsf{BQAC}^0\not\subseteq\mathsf{ACC}^0$
-- statement:
--   **Theorem 24.** (i) For every prime $p$ there is a language in $\mathsf{BQAC}^0$ that is not in $\mathsf{AC}^0[p]$. (ii) If $\mathsf{ACC}^0\neq\mathsf{TC}^0$ (as classes of languages), then there is a language in $\mathsf{BQAC}^0$ that is not in $\mathsf{ACC}^0$.
--
--   Here $\mathsf{BQAC}^0$ is the published class `GeoQAC.Supplement.InQAC0` (constant-depth QAC circuits on polynomially many qubits, success probability at least $2/3$ on every input, $|0\rangle$ ancillas), and $\mathsf{AC}^0[p]$, $\mathsf{ACC}^0$, $\mathsf{TC}^0$ are the classical classes of p. 9 ($\mathrm{MOD}_p$ with residue $1$).
--
--   Differences from the source:
--   - encoding: languages → families `L : (n : ℕ) → (Fin n → Bool) → Bool`, one Boolean function per input length; reason: standing assumption (p. 9)
--   - encoding: $\mathsf{BQAC}^0$ (error at most $1/3$, p. 10) → published `GeoQAC.Supplement.InQAC0` (success $\ge2/3$, CZ-form QAC circuits, at most $k(n+1)^k$ qubits, $|0\rangle$ ancillas); reason: same class; CZ and Toffoli forms coincide up to one-qubit Hadamards
--   - encoding: $\mathsf{AC}^0[p]$, $\mathsf{ACC}^0$, $\mathsf{TC}^0$ (p. 9) → `InAC0Mod p`, `InACC0`, `InTC0`: acyclic gate lists over $\{\neg,\mathrm{AND},\mathrm{OR},\mathrm{MOD}_p\}$ (residue $1$, as printed on p. 8), resp. $\{\neg,(\mathrm{Th}_{\ge k})_{k\ge0}\}$, unbounded fanin and fanout, constant gates of arity $0$ allowed, depth at most $d$, at most $K(n+1)^K$ gates; reason: the paper's classes; arity-$0$ AND/OR/threshold gates are the constants, which every standard definition allows
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 24, p. 17

import Mathlib
import Definitions.hex_ab.hex_de.Def_GeoQAC_Supplement_InQAC0
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 24** (arXiv:2601.03243v1, p. 17). `BQAC⁰ ⊄ AC⁰[p]` for every prime `p`. Moreover, if
`ACC⁰ ≠ TC⁰`, then `BQAC⁰ ⊄ ACC⁰`. `BQAC⁰` is the published `GeoQAC.Supplement.InQAC0` (constant
depth, polynomially many qubits, success `≥ 2/3`, `|0⟩` ancillas). -/
theorem theorem_24 :
    (∀ p : ℕ, p.Prime →
      ∃ L : (n : ℕ) → (Fin n → Bool) → Bool, InQAC0 L ∧ ¬ InAC0Mod p L) ∧
    ({L : (n : ℕ) → (Fin n → Bool) → Bool | InACC0 L} ≠ {L | InTC0 L} →
      ∃ L : (n : ℕ) → (Fin n → Bool) → Bool, InQAC0 L ∧ ¬ InACC0 L) := by sorry

end QACTC0
