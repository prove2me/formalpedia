-- Prove2me | Theorems.hex_0e.hex_85.Thm_QACTC0_fact_14
-- name    : QACTC0.fact_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:12.997487+00:00
-- url     : https://prove2.me/theorems/0e8504b2-e160-5972-813f-5016d91d5a28
-- title:
--   Fact 14 — symmetric functions on $\mathrm{polylog}(n)$ bits in exact constant-depth $\mathrm{poly}(n)$-size QAC
-- statement:
--   **Fact 14** ([HŠ05, TT16]). For every exponent $c$ there are a depth $D$ and a constant $K$ such that for every $n$, every $m\le(\lfloor\log_2 n\rfloor+1)^c$ and every symmetric $f:\{0,1\}^m\to\{0,1\}$, some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits computes $f$ exactly from $|0\rangle$ ancillas.
--
--   Differences from the source:
--   - reading: $m\le\mathrm{polylog}(n)$ → $m\le(\lfloor\log_2 n\rfloor+1)^c$ for an exponent $c$ fixed before the depth and size constants; reason: polylog is a fixed power of $\log n$; the $+1$ avoids $\log 1=0$ and changes no class
--   - reading: $f$ symmetric, constant-depth $\mathrm{poly}(n)$-size circuit → one depth $D$ and one $K$ for all $n$, $m$ and symmetric $f$; reason: constants of a constant-depth polynomial-size statement are chosen before the instance (standing assumption)
--   - encoding: computed exactly → published `GeoQAC.ComputesExactly` from $|0\rangle$ ancillas, garbage allowed; reason: 'exactly decides' (p. 9)
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Fact 14, p. 13

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Fact 14** ([HŠ05, TT16]; arXiv:2601.03243v1, p. 13). Let `f : {0,1}^m → {0,1}` be symmetric and
`m ≤ polylog(n)`. Then `f` is computed exactly by a constant-depth `poly(n)`-size QAC circuit:
for every exponent `c`, one depth `D` and one `K` serve every `n`, every `m ≤ (⌊log₂ n⌋ + 1)^c` and
every symmetric `f` on `m` bits (exact computation from `|0⟩` ancillas, published
`GeoQAC.ComputesExactly`). -/
theorem fact_14 (c : ℕ) :
    ∃ D K : ℕ, ∀ n m : ℕ, m ≤ (Nat.log 2 n + 1) ^ c →
      ∀ f : (Fin m → Bool) → Bool, IsSymmetric f →
        ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin m ↪ Fin q) (out : Fin q),
          q ≤ K * (n + 1) ^ K ∧ ComputesExactly C inp (fun _ => ket0) out f := by sorry

end QACTC0
