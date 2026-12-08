-- Prove2me | Theorems.hex_34.hex_15.Thm_StabPolytopeMagic_eq_A6
-- name    : StabPolytopeMagic.eq_A6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:37.617479+00:00
-- url     : https://prove2.me/theorems/3415d113-0254-5745-989c-94412e7090ae
-- title:
--   Eq. (A6) (proof of Theorem 1) — Pauli-compression recursion $d(q-Q_{d/2})\le 2t-Q_{d/2}q-1$ and $q\le d$ on $\Lambda_n$
-- statement:
--   Let $n\ge1$, $d=2^n$, $A\in\Lambda_n$, $q=\mathrm{Tr}(A^2)$, $t=\mathrm{Tr}(A^3)$ and $M=Q_{d/2}$ (the value of $Q$ for $n-1$ qubits). Then
--   $$d(q-M)\le 2t-Mq-1\qquad(A6),$$
--   and $q\le d$.
--
--   Differences from the source:
--   - reading: M = Q_{d/2} for A ∈ Λ_n (no range of n stated) → every n ≥ 1, with M = Q (n − 1); at n = 1 this is the 0-qubit value Q_1 = 1; reason: the paper states (A6) for every A ∈ Λ_n; at n = 1 the inequality holds with equality (A = (I + xX + yY + zZ)/2 gives d(q − 1) = r² − 1 = 2t − q − 1)
--   - encoding: Q_{d/2} = max_{A∈Λ_{n−1}} Tr(A²); Tr(A²), Tr(A³) → Q (n − 1) as a real sSup; real parts of the traces; reason: Λ_{n−1} is compact, so the sSup is the maximum (its boundedness is stated in Eq. (A12)); traces of powers of a Hermitian matrix are real
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (A6) (proof of Theorem 1), p. 7

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (A6) (proof of Theorem 1), arXiv:2609.03944v3, p. 7 (Pauli-compression recursion). Let
`A ∈ Λ_n`, `q = Tr(A²)`, `t = Tr(A³)` and `M = Q_{d/2}` (the value for `n − 1` qubits). Then
`d(q − M) ≤ 2t − Mq − 1`, and `q ≤ d`. -/
theorem eq_A6 (n : ℕ) (hn : 1 ≤ n) (A : Mat n) (hA : A ∈ Lambda n) :
    (2 : ℝ) ^ n * ((A * A).trace.re - Q (n - 1)) ≤
        2 * (A * A * A).trace.re - Q (n - 1) * (A * A).trace.re - 1 ∧
      (A * A).trace.re ≤ (2 : ℝ) ^ n := by sorry

end StabPolytopeMagic
