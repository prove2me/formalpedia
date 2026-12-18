-- Prove2me | Theorems.hex_35.hex_50.Thm_QACTC0_theorem_7
-- name    : QACTC0.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:04.959984+00:00
-- url     : https://prove2.me/theorems/35500c7f-77fe-50ba-aa67-9349f61c01a6
-- title:
--   Theorem 7 (corrected: depth $c_0(d+1)(k+1)$, size $c_0(s+1)(k+1)$) — exact amplitude amplification in constant depth
-- statement:
--   **Theorem 7** ([Gro98, BHMT02]). There is an absolute constant $c_0$ such that the following holds. Let $V$ be a depth-$d$ QAC circuit of size $s$ on $n+1$ qubits with
--   $$V|0^n\rangle|0\rangle=\sin\theta\,|\psi_0\rangle|0\rangle+\cos\theta\,|\psi_1\rangle|1\rangle,\qquad \theta=\frac{\pi}{4k+2},\ k\in\mathbb N,$$
--   for $n$-qubit states $|\psi_0\rangle,|\psi_1\rangle$. Then there is a QAC circuit $C$ on the same $n+1$ qubits, of depth at most $c_0(d+1)(k+1)$ and size at most $c_0(s+1)(k+1)$, with $C|0^n\rangle|0\rangle=|\psi_0\rangle|0\rangle$.
--
--   Differences from the source:
--   - correction: depth $O(dk)$ and size $O(sk)$ → depth $\le c_0(d+1)(k+1)$ and size $\le c_0(s+1)(k+1)$, one absolute $c_0$; reason: boundary: at $k=0$ ($\theta=\pi/2$, $C=V$) or $d=0$ the printed bounds are $0$, which no circuit meets (the proof's $C=(R_2R_1)^kV$ has depth $\ge d$); for $d,k\ge1$, $(d+1)(k+1)\le4dk$, so no other case changes
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: size $s$ = number of gates and qubits (p. 9) → `qacSize` = qubits + generalized-CZ gates + non-identity one-qubit gates; reason: the paper's definition in the CZ model
--   - encoding: states $|\psi_0\rangle,|\psi_1\rangle$; flag qubit last → unit vectors `ψ₀ ψ₁`; flag on `Fin.last n` (`withFlag`); reason: same objects
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 7, p. 11

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 7** ([Gro98, BHMT02]; arXiv:2601.03243v1, p. 11). Exact amplitude amplification: if a
depth-`d` QAC circuit `V` of size `s` maps `|0^n⟩|0⟩` to `sin θ |ψ₀⟩|0⟩ + cos θ |ψ₁⟩|1⟩` with
`θ = π/(4k+2)`, `k ∈ ℕ`, then a QAC circuit `C` of depth `O(dk)` and size `O(sk)` maps `|0^n⟩|0⟩` to
`|ψ₀⟩|0⟩`.

Corrected boundary: one absolute constant `c₀` with depth `≤ c₀(d+1)(k+1)` and size
`≤ c₀(s+1)(k+1)` (the printed `O(dk)`, `O(sk)` are `0` at `k = 0` or `d = 0`, which no circuit
meets; for `d, k ≥ 1` the two bounds are equivalent). `ψ₀, ψ₁` are states (unit vectors); the flag
is the last qubit; `C` acts on the same `n + 1` qubits; size is `qacSize` (qubits + gates). -/
theorem theorem_7 :
    ∃ c₀ : ℕ, ∀ (n d k : ℕ) (V : QACCircuit (Fin (n + 1)) d) (ψ₀ ψ₁ : (Fin n → Bool) → ℂ),
      IsUnitVec ψ₀ → IsUnitVec ψ₁ →
      V.matrix *ᵥ basisVec (fun _ => false) =
        ((Real.sin (Real.pi / (4 * k + 2)) : ℝ) : ℂ) • withFlag ψ₀ false +
          ((Real.cos (Real.pi / (4 * k + 2)) : ℝ) : ℂ) • withFlag ψ₁ true →
      ∃ (D : ℕ) (C : QACCircuit (Fin (n + 1)) D),
        D ≤ c₀ * (d + 1) * (k + 1) ∧ qacSize C ≤ c₀ * (qacSize V + 1) * (k + 1) ∧
        C.matrix *ᵥ basisVec (fun _ => false) = withFlag ψ₀ false := by sorry

end QACTC0
