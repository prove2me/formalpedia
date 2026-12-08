-- Prove2me | Theorems.hex_12.hex_5f.Thm_MultiQHT_proposition_D_1
-- name    : MultiQHT.proposition_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:57.19189+00:00
-- url     : https://prove2.me/theorems/125fb0e2-e641-5151-8f0d-7f1d42ced623
-- title:
--   Proposition D.1 — supremum representation of $\operatorname{Tr}[A^{1-s}B^s]$, attained at $Y=A^{1-s}B^s$
-- statement:
--   For positive semidefinite trace-class $A,B$ on a separable Hilbert space and $s\in[0,1]$:
--   $$\operatorname{Tr}[A^{1-s}B^s]=\sup_{Y=A^0YB^0}\{\operatorname{Tr}[Y+Y^\dagger]-\operatorname{Tr}[Y^\dagger A^{-(1-s)}YB^{-s}]\},$$
--   with negative powers in the pseudo-inverse sense. The supremum is attained at $Y=A^{1-s}B^s$, which is feasible.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: spectral decompositions A = Σ a_i|u_i⟩⟨u_i|, B = Σ b_j|v_j⟩⟨v_j| defining the Nussbaum–Szkoła distributions (Definition 2.1) → arbitrary complete orthonormal eigenbases (HilbertBasis u, eigenvalues a with A u_i = a_i u_i, zero eigenvalues included), the statement holding for every choice; reason: every Nussbaum–Szkoła quantity used is independent of the choice of eigenbasis, and such eigenbases exist for positive trace-class operators; the paper quantifies over any decomposition
--   - encoding: Tr[Y†A^{−(1−s)}YB^{−s}] with pseudo-inverse negative powers → Σ_{a_i ≠ 0, b_j ≠ 0} |⟨u_i|Y|v_j⟩|² a_i^{−(1−s)} b_j^{−s} ∈ [0, ∞] in the eigenbases, objective in EReal; reason: the trace in the basis v of the positive operator (A^{−(1−s)/2}YB^{−s/2})†(…); x^{−0} = 1 on the support as in (12); value +∞ allowed in infinite dimension
--   - encoding: sup … and "attained at Y = A^{1−s}B^s" → IsGreatest of the set of objective values over bounded Y with Y = A⁰YB⁰, plus feasibility of A^{1−s}B^s and the value of the objective there; reason: IsGreatest is "supremum attained"; a finite quadratic term forces Y trace class, so bounded Y gives the same supremum
--   - encoding: A^{1−s}, B^s for s ∈ [0,1] with A⁰ the support projection → qPow (CFC power, support projection at exponent 0); reason: the paper's convention (12)
-- source:
--   arXiv:2606.06246v1, Proposition D.1, p. 26

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace
open scoped ENNReal

/-!
Proposition D.1 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 26: the supremum
representation of `Tr[A^{1−s} B^s]` for positive semidefinite trace-class `A, B` and `s ∈ [0, 1]`.
Powers are `qPow` (12) (`A^0 = A⁰` the support projection); the negative powers in
`Tr[Y† A^{−(1−s)} Y B^{−s}]` are pseudo-inverse powers, computed in arbitrary complete orthonormal
eigenbases `(u, a)`, `(v, b)` of `A`, `B` (value in `[0, ∞]`, so the objective is `EReal`-valued).
-/

namespace MultiQHT

/-- Proposition D.1 (209): `Tr[A^{1−s}B^s] = sup_{Y = A⁰YB⁰} {Tr[Y + Y†] − Tr[Y† A^{−(1−s)} Y B^{−s}]}`
and the supremum is attained at `Y = A^{1−s} B^s` (which is feasible). -/
theorem proposition_D_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {x : EReal | ∃ Y : H →L[ℂ] H, Y = supportProj A * Y * supportProj B ∧
        x = ((basisOperatorTrace (Y + star Y)).re : EReal)
          - ((quadPowInv (1 - s) s a u b v Y : ℝ≥0∞) : EReal)}
      ((basisOperatorTrace (qPow A (1 - s) * qPow B s)).re : EReal) ∧
    qPow A (1 - s) * qPow B s = supportProj A * (qPow A (1 - s) * qPow B s) * supportProj B ∧
    ((basisOperatorTrace (qPow A (1 - s) * qPow B s + star (qPow A (1 - s) * qPow B s))).re : EReal)
        - ((quadPowInv (1 - s) s a u b v (qPow A (1 - s) * qPow B s) : ℝ≥0∞) : EReal) =
      ((basisOperatorTrace (qPow A (1 - s) * qPow B s)).re : EReal) := by sorry

end MultiQHT
