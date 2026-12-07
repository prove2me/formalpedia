-- Prove2me | Theorems.hex_1d.hex_5b.Thm_HaagDuality2D_lemma_B_2_3
-- name    : HaagDuality2D.lemma_B_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:01.878667+00:00
-- url     : https://prove2.me/theorems/1d5bfdfb-c470-55d6-bec3-6a7ae688d5aa
-- title:
--   Lemma B.2.3 — the index element $\imath$ is invertible, positive, $S$-invariant and hypercentral
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with Haar integral $h$, and $g_L=E_L(h)^{1/2}$, $g_R=E_R(h)^{1/2}$ the factors of the canonical grouplike element. The element
--   $$\imath:=\varepsilon_L(h\,g_L^{-2})$$
--   satisfies $\imath=\varepsilon_R(g_R^{-2}h)$, and $\imath$ is invertible, positive, invariant under the antipode ($S(\imath)=\imath$) and hypercentral ($\imath\in A^L\cap A^R\cap\mathrm{Center}\,A$).
--
--   The element $\imath$ is the Watatani index of the Haar conditional expectations; it normalizes the pulling-through element $\Omega$.
--
--   Differences from the source:
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 63, Lemma B.2.3

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Lemma B.2.3. -/
theorem lemma_B_2_3 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) :
    P.iota = P.hA.epsR (P.gR ^ (-2 : ℝ) * P.haar) ∧
    IsUnit P.iota ∧ 0 ≤ P.iota ∧ P.hA.antipode P.iota = P.iota ∧ P.iota ∈ P.hA.Hyp := by sorry

end HaagDuality2D
