-- Prove2me | Theorems.hex_2b.hex_f8.Thm_HaagDuality2D_proposition_3_1_8
-- name    : HaagDuality2D.proposition_3_1_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:00.935177+00:00
-- url     : https://prove2.me/theorems/2bf822e6-e216-5bb4-8241-159aa90a66a9
-- title:
--   Proposition 3.1.8 — $J(x)=g^{-1/2}S(x)g^{1/2}$ is an involutive anticomultiplicative $*$-antihomomorphism
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with antipode $S$ and canonical grouplike element $g$, and let $J:A\to A$ be the linear map of Eq. (161),
--   $$J(x)=g^{-1/2}\,S(x)\,g^{1/2}.$$
--   Then
--   1. $J$ is a $*$-algebra antihomomorphism: $J(xy)=J(y)J(x)$, $J(x^*)=J(x)^*$ and $J(1)=1$;
--   2. $J$ is anticomultiplicative: $J(x)_{(1)}\otimes J(x)_{(2)}=J(x_{(2)})\otimes J(x_{(1)})$;
--   3. $J$ is involutive: $J\circ J=\mathrm{Id}$;
--   4. if $S^2=\mathrm{Id}$, then $J=S$.
--
--   The map $J$ defines the dual $*$-representation $\bar\Phi=(\Phi\circ J)^t$ used for the white tensors of the network.
--
--   Differences from the source:
--   - generalization: there exists a linear map $J$ with (1)–(3), and it equals $S$ when $S^2=\mathrm{Id}$ → the map $J(x)=g^{-1/2}S(x)g^{1/2}$ of Eq. (161) has (1)–(3) and equals $S$ when $S^2=\mathrm{Id}$; reason: Eq. (161) is the paper's construction (proof in Appendix B.1); the statement implies the existence claim
--   - encoding: the canonical grouplike element $g$ of Theorem B.1.7 in $J(x)=g^{-1/2}S(x)g^{1/2}$ → $g:=g_Lg_R^{-1}$ with $g_L=E_L(h)^{1/2}$, $g_R=E_R(h)^{1/2}$; reason: Proposition B.1.8 (quoted from [5]) identifies the canonical grouplike element with $g_Lg_R^{-1}$
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 13, Proposition 3.1.8 (with Eq. (161), p. 62)

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Proposition 3.1.8 (for the map `J(x) = g^{-1/2} S(x) g^{1/2}` of Eq. (161)). -/
theorem proposition_3_1_8 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) :
    (∀ x y : A, P.J (x * y) = P.J y * P.J x) ∧ (∀ x : A, P.J (star x) = star (P.J x)) ∧
      P.J 1 = 1 ∧
    P.hA.IsAnticomultiplicative P.J ∧
    (∀ x : A, P.J (P.J x) = x) ∧
    (P.hA.antipode ∘ₗ P.hA.antipode = LinearMap.id → P.J = P.hA.antipode) := by sorry

end HaagDuality2D
