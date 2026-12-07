-- Prove2me | Theorems.hex_16.hex_f6.Thm_HaagDuality2D_theorem_4_1_4
-- name    : HaagDuality2D.theorem_4_1_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:06.645509+00:00
-- url     : https://prove2.me/theorems/16f6e094-381a-57dd-95a1-6bbb00b168a3
-- title:
--   Theorem 4.1.4 — Haag duality $\pi(\mathcal A_\Gamma)''=\pi(\mathcal A_{\Gamma^c})'$ for every cone-like region (corrected: Eq. (105))
-- statement:
--   Let $A$ be a biconnected C\*-weak Hopf algebra with a faithful $*$-representation $(H,\Phi)$, let $\omega_0$ be the frustration-free state of the two-dimensional tensor network model for the interaction $\Theta$ of Theorem 3.6.1 (by Corollary 3.7.3 it exists, is unique and is pure), and let $(\mathcal H,\pi,\Omega)$ be its GNS triple. Then for every cone-like region $\Gamma\subset\mathbb R^2$ (Definition 4.1.1)
--   $$\pi(\mathcal A_\Gamma)''=\pi(\mathcal A_{\Gamma^c})'.$$
--
--   This is the paper's central result: both main results, approximate Haag duality (Corollary 4.1.5) and Haag duality on the coarse-grained lattice (Corollary 4.1.6), follow from it.
--
--   Differences from the source:
--   - encoding: $\omega_0$, the unique frustration-free state of Corollary 3.7.3 → any state $\omega$ that is frustration free for $\Theta$; reason: by Corollary 3.7.3 the frustration-free state exists and is unique, so $\omega=\omega_0$; existence and uniqueness are the milestone Corollary 3.7.3, not hypotheses
--   - encoding: the GNS triple of $\omega_0$ → any GNS triple $(\mathcal H,\pi,\Omega)$ of $\omega$; reason: the GNS triple is unique up to unitary equivalence and the conclusion is invariant under it
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - correction: Eq. (105): $C_{\kappa'}\subseteq\Gamma\subseteq C_{\kappa'}$ → $C_\kappa\subseteq\Gamma\subseteq C_{\kappa'}$ for some cones $C_\kappa,C_{\kappa'}$; reason: as printed $\Gamma$ would equal a cone, which is never the region between two staircase paths, so no cone-like region would exist; the figure on p. 39 (inner angle $\kappa$, outer angle $\kappa'$) and Lemma A.0.2 use an inner and an outer cone
--   - reading: Definition 4.1.1: $L_1\cap L_2=\emptyset$ → $L_1\cap L_2=\{a\}$; reason: both paths start at $a$, so the intersection always contains $a$
--   - encoding: the open region between $L_1$ and $L_2$, taken counterclockwise from $L_1$ to $L_2$ → the connected component of $\mathbb R^2\setminus(L_1\cup L_2)$ containing the point at distance $\sqrt2/4$ from $a$, $45^\circ$ counterclockwise from the first step of $L_1$; reason: near $a$ only the first segments of the paths are present, so this point lies in the sector swept counterclockwise from $L_1$ to $L_2$
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 42, Theorem 4.1.4

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Theorem 4.1.4 (goal): let `A` be a biconnected C*-weak Hopf algebra with a faithful
∗-representation `(H, Φ)`, `ω` the frustration-free state of the interaction `Θ` of
Theorem 3.6.1 (by Corollary 3.7.3 this is the unique such state `ω₀`, and it is pure), and
`(ℋ, π, Ω)` a GNS triple of `ω`. Then for every cone-like region `Γ ⊂ ℝ²`,
`π(A_Γ)'' = π(A_{Γᶜ})'`. -/
theorem theorem_4_1_4 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (hbic : P.IsBiconnected)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω : QLState (Dir → Fin n)) (hω : ω.IsFrustrationFree (P.Theta Φ))
    (π : QLRep (Dir → Fin n) ℋ) (Ωv : ℋ) (hGNS : IsGNS ω π Ωv)
    (Γ : Set (ℝ × ℝ)) (hΓ : IsConeLikeRegion Γ) :
    vN π (latticePts Γ) = commutant π (latticePts Γᶜ) := by sorry

end HaagDuality2D
