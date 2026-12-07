-- Prove2me | Theorems.hex_2d.hex_b5.Thm_HaagDuality2D_lemma_3_4_6
-- name    : HaagDuality2D.lemma_3_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:05.411502+00:00
-- url     : https://prove2.me/theorems/2db58dee-b101-531e-851c-3eb0e3346fd2
-- title:
--   Lemma 3.4.6 — moving the weights $\xi_L^\theta,\xi_R^\theta,\hat\xi_R^\theta$ around a plaquette
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra with a faithful $*$-representation $\Phi$ on $H=\mathbb C^n$. Consider a single plaquette with sites $z$ (bottom-left), $z+(1,0)$ (bottom-right), $z+(0,1)$ (top-left), $z+(1,1)$ (top-right), the tensor $\Phi_{\partial x}(\Omega)$ at each site, the four inner edges contracted and the eight outer legs open. For every $\theta\in\mathbb R$ the following networks are equal:
--   1. $\Phi(\xi_L^\theta)$ on the top inner edge;
--   2. $\Psi(\hat\xi_R^\theta)$ inserted into the virtual ring of the top-left site at its corner facing the plaquette (between its bottom and right legs);
--   3. $\Phi(\xi_L^\theta)$ on the left inner edge;
--   4. $\Psi(\hat\xi_R^\theta)$ at the bottom-left site's corner facing the plaquette (between its right and top legs);
--   5. $\Phi(\xi_R^\theta)$ on the bottom inner edge;
--   6. $\Psi(\hat\xi_R^\theta)$ at the bottom-right site's corner (between its top and left legs);
--   7. $\Phi(\xi_R^\theta)$ on the right inner edge;
--   8. $\Psi(\hat\xi_R^\theta)$ at the top-right site's corner (between its left and bottom legs).
--
--   In particular, with $\Phi(\xi^{1/2})$ on all four inner edges and $\Psi(\hat\xi_R^{-1})$ at any one of the four corners, the network equals, with $g=\xi_L\xi_R^{-1}$ and $\Phi(\xi^{1/2})$ on the remaining inner edges: $\Phi(g^{1/2})$ on the right edge; $\Phi(g^{1/2})$ on the bottom edge; $\Phi(g^{-1/2})$ on the left edge; $\Phi(g^{-1/2})$ on the top edge; and $\Phi(\xi_R^{1/2})$ on the top edge together with $\Phi(\xi_L^{1/2})$ on the right edge.
--
--   These local moves let the weights of the network be redistributed between edges and plaquettes.
--
--   Differences from the source:
--   - reading: the diagrams of Lemma 3.4.6 (a single plaquette with one weight placed on an inner edge or on a virtual loop at a corner) → networks of the bare tensors $\Phi_{\partial x}(\Omega)$ on the plaquette; an operator on an inner edge acts along the edge (head index, tail index); a corner weight $\Psi(\hat\xi_R^\theta)$ is inserted into that site's virtual ring at the corner facing the plaquette, i.e. $\hat\xi_R^\theta$ is inserted at that position of the convolution product; reason: Eqs. (50)–(51): $\operatorname{Tr}(b(x)\Psi(f_1)\cdots\Psi(f_m))=\langle f_1\cdots f_m,x\rangle$; the figure on p. 23 places the corner weights on the arc of the site's ring facing the plaquette interior
--   - encoding: '$\cdots$' in the second chain → the five displayed edge configurations and the four corner positions; reason: the elided terms are further placements of the same kind
--   - reading: $(H,\Phi)$ a faithful $*$-representation, $\Phi:A\to\operatorname{End}H$ a $*$-algebra homomorphism → $H=\mathbb C^n$ and $\Phi:A\to M_n(\mathbb C)$ an injective unital $*$-homomorphism; reason: every finite-dimensional Hilbert space is unitarily $\mathbb C^n$; representations of the unital algebra $A$ are unital (Section 3.2 notes $\Phi_{(1,\dots,n)}(1)\neq\mathrm{Id}$ only because $\Delta$ is not unit-preserving)
--   - encoding: operators on tensor products of copies of $H$ and $H^*$; iterated coproducts $\Delta^{(m-1)}$ → matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, transposes as transposed matrices); $\Delta^{(m-1)}$ paired with functionals as iterated convolution products; reason: standard identifications; no instance changes
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 23, Lemma 3.4.6

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Lemma 3.4.6. On the single plaquette `plaq z` (sites `z` bottom-left, `z + (1,0)`
bottom-right, `z + (0,1)` top-left, `z + (1,1)` top-right), the network of the tensors
`Φ_{∂x}(Ω)` with the weight `ξ_L^θ` on the top inner edge equals the one with `ξ̂_R^θ` inserted
into the virtual ring of the top-left site at its corner facing the plaquette, equals `ξ_L^θ` on
the left inner edge, equals `ξ̂_R^θ` at the bottom-left corner, `ξ_R^θ` on the bottom inner edge,
`ξ̂_R^θ` at the bottom-right corner, `ξ_R^θ` on the right inner edge, `ξ̂_R^θ` at the top-right
corner, for every real `θ`. In particular, with `ξ^{1/2}` on the four inner edges and `ξ̂_R^{-1}`
at any one of the four corners, the network equals the one with `g^{1/2}` on the right edge (and
`ξ^{1/2}` on the other three), with `g^{1/2}` on the bottom edge, with `g^{-1/2}` on the left
edge, with `g^{-1/2}` on the top edge, and with `ξ_R^{1/2}` on the top and `ξ_L^{1/2}` on the right
edge (`ξ^{1/2}` on the left and bottom edges); `g = ξ_L ξ_R⁻¹`. -/
theorem lemma_3_4_6 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (z : Site) :
    (∀ θ : ℝ,
      P.plaqNet Φ z (weightOn (plaqTop z) (Φ (P.xiL ^ θ))) (fun _ => none) =
        P.plaqNet Φ z (fun _ => 1) (insAt (z + (0, 1)) 2 (P.xiRhat ^ θ)) ∧
      P.plaqNet Φ z (fun _ => 1) (insAt (z + (0, 1)) 2 (P.xiRhat ^ θ)) =
        P.plaqNet Φ z (weightOn (plaqLeft z) (Φ (P.xiL ^ θ))) (fun _ => none) ∧
      P.plaqNet Φ z (weightOn (plaqLeft z) (Φ (P.xiL ^ θ))) (fun _ => none) =
        P.plaqNet Φ z (fun _ => 1) (insAt z 3 (P.xiRhat ^ θ)) ∧
      P.plaqNet Φ z (fun _ => 1) (insAt z 3 (P.xiRhat ^ θ)) =
        P.plaqNet Φ z (weightOn (plaqBottom z) (Φ (P.xiR ^ θ))) (fun _ => none) ∧
      P.plaqNet Φ z (weightOn (plaqBottom z) (Φ (P.xiR ^ θ))) (fun _ => none) =
        P.plaqNet Φ z (fun _ => 1) (insAt (z + (1, 0)) 4 (P.xiRhat ^ θ)) ∧
      P.plaqNet Φ z (fun _ => 1) (insAt (z + (1, 0)) 4 (P.xiRhat ^ θ)) =
        P.plaqNet Φ z (weightOn (plaqRight z) (Φ (P.xiR ^ θ))) (fun _ => none) ∧
      P.plaqNet Φ z (weightOn (plaqRight z) (Φ (P.xiR ^ θ))) (fun _ => none) =
        P.plaqNet Φ z (fun _ => 1) (insAt (z + (1, 1)) 1 (P.xiRhat ^ θ))) ∧
    (let inner : Finset Edge := {plaqTop z, plaqBottom z, plaqLeft z, plaqRight z}
     let w : Edge → Matrix (Fin n) (Fin n) ℂ := fun e =>
       if e ∈ inner then Φ (P.xi ^ ((1 / 2) : ℝ)) else 1
     let upd : Edge → Matrix (Fin n) (Fin n) ℂ → Edge → Matrix (Fin n) (Fin n) ℂ :=
       fun e₀ K e => if e = e₀ then K else w e
     P.plaqNet Φ z w (insAt (z + (0, 1)) 2 (P.xiRhat ^ (-1 : ℝ))) =
        P.plaqNet Φ z w (insAt z 3 (P.xiRhat ^ (-1 : ℝ))) ∧
     P.plaqNet Φ z w (insAt z 3 (P.xiRhat ^ (-1 : ℝ))) =
        P.plaqNet Φ z w (insAt (z + (1, 0)) 4 (P.xiRhat ^ (-1 : ℝ))) ∧
     P.plaqNet Φ z w (insAt (z + (1, 0)) 4 (P.xiRhat ^ (-1 : ℝ))) =
        P.plaqNet Φ z w (insAt (z + (1, 1)) 1 (P.xiRhat ^ (-1 : ℝ))) ∧
     P.plaqNet Φ z w (insAt (z + (1, 1)) 1 (P.xiRhat ^ (-1 : ℝ))) =
        P.plaqNet Φ z (upd (plaqRight z) (Φ (P.gxi ^ ((1 / 2) : ℝ)))) (fun _ => none) ∧
     P.plaqNet Φ z (upd (plaqRight z) (Φ (P.gxi ^ ((1 / 2) : ℝ)))) (fun _ => none) =
        P.plaqNet Φ z (upd (plaqBottom z) (Φ (P.gxi ^ ((1 / 2) : ℝ)))) (fun _ => none) ∧
     P.plaqNet Φ z (upd (plaqBottom z) (Φ (P.gxi ^ ((1 / 2) : ℝ)))) (fun _ => none) =
        P.plaqNet Φ z (upd (plaqLeft z) (Φ (P.gxi ^ (-(1 / 2) : ℝ)))) (fun _ => none) ∧
     P.plaqNet Φ z (upd (plaqLeft z) (Φ (P.gxi ^ (-(1 / 2) : ℝ)))) (fun _ => none) =
        P.plaqNet Φ z (upd (plaqTop z) (Φ (P.gxi ^ (-(1 / 2) : ℝ)))) (fun _ => none) ∧
     P.plaqNet Φ z (upd (plaqTop z) (Φ (P.gxi ^ (-(1 / 2) : ℝ)))) (fun _ => none) =
        P.plaqNet Φ z
          (fun e => if e = plaqTop z then Φ (P.xiR ^ ((1 / 2) : ℝ))
            else if e = plaqRight z then Φ (P.xiL ^ ((1 / 2) : ℝ)) else w e) (fun _ => none)) := by sorry

end HaagDuality2D
