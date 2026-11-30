-- Prove2me | Theorems.hex_42.hex_99.Thm_OAI_ComplexCancellation_Torsor_frameMap_intertwining
-- name    : OAI.ComplexCancellation.Torsor.frameMap_intertwining
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:15:45.073294+00:00
-- url     : https://prove2.me/theorems/4299ae71-25fa-4511-b0d1-098c2531c87e
-- title:
--   The frame map intertwines the Euler derivation of $\mathrm{SL}_2\times\mathbb{A}^1$ with $T\,d/dT$
-- statement:
--   Let $G = \mathbb{C}[p,s,u,F,J]/(H_0)$ with $x = s^2 + u^3 + p^2F$ and $H_0 = x^2F - (1+2sx)J - p^2J^2$, and put $y = s + x(x - u^3)$ and $z = sx + p^2J$ in $G$. Let $P$ be any commutative $\mathbb{C}$-algebra, $\rho : G \to P$ a $\mathbb{C}$-algebra homomorphism, and $Q = (a_0, b_0, c_0, d_0)$ a frame for $\rho$, i.e. elements of $P$ with $a_0b_0 = \rho(x)$, $d_0c_0 = \rho(y)$, $d_0b_0 = \rho(z)$ and $a_0c_0 - d_0b_0 = 1$.
--
--   Let $S = \mathbb{C}[a,b,c,d,u]/(ac - bd - 1)$, the coordinate ring of $\mathrm{SL}_2 \times \mathbb{A}^1$, and let $\sigma_Q : S \to P[T, T^{-1}]$ be the $\mathbb{C}$-algebra homomorphism into Laurent polynomials with $a \mapsto a_0T$, $d \mapsto d_0T$, $b \mapsto b_0T^{-1}$, $c \mapsto c_0T^{-1}$ and $u \mapsto \rho(u)$. Let $\varepsilon$ be the Euler derivation of $S$, the $\mathbb{C}$-derivation with $\varepsilon(a) = a$, $\varepsilon(d) = d$, $\varepsilon(b) = -b$, $\varepsilon(c) = -c$ and $\varepsilon(u) = 0$, and let $\theta = T\,\frac{d}{dT}$ be the Euler derivation of $P[T,T^{-1}]$, given by $\theta\big(\sum_n q_nT^n\big) = \sum_n n\,q_nT^n$.
--
--   Then $\sigma_Q$ intertwines $\varepsilon$ and $\theta$: for every $r \in S$,
--
--   $$
--   \theta\big(\sigma_Q(r)\big) = \sigma_Q\big(\varepsilon(r)\big).
--   $$
--
--   The derivation $\varepsilon$ is the infinitesimal generator of the torus action $t \cdot (a,b,c,d,u) = (ta, t^{-1}b, t^{-1}c, td, u)$ and $\theta$ generates $T \mapsto tT$, so the theorem says that $\sigma_Q$ is equivariant at the level of derivations. It is the coefficient part of the statement that the frame embedding of $S[\tau,V]/(\tau^2V - v)$, $v = a^3b - a^2u^3 - d^2$, into $P[T,T^{-1}]$ intertwines the fiber Euler derivation with $\theta$, which is how equivariance of lifted derivations is verified.
--
--   **Formalization Note** $S$ is `Determinant.T`, $\sigma_Q$ is `frameMap ρ Q`, $\theta$ is `LaurentEuler.derivation`, and $\varepsilon$ is `Determinant.Euler`, defined as the commutator $[\delta, \eta]$ of the derivations $\delta$ ($b \mapsto a$, $c \mapsto d$, other generators $\mapsto 0$) and $\eta$ ($a \mapsto b$, $d \mapsto c$, other generators $\mapsto 0$); its values on the generators are the ones listed above. No injectivity or domain hypothesis is needed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Algebra/AffineCancellation/TorsorEuler.lean#L13-L28

import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice
import Definitions.hex_39.hex_1c.Def_OAI_Algebra_AffineCancellation_PolynomialSlice
import Definitions.hex_af.hex_92.Def_OAI_Algebra_AffineCancellation_Modification
import Definitions.hex_52.hex_6b.Def_OAI_Algebra_AffineCancellation_Bundle
import Definitions.hex_b1.hex_bc.Def_OAI_Algebra_AffineCancellation_ModificationGrading
import Definitions.hex_c8.hex_08.Def_OAI_Algebra_AffineCancellation_PolynomialDerivation
import Definitions.hex_42.hex_10.Def_OAI_Algebra_AffineCancellation_Extraction
import Definitions.hex_85.hex_87.Def_OAI_Algebra_AffineCancellation_PositiveObstruction
import Definitions.hex_02.hex_f4.Def_OAI_Algebra_AffineCancellation_TorsorFrame
import Definitions.hex_4c.hex_a8.Def_OAI_Algebra_AffineCancellation_TorsorInverse
import Definitions.hex_4c.hex_7d.Def_OAI_Algebra_AffineCancellation_ReplicaLift
import Definitions.hex_8b.hex_08.Def_OAI_Algebra_AffineCancellation_LaurentEuler
import Definitions.hex_56.hex_5a.Def_OAI_Algebra_AffineCancellation_Intertwining

open OAI OAI.ComplexCancellation OAI.ComplexCancellation.Torsor
open LaurentPolynomial
variable {P : Type*} [CommRing P] [Algebra ℂ P]
variable (ρ : Degeneration.G →ₐ[ℂ] P) (Q : Frame ρ)

theorem OAI.ComplexCancellation.Torsor.frameMap_intertwining (r : Determinant.T) :
    LaurentEuler.derivation (k := ℂ) (frameMap ρ Q r)=frameMap ρ Q (Determinant.Euler r) := by sorry
