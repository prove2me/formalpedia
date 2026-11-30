-- Prove2me | Theorems.hex_2c.hex_78.Thm_OAI_RuledApproximation_globalize_local_covers
-- name    : OAI.RuledApproximation.globalize_local_covers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T06:51:23.974475+00:00
-- url     : https://prove2.me/theorems/2c787c11-50b6-4b30-b0a4-18150920dc85
-- title:
--   Local cylinder covers near every point of a compact label set globalize
-- statement:
--   Let $h,L,A\in\mathbb{R}$, $v:\mathbb{R}^2\to\mathbb{R}^2$ and $F:\mathbb{R}^2\to\mathbb{R}$, and for $Q\subseteq\mathbb{R}^2$ let
--   $$
--   \mathcal R_h(Q,v,L)=\{(s,\ p_1+s\,v_1(p),\ h(p_2+s\,v_2(p))):\ p\in Q,\ |s|\le L\}\subseteq\mathbb{R}^3
--   $$
--   be the ruled set over $Q$. Fix an arbitrary class $\mathcal S$ of cylinders in $\mathbb{R}^3$ (each with a unit axis $u$, a base $B\subseteq u^\perp$, carrier $B+\mathbb{R}u$ and area equal to the two-dimensional Lebesgue measure of $B$), and say that $X\subseteq\mathbb{R}^3$ has an *$\mathcal S$-cover of cost at most* $C$ if finitely many cylinders of class $\mathcal S$ have carriers covering $X$ and areas summing to at most $C$.
--
--   Let $K\subseteq\mathbb{R}^2$ be compact with $F$ Lebesgue integrable on $K$. Suppose every $p\in K$ has an open neighbourhood $V$ such that for every compact $Q\subseteq V$ and every $\eta>0$, the set $\mathcal R_h(Q,v,L)$ has an $\mathcal S$-cover of cost at most $A\int_QF+\eta$. Then for every $\varepsilon>0$, the set $\mathcal R_h(K,v,L)$ has an $\mathcal S$-cover of cost at most
--   $$
--   A\int_KF(q)\,dq+\varepsilon.
--   $$
--
--   This is the local-to-global principle of the covering argument: a covering estimate that holds near each label, with cost given by the integral of a density, holds on the whole compact label set with the same density and an arbitrarily small additive loss. No regularity of the boundary of $K$ is needed.
--
--   **Formalization Note** The shape is an arbitrary predicate `Cylinder → Prop`, and a cylinder's area is `volume.real` of its base (by Mathlib's convention $0$ for a base of infinite measure).
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/RuledCovering/HyperbolicCover.lean#L253-L278

import Mathlib
import Definitions.hex_15.hex_6b.Def_RuledCovering
import Definitions.hex_ec.hex_a2.Def_OAI_Geometry_RuledCovering_Projection
import Definitions.hex_fd.hex_6b.Def_OAI_Geometry_RuledCovering_Frames
import Definitions.hex_d9.hex_65.Def_OAI_Geometry_RuledCovering_OuterApproximation
import Definitions.hex_0e.hex_ca.Def_OAI_Geometry_RuledCovering_Lattice
import Definitions.hex_cc.hex_6d.Def_OAI_Geometry_RuledCovering_LocalApproximation
import Definitions.hex_7a.hex_b5.Def_OAI_Geometry_RuledCovering_HyperbolicLattice
import Definitions.hex_3d.hex_28.Def_OAI_Geometry_RuledCovering_HyperbolicCover

open OAI OAI.RuledApproximation
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

theorem OAI.RuledApproximation.globalize_local_covers {shape : Cylinder → Prop} (h L : ℝ) (v : Plane → Plane)
    (F : Plane → ℝ) (A : ℝ) {K : Set Plane} (hK : IsCompact K) (hF : IntegrableOn F K)
    (hpatch : ∀ p ∈ K, ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧
      ∀ Q : Set Plane, IsCompact Q → Q ⊆ V → ∀ eps : ℝ, 0 < eps →
      HasFiniteCover shape (physicalRuled h Q v L) (A * (∫ q in Q, F q) + eps))
    {eps : ℝ} (heps : 0 < eps) :
    HasFiniteCover shape (physicalRuled h K v L) (A * (∫ q in K, F q) + eps) := by sorry
