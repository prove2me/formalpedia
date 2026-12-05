-- Prove2me | Theorems.hex_23.hex_17.Thm_WeilConjectures_CompactTrace_compact_trace_geometric_fiber
-- name    : WeilConjectures.CompactTrace.compact_trace_geometric_fiber
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:44.41683+00:00
-- url     : https://prove2.me/theorems/23178fce-afda-53c5-b685-a3be3b1000fa
-- title:
--   Reading the compactly supported trace on the geometric fibre
-- statement:
--   An elementary fibration datum $D$ over a finitely generated algebra $A$ over a perfect field $K$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$.
--
--   Let $a:W\to X$ be an open immersion, $j:U\to W$ étale, separated and quasi-compact, $s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ with $\Omega$ separably closed and every element of $\Omega$ is a root of a nonzero polynomial with coefficients in (the image of) $A$, $q\in\mathbb N$ and $\Lambda$ an abelian group killed by some $n>0$. There are isomorphisms $e_U:(R^qf_*(aj)_!\Lambda)_s\cong H^q(X_s,(a_sj_s)_!\Lambda)$ and $e_F:(R^qf_*a_!\Lambda)_s\cong H^q(X_s,a_{s!}\Lambda)$, both compatible with the base change maps, such that $e_F$ carries the stalk at $s$ of the map induced by the augmentation $j_!\Lambda\to\Lambda$ to the map induced on the geometric fibre by the augmentation of $j_s$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.2.6, PDF p. 231. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.CompactTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.CompactTrace.compact_trace_geometric_fiber
    {A : Type} [hA : CommRing A] (D : ElemFibData A)
    (K : Type) [hK : Field K] [hPerfect : PerfectField K]
    [hAlgebra : Algebra K A] [hFiniteType : Algebra.FiniteType K A]
    {W U : Scheme.{0}} (a : W ⟶ D.X) [hOpen : IsOpenImmersion a]
    (j : U ⟶ W) [hEtale : Etale j] [hSeparated : IsSeparated j]
    [hQuasiCompact : QuasiCompact j]
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ Spec (.of A))
    (hs : ∀ y : Omega, ∃ p : Polynomial A, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (q : ℕ)
    (Lambda : Ab.{1}) (n : ℕ) (hn : 0 < n) (hLambda : n • 𝟙 Lambda = 0) :
    ∃ eU : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage D.f q).obj (sourceCoefficient a j Lambda))) ≃+
        SmallEtaleCohomology (pullback D.f s)
          (sourceFiberCoefficient a j (pullback.fst D.f s) Lambda) q,
    ∃ eF : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage D.f q).obj (targetCoefficient a Lambda))) ≃+
        SmallEtaleCohomology (pullback D.f s)
          (targetFiberCoefficient a (pullback.fst D.f s) Lambda) q,
      (∀ y, cohomologyToStalk (pullback.snd D.f s) q _
          (Sheaf.H.map (sourceFiberIso a j (pullback.fst D.f s) Lambda).inv q (eU y)) =
        stalkBaseChange D.f s q (sourceCoefficient a j Lambda) y) ∧
      (∀ y, cohomologyToStalk (pullback.snd D.f s) q _
          (Sheaf.H.map (targetFiberIso a (pullback.fst D.f s) Lambda).inv q (eF y)) =
        stalkBaseChange D.f s q (targetCoefficient a Lambda) y) ∧
      (∀ y, eF (stalkTrace a j D.f s q Lambda y) =
        Sheaf.H.map (fiberTrace a j (pullback.fst D.f s) Lambda) q (eU y)) := by sorry
