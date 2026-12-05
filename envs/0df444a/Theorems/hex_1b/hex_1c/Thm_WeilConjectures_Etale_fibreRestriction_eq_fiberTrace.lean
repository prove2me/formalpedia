-- Prove2me | Theorems.hex_1b.hex_1c.Thm_WeilConjectures_Etale_fibreRestriction_eq_fiberTrace
-- name    : WeilConjectures.Etale.fibreRestriction_eq_fiberTrace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:38:02.478769+00:00
-- url     : https://prove2.me/theorems/1b1c6bd0-44e8-5b85-984f-6a1ae217cc47
-- title:
--   Reading the stalk trace on the geometric fibre
-- statement:
--   Let $f:P\to S$, $s$ a geometric point of $S$, $a:W\to P$ and $j:U\to W$ étale, $\Lambda$ an abelian group and $q\in\mathbb N$. Let $e_U$, $e_F$ identify the stalks at $s$ of $R^qf_*$ of the source coefficient $(a j)_!\Lambda$ and target coefficient $a_!\Lambda$ with the cohomology of the geometric fibre $P_s$, such that $e_F$ is compatible with the base change map and $e_F\circ(\text{stalk trace})=(\text{fibre trace})\circ e_U$. If a class $R\in H^q(P_s,\cdot)$ has the same stalk image as the stalk trace of $e_U^{-1}(w)$, then $R$ is the fibre trace of $w$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CompactTrace

theorem WeilConjectures.Etale.fibreRestriction_eq_fiberTrace {P S : Scheme.{0}} (f : P ⟶ S)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {U W : Scheme.{0}} (a : W ⟶ P)
    [AlgebraicGeometry.Etale a] (j : U ⟶ W) [AlgebraicGeometry.Etale j] (Λ : Ab.{1}) (q : ℕ)
    (eU : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage f q).obj (sourceCoefficient a j Λ))) ≃+
      SmallEtaleCohomology (pullback f s) (sourceFiberCoefficient a j (pullback.fst f s) Λ) q)
    (eF : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage f q).obj (targetCoefficient a Λ))) ≃+
      SmallEtaleCohomology (pullback f s) (targetFiberCoefficient a (pullback.fst f s) Λ) q)
    (heF : ∀ y, cohomologyToStalk (pullback.snd f s) q _
        (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).inv q (eF y)) =
      stalkBaseChange f s q (targetCoefficient a Λ) y)
    (htr : ∀ y, eF (stalkTrace a j f s q Λ y) = Sheaf.H.map (fiberTrace a j (pullback.fst f s) Λ) q (eU y))
    (w : SmallEtaleCohomology (pullback f s) (sourceFiberCoefficient a j (pullback.fst f s) Λ) q)
    (R : SmallEtaleCohomology (pullback f s) (targetFiberCoefficient a (pullback.fst f s) Λ) q)
    (hR : cohomologyToStalk (pullback.snd f s) q _ (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).inv q R) =
      stalkBaseChange f s q (targetCoefficient a Λ) (stalkTrace a j f s q Λ (eU.symm w))) :
    R = Sheaf.H.map (fiberTrace a j (pullback.fst f s) Λ) q w := by sorry
