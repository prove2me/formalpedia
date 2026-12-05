-- Prove2me | Theorems.hex_1f.hex_01.Thm_WeilConjectures_Etale_TraceFlat_weightedStalkTrace_comp_apply_of_weights
-- name    : WeilConjectures.Etale.TraceFlat.weightedStalkTrace_comp_apply_of_weights
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:16.293054+00:00
-- url     : https://prove2.me/theorems/1f01ad03-770d-575f-8542-8c11ea454e60
-- title:
--   The weighted stalk trace of a composite as an iterated sum
-- statement:
--   Let $f:X\to Y$, $g:Y\to Z$ be finite (universe $0$), $s$ a geometric point of $Z$ with algebraically closed field and $F$ an abelian sheaf on $Z_{ét}$. If the weights of $g\circ f$ are products of the weights of $g$ and $f$, then the weighted stalk trace of $g\circ f$ at $s$ is $\sum_tw_g(t)\sum_ww_f(w)$ times the corresponding components.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Z)
variable [IsAlgClosed K] [IsFinite f] [IsFinite g] (F : SmallEtaleAbelianSheaf Z)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.weightedStalkTrace_comp_apply_of_weights
    (hWeight : ∀ (t : FibPt g s) (w : FibPt f t.val),
      fibreWeight (f ≫ g) s (fibPtCompEquiv f g s ⟨t, w⟩) =
        fibreWeight g s t * fibreWeight f t.val w)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward (f ≫ g)).obj ((smallEtalePullback (f ≫ g)).obj F)))) :
    weightedStalkTrace (f ≫ g) s F (fibreWeight (f ≫ g) s) z =
      ∑ᶠ t : FibPt g s, fibreWeight g s t •
        ∑ᶠ w : FibPt f t.val, fibreWeight f t.val w •
          traceComponent (f ≫ g) s F (fibPtCompEquiv f g s ⟨t, w⟩) z := by sorry
