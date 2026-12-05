-- Prove2me | Theorems.hex_33.hex_b3.Thm_WeilConjectures_Etale_exists_point_cover
-- name    : WeilConjectures.Etale.exists_point_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:21.7516+00:00
-- url     : https://prove2.me/theorems/33b31a20-2f61-5e21-8183-7e3d431faa6f
-- title:
--   Refining étale neighbourhoods of the points of a finite fibre
-- statement:
--   Let $f:Y\to X$ be a finite morphism (universe $u$) and $s:\operatorname{Spec}\Omega\to X$ a geometric point, $\Omega$ algebraically closed. Let $V$ be an étale neighbourhood of $s$ (with lift $l$), and for each point $t$ of the fibre of $f$ over $s$ an étale neighbourhood $W_t\to V\times_XY$ of the induced point. Then the fibre is finite, and there are a smaller étale neighbourhood $V'\to V$ of $s$ and étale $Y$-schemes $P_t$ with morphisms $P_t\to V'\times_XY$ that are open immersions with pairwise disjoint images covering $V'\times_XY$, factoring through $W_t$ compatibly, and carrying a lift of the point $t$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 3200000`.
-- source:
--   Étale-local structure of a finite morphism around a geometric point; auxiliary lemma of this formalization, no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ X)
variable [IsFinite f]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem WeilConjectures.Etale.exists_point_cover [IsAlgClosed Ω] (V : X.Etale) (l : Spec (.of Ω) ⟶ V.left)
    (hl : l ≫ V.hom = s) (W : FibPt f s → Y.Etale) (k : ∀ t, W t ⟶ (smallEtaleBaseChange f).obj V)
    (w : ∀ t, Spec (.of Ω) ⟶ (W t).left) (hw : ∀ t, w t ≫ (k t).left = fibLift f s l hl t) :
    Finite (FibPt f s) ∧ ∃ (V' : X.Etale) (g : V' ⟶ V) (l' : Spec (.of Ω) ⟶ V'.left)
      (hl' : l' ≫ V'.hom = s) (P : FibPt f s → Y.Etale)
      (ι : ∀ t, P t ⟶ (smallEtaleBaseChange f).obj V') (m : ∀ t, P t ⟶ W t)
      (p : ∀ t, Spec (.of Ω) ⟶ (P t).left),
      l' ≫ g.left = l ∧
      (∀ t, ι t ≫ (smallEtaleBaseChange f).map g = m t ≫ k t) ∧
      (∀ t, IsOpenImmersion (ι t).left) ∧
      (⋃ t, Set.range (ι t).left = Set.univ) ∧
      (∀ t t', t ≠ t' → Disjoint (Set.range (ι t).left) (Set.range (ι t').left)) ∧
      (∀ t, p t ≫ (ι t).left = fibLift f s l' hl' t) ∧
      (∀ t, p t ≫ (m t).left = w t) := by sorry
