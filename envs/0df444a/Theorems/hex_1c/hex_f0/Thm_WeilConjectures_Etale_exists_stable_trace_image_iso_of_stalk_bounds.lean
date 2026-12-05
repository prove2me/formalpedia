-- Prove2me | Theorems.hex_1c.hex_f0.Thm_WeilConjectures_Etale_exists_stable_trace_image_iso_of_stalk_bounds
-- name    : WeilConjectures.Etale.exists_stable_trace_image_iso_of_stalk_bounds
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:54.688417+00:00
-- url     : https://prove2.me/theorems/1cf02cdf-43c9-58ce-a17e-0d8316d5abd1
-- title:
--   Stabilization of trace images in a directed family over a strictly henselian base
-- statement:
--   Let $R$ be a strictly henselian local ring and $c:R\to\Omega$ a ring map to a separably closed field whose kernel is the maximal ideal (a geometric point over the closed point). Assume $\operatorname{Spec}R$ is noetherian. Let $(F_i\xrightarrow{m_i}M)_{i\in J}$ be a downward directed family of morphisms of constructible torsion sheaves (for $j\le i$, $m_j$ factors through $m_i$), $A$ a finite abelian group whose constant sheaf is constructible torsion, and $\tau:M\to A$. Assume that each $\tau\circ m_i$ is surjective on stalks at the closed geometric point, and that for every $x\in\operatorname{Spec}R$ some $m_i$ has image with at most $|A|$ elements on the stalk at $\operatorname{Spec}\overline{\kappa(x)}$. Then there is $i$ such that for all $j\le i$, $\operatorname{im}(m_j)\hookrightarrow M\xrightarrow{\tau}A$ is an isomorphism.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.exists_stable_trace_image_iso_of_stalk_bounds
    {R : Type} [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : R →+* Ω)
    (hc : ∀ r : R, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R)
    {J : Type} [Preorder J] [Nonempty J] (hdir : ∀ i j : J, ∃ k, k ≤ i ∧ k ≤ j)
    {M : SmallEtaleAbelianSheaf (Spec (.of R))} (hM : IsConstructibleTorsion M)
    (F : J → SmallEtaleAbelianSheaf (Spec (.of R))) (hF : ∀ i, IsConstructibleTorsion (F i))
    (m : ∀ i, F i ⟶ M) (hfac : ∀ {i j}, j ≤ i → ∃ a : F j ⟶ F i, a ≫ m i = m j)
    (A : Ab.{1}) [Finite (ToType A)] (hA : IsConstructibleTorsion (const (Spec (.of R)) A))
    (τ : M ⟶ const (Spec (.of R)) A)
    (hs : ∀ i, Function.Surjective ((sf (Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom c)))).map (m i ≫ τ)))
    (hb : ∀ x : Spec (.of R), ∃ i,
      let f := (sf (Scheme.pointSmallEtale (algPt _ x))).map (m i)
      Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ Nat.card (ToType A)) :
    ∃ i, ∀ j ≤ i, IsIso (Limits.image.ι (m j) ≫ τ) := by sorry
