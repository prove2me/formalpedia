-- Prove2me | Theorems.hex_26.hex_e1.Thm_WeilConjectures_Etale_EtaleTransposition_compactPairing_etaleRestrict_reading
-- name    : WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_reading
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:08:05.424738+00:00
-- url     : https://prove2.me/theorems/26e1f707-ee18-5e09-9ca9-7c4de2c6b02a
-- title:
--   Reading the compact pairing after étale restriction
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. For $a:W\to P$ étale, a trace $\operatorname{Tr}:H^n(P,a_!Q_W)\to Q$ and $r+s=n$, the compact pairing of $x\in\operatorname{Ext}^s_W(G,Q_W)$ and $y\in H^r(P,a_!G)$ is $\langle x,y\rangle=\operatorname{Tr}(y\circ a_!x)$ (Yoneda product). Let $u:U\to W$ be étale and $\operatorname{Tr}_U=\operatorname{Tr}\circ\operatorname{Tr}_u$ the induced trace. For $x\in\operatorname{Ext}^s_W(G,Q_W)$ and $y\in H^r(P,(au)_!u^*G)$, the pairing $\langle u^*x,y\rangle_U$ equals $\operatorname{Tr}$ applied to the image under the étale trace $a_!u_!u^*Q\to a_!Q$ of the Yoneda product of $y$ (transported by $(au)_!\cong a_!u_!$) with $a_!u_!u^*x$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, (6.2.7.1)–(6.2.7.3), trace of an étale morphism, PDF p. 272–273. J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_86.Def_WeilConjectures_Etale_EtaleTransposition_EtaleShriekTrace

set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_reading
    (ℓ : ℕ) [Fact ℓ.Prime] {P W U : Scheme.{0}} (a : W ⟶ P) [Etale a] (u : U ⟶ W) [Etale u]
    {G : SmallEtaleAbelianSheaf W} {r s n : ℕ} (h : r + s = n)
    (Tr : SmallEtaleCohomology P ((shriek a).obj (qSh ℓ W)) n →+ QlZl ℓ)
    (x : Ext G (qSh ℓ W) s)
    (y : SmallEtaleCohomology P ((shriek (u ≫ a)).obj ((restr u).obj G)) r) :
    WeilConjectures.Etale.EtaleTransposition.compactPairing ℓ (u ≫ a) h
        (WeilConjectures.Etale.EtaleTransposition.etaleTopTrace ℓ a u Tr)
        (WeilConjectures.Etale.EtaleTransposition.etaleRestrictExt ℓ u x) y =
      Tr (Sheaf.H.map (WeilConjectures.Etale.EtaleTransposition.etaleShriekTrace a u (qSh ℓ W)) n
        ((Sheaf.H.map ((shriekCompIso u a).hom.app ((restr u).obj G)) r y).comp
          (((x.mapExactFunctor (restr u)).mapExactFunctor (shriek u)).mapExactFunctor (shriek a))
          h)) := by sorry
