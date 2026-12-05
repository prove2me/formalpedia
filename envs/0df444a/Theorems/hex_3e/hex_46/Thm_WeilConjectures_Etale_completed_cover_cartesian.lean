-- Prove2me | Theorems.hex_3e.hex_46.Thm_WeilConjectures_Etale_completed_cover_cartesian
-- name    : WeilConjectures.Etale.completed_cover_cartesian
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:26.362405+00:00
-- url     : https://prove2.me/theorems/3e46a8cc-cac7-5003-830b-fd1fd1666f40
-- title:
--   The completed cover is a base change of its section scheme
-- statement:
--   `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Let $R\to S$, $U\subseteq\operatorname{Spec}R$ open, $\pi:W\to U$ with $W\cong\operatorname{Spec}\Gamma(W,\mathcal O)\times_{\operatorname{Spec}R}U$, and assume the square of section rings for $W\times_R\operatorname{Spec}S$ is a pushout. Then the completed cover $W\times_R\operatorname{Spec}S$ is the base change of $\operatorname{Spec}\Gamma$ of itself to the preimage of $U$ in $\operatorname{Spec}S$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 21.5 (tag 0EY6), p. 55–56. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

theorem WeilConjectures.Etale.completed_cover_cartesian
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S] [algebraRS : Algebra R S]
    {U : (Spec (.of R)).Opens} {Vprime : Scheme.{u}} (π : Vprime ⟶ U.toScheme)
    (H : IsPullback Vprime.toSpecΓ π (sectionCoverMap (π ≫ U.ι)) U.ι)
    (Hsections : IsPushout (CommRingCat.ofHom (sectionRingMap (π ≫ U.ι)))
      (CommRingCat.ofHom (algebraMap R S))
      (pullback.fst (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S))).appTop
      (CommRingCat.ofHom (sectionRingMap
        (pullback.snd (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S)))))) :
    IsPullback (completedCover (S := S) π).toSpecΓ (completedCoverToOpen (S := S) π)
      (sectionCoverMap (pullback.snd (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S))))
      (completedPuncturedOpen (S := S) U).ι := by sorry
