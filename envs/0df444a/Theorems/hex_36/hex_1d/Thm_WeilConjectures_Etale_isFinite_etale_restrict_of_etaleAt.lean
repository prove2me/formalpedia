-- Prove2me | Theorems.hex_36.hex_1d.Thm_WeilConjectures_Etale_isFinite_etale_restrict_of_etaleAt
-- name    : WeilConjectures.Etale.isFinite_etale_restrict_of_etaleAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:29.764316+00:00
-- url     : https://prove2.me/theorems/361db22c-f0c5-547e-9278-f13869c95ffc
-- title:
--   A finite algebra étale over an open gives a finite étale morphism there
-- statement:
--   Let $C$ be finite and finitely presented over $R$, étale at every prime lying over an open $U\subseteq\operatorname{Spec}R$. Then $\operatorname{Spec}C\to\operatorname{Spec}R$ restricted over $U$ is finite and étale.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Section 36 (tag 02GH), p. 78. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem WeilConjectures.Etale.isFinite_etale_restrict_of_etaleAt (R C : Type) [CommRing R] [CommRing C] [Algebra R C]
    [Module.Finite R C] [Algebra.FinitePresentation R C] (U : (Spec (CommRingCat.of R)).Opens)
    (het : ∀ (Q : Ideal C) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap R C))) ⟨Q, hQ⟩ ∈ U → Algebra.IsEtaleAt R Q) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R C)) ∣_ U) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R C)) ∣_ U) := by sorry
