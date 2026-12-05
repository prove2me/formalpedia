-- Prove2me | Theorems.hex_19.hex_1d.Thm_WeilConjectures_Etale_tensor_sections_equiv_of_pushout
-- name    : WeilConjectures.Etale.tensor_sections_equiv_of_pushout
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:26.4055+00:00
-- url     : https://prove2.me/theorems/191dee6c-ec1f-58da-b91c-101005b54a89
-- title:
--   $\Gamma(X)\otimes_RS\cong\Gamma(X\times_R\operatorname{Spec}S)$ from a pushout square
-- statement:
--   `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. For $f:X\to\operatorname{Spec}R$ and $R\to S$, if the square of section rings is a pushout, there is an $S$-algebra isomorphism $\Gamma(X,\mathcal O)\otimes_RS\cong\Gamma(X\times_R\operatorname{Spec}S,\mathcal O)$, equal to `sectionTensorMap f` and sending $b\otimes s$ to $b\cdot s$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

theorem WeilConjectures.Etale.tensor_sections_equiv_of_pushout
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S] [algebraRS : Algebra R S]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (H : IsPushout (CommRingCat.ofHom (sectionRingMap f)) (CommRingCat.ofHom (algebraMap R S))
      (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop
      (CommRingCat.ofHom (sectionRingMap
        (pullback.snd f (formalBaseMorphism (R := R) (S := S)))))) :
    letI sectionAlgebra : Algebra R Γ(X, ⊤) := (sectionRingMap f).toAlgebra
    letI tensorAlgebra : Algebra S (Γ(X, ⊤) ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    letI changedAlgebra : Algebra S Γ(pullback f (formalBaseMorphism (R := R) (S := S)), ⊤) :=
      (sectionRingMap (pullback.snd f (formalBaseMorphism (R := R) (S := S)))).toAlgebra
    ∃ e : (Γ(X, ⊤) ⊗[R] S) ≃ₐ[S]
        Γ(pullback f (formalBaseMorphism (R := R) (S := S)), ⊤),
      e.toRingHom = sectionTensorMap (S := S) f ∧
      ∀ b s, e (b ⊗ₜ[R] s) =
        (pullback.fst f (formalBaseMorphism (R := R) (S := S))).appTop b *
          sectionRingMap (pullback.snd f (formalBaseMorphism (R := R) (S := S))) s := by sorry
