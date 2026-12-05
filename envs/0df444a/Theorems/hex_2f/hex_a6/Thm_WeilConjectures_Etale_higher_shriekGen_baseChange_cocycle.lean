-- Prove2me | Theorems.hex_2f.hex_a6.Thm_WeilConjectures_Etale_higher_shriekGen_baseChange_cocycle
-- name    : WeilConjectures.Etale.higher_shriekGen_baseChange_cocycle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:13:02.95937+00:00
-- url     : https://prove2.me/theorems/2fa64b29-69e9-5818-8bb5-88cd7ef57574
-- title:
--   Cocycle property of the base change isomorphisms of generators
-- statement:
--   For open immersions $j:U\to P$, $j':U'\to P'$, morphisms $p:P\to Y$, $p':P'\to Y'$ and cartesian squares $U'=U\times_PP'$, $P'=P\times_YY'$ (along $v:Y'\to Y$), the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!(\cdot)|_{U'}$ is `higherShriekBaseChange`. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). $\Lambda_J\cong J_!\Lambda$ denotes the canonical identification of the generator with the extension by zero of the constant sheaf, and $\mathrm{aug}_J:J_!\Lambda\to\Lambda$ the augmentation (counit). Assume the base change map along $v:Y_2\to Y$ in degree $q$ is an isomorphism, and let $a:W_0\to U$ be étale with base change $a_2$. There is $\beta:v^*R^qp_*j_!\Lambda_a\cong R^qp_{2*}j_{2!}\Lambda_{a_2}$ such that, for every factorization $v=v_1\circ v_2$ through an intermediate model $(j_1,p_1)$ over $Y_1$ with cartesian squares, isomorphic base change maps and an intermediate étale $a_1$, there are isomorphisms $\beta_1$, $\beta_2$ for the two steps, each equal to the base change map composed with an identification $\gamma$ of generators compatible with the augmentations, each satisfying the conclusion of the canonical base change of generator maps, and such that for every abelian group $A$ and $t:R^qp_*j_!\Lambda_a\to A$, $v^*t\circ\beta^{-1}$ equals $v_2^*(v_1^*t\circ\beta_1^{-1})\circ\beta_2^{-1}$ (up to the identifications of constant sheaves).
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSucc (genTermIso)
open WeilConjectures.Etale.TorsionColim (zmodAb)
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

theorem WeilConjectures.Etale.higher_shriekGen_baseChange_cocycle (ℓ : ℕ) [Fact ℓ.Prime]
    {U P Y U₂ P₂ Y₂ : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j]
    (j₂ : U₂ ⟶ P₂) (p₂ : P₂ ⟶ Y₂) [IsOpenImmersion j₂] {i : P₂ ⟶ P} {u : U₂ ⟶ U} {v : Y₂ ⟶ Y}
    (hJ : IsPullback u j₂ j i) (hP : IsPullback i p₂ p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j₂ p₂ hJ hP q)] {W₀ W₂ : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a₂ : W₂ ⟶ U₂) [AlgebraicGeometry.Etale a₂] {w : W₂ ⟶ W₀}
    (hA : IsPullback w a₂ a u) (ν : ℕ) :
    ∃ β : (smallEtalePullback v).obj ((RfShriek.higher j p q).obj (shriekGen ℓ a ν)) ≅
        (RfShriek.higher j₂ p₂ q).obj (shriekGen ℓ a₂ ν),
      ∀ {U₁ P₁ Y₁ W₁ : Scheme.{0}} (j₁ : U₁ ⟶ P₁) (p₁ : P₁ ⟶ Y₁) [IsOpenImmersion j₁]
        {i₁ : P₁ ⟶ P} {u₁ : U₁ ⟶ U} {v₁ : Y₁ ⟶ Y} (hJ₁ : IsPullback u₁ j₁ j i₁) (hP₁ : IsPullback i₁ p₁ p v₁)
        {i₂ : P₂ ⟶ P₁} {u₂ : U₂ ⟶ U₁} {v₂ : Y₂ ⟶ Y₁} (hJ₂ : IsPullback u₂ j₂ j₁ i₂)
        (hP₂ : IsPullback i₂ p₂ p₁ v₂) (_ : u₂ ≫ u₁ = u) (_ : i₂ ≫ i₁ = i) (_ : v₂ ≫ v₁ = v)
        [IsIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)]
        [IsIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)]
        (a₁ : W₁ ⟶ U₁) [AlgebraicGeometry.Etale a₁] {w₁ : W₁ ⟶ W₀} {w₂ : W₂ ⟶ W₁}
        (hA₁ : IsPullback w₁ a₁ a u₁) (hA₂ : IsPullback w₂ a₂ a₁ u₂) (_ : w₂ ≫ w₁ = w),
        ∃ (β₁ : (smallEtalePullback v₁).obj ((RfShriek.higher j p q).obj (shriekGen ℓ a ν)) ≅
              (RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ a₁ ν))
          (β₂ : (smallEtalePullback v₂).obj ((RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ a₁ ν)) ≅
              (RfShriek.higher j₂ p₂ q).obj (shriekGen ℓ a₂ ν)),

          (∃ γ₁ : shriekGen ℓ a₁ ν ≅ (smallEtalePullback u₁).obj (shriekGen ℓ a ν),
            β₁ = (asIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)).app (shriekGen ℓ a ν) ≪≫
              (RfShriek.higher j₁ p₁ q).mapIso γ₁.symm ∧
            γ₁.hom ≫ (smallEtalePullback u₁).map ((shriekGenIso ℓ a ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a).inv ≫
                (genShriekIso a (ℓ ^ (ν + 1)) (termObj W₀)).hom ≫
                (shriek a).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom ≫ etaleAug a (zmodAb (ℓ ^ (ν + 1)))) ≫
              (constIso u₁ (zmodAb (ℓ ^ (ν + 1)))).hom = ((shriekGenIso ℓ a₁ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a₁).inv ≫
                (genShriekIso a₁ (ℓ ^ (ν + 1)) (termObj W₁)).hom ≫
                (shriek a₁).map (genTermIso W₁ (ℓ ^ (ν + 1))).hom ≫ etaleAug a₁ (zmodAb (ℓ ^ (ν + 1))))) ∧
          (∃ γ₂ : shriekGen ℓ a₂ ν ≅ (smallEtalePullback u₂).obj (shriekGen ℓ a₁ ν),
            β₂ = (asIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)).app (shriekGen ℓ a₁ ν) ≪≫
              (RfShriek.higher j₂ p₂ q).mapIso γ₂.symm ∧
            γ₂.hom ≫ (smallEtalePullback u₂).map ((shriekGenIso ℓ a₁ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a₁).inv ≫
                (genShriekIso a₁ (ℓ ^ (ν + 1)) (termObj W₁)).hom ≫
                (shriek a₁).map (genTermIso W₁ (ℓ ^ (ν + 1))).hom ≫ etaleAug a₁ (zmodAb (ℓ ^ (ν + 1)))) ≫
              (constIso u₂ (zmodAb (ℓ ^ (ν + 1)))).hom = ((shriekGenIso ℓ a₂ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a₂).inv ≫
                (genShriekIso a₂ (ℓ ^ (ν + 1)) (termObj W₂)).hom ≫
                (shriek a₂).map (genTermIso W₂ (ℓ ^ (ν + 1))).hom ≫ etaleAug a₂ (zmodAb (ℓ ^ (ν + 1))))) ∧

          (∀ {V V' : Scheme.{0}} (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₁)
            [AlgebraicGeometry.Etale h'] {x : V' ⟶ V} (_ : IsPullback x h' h w₁),
            ∃ α : (RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ (h' ≫ a₁) ν) ≅
                (smallEtalePullback v₁).obj ((RfShriek.higher j p q).obj (shriekGen ℓ (h ≫ a) ν)),
              (RfShriek.higher j₁ p₁ q).map (shriekGenMap ℓ a₁ h' ν) =
                α.hom ≫ (smallEtalePullback v₁).map ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)) ≫
                  β₁.hom) ∧
          (∀ {V V' : Scheme.{0}} (h : V ⟶ W₁) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₂)
            [AlgebraicGeometry.Etale h'] {x : V' ⟶ V} (_ : IsPullback x h' h w₂),
            ∃ α : (RfShriek.higher j₂ p₂ q).obj (shriekGen ℓ (h' ≫ a₂) ν) ≅
                (smallEtalePullback v₂).obj ((RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ (h ≫ a₁) ν)),
              (RfShriek.higher j₂ p₂ q).map (shriekGenMap ℓ a₂ h' ν) =
                α.hom ≫ (smallEtalePullback v₂).map ((RfShriek.higher j₁ p₁ q).map (shriekGenMap ℓ a₁ h ν)) ≫
                  β₂.hom) ∧

          ∀ (A : Ab.{1}) (t : (RfShriek.higher j p q).obj (shriekGen ℓ a ν) ⟶ const Y A),
            β.inv ≫ (smallEtalePullback v).map t ≫ (constIso v A).hom =
              β₂.inv ≫ (smallEtalePullback v₂).map (β₁.inv ≫ (smallEtalePullback v₁).map t ≫
                (constIso v₁ A).hom) ≫ (constIso v₂ A).hom := by sorry
