-- Prove2me | Theorems.hex_2d.hex_89.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlus_mate_eq_gammaP
-- name    : WeilConjectures.Homological.mapHomotopyCategoryPlus_mate_eq_gammaP
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:50.472296+00:00
-- url     : https://prove2.me/theorems/2d89e23e-0c5d-5858-b1b0-d63c5635a375
-- title:
--   The mate of the termwise exchange on $K^+$
-- statement:
--   In the abstract setting, the mate of the exchange induced on $K^+$, at $K$, is the map $\gamma_P$ induced by the termwise mate of $\varepsilon$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$, and `baseChangeHomology … i k N` the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (gammaP)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D] [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁] [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.mapHomotopyCategoryPlus_mate_eq_gammaP (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (K : HomotopyCategory.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L₂))).inv.app K ≫
        ((mateEquiv (mapHomotopyCategoryPlusAdjunction adj₁)
          (mapHomotopyCategoryPlusAdjunction adj₂)).symm
            (mapHomotopyCategoryPlusExchange ε)).app K =
      (gammaP L₁ ((mateEquiv adj₁ adj₂).symm ε.hom)).app K := by sorry
