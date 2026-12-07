-- Prove2me | Theorems.hex_14.hex_f9.Thm_WeilConjectures_Homological_baseChangeHomology_shiftNat
-- name    : WeilConjectures.Homological.baseChangeHomology_shiftNat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:09.059615+00:00
-- url     : https://prove2.me/theorems/14f9af76-3dd4-52e7-8fdd-29a35df21bd9
-- title:
--   The cohomological base change maps commute with the one-step shift identification
-- statement:
--   In the abstract setting, $L_2$ of the one-step identification $H^kRP(N[-i])\cong H^{k+1}RP(N[-(i+1)])$ followed by the base change map in degrees $(i+1,k+1)$ equals the base change map in degrees $(i,k)$ followed by the identification for $P'$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$, and `baseChangeHomology … i k N` the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_bc.Def_WeilConjectures_Homological_BaseChangeHomology
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits


open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat
local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.baseChangeHomology_shiftNat (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
    (i k : ℤ) (N : A) :
    L₂.map ((sN P i k).hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε (i + 1) (k + 1) N =
      baseChangeHomology adj₁ adj₂ ε i k N ≫ (sN P' i k).hom.app (L₁.obj N) := by sorry
