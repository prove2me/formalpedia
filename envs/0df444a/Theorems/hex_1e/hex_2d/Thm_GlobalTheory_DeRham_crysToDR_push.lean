-- Prove2me | Theorems.hex_1e.hex_2d.Thm_GlobalTheory_DeRham_crysToDR_push
-- name    : GlobalTheory.DeRham.crysToDR_push
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:29:32.532429+00:00
-- url     : https://prove2.me/theorems/1e2d2835-7616-4a7c-afa1-fe960f4d4984
-- title:
--   De Rham: crys To DR push
-- statement:
--   The De Rham construction uses the crys To DR push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L651-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L651-L660

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (κ : DividedPowers I) {t : S ⟶ Sp R} {A₀ B₀ : Over S} [GrpObj A₀] [GrpObj B₀]
  {A A' A'' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj A''] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {i'' : A₀.left ⟶ A''.left} {j : B₀.left ⟶ B.left}

theorem GlobalTheory.DeRham.crysToDR_push (h : IsGrpPullback A₀ A t i) (k : IsGrpPullback B₀ B t j) (f₀ : A₀ ⟶ B₀)
    (f : A ⟶ B) [IsMonHom f₀] [IsMonHom f] (e : i ≫ f.left = f₀.left ≫ j) (d : Crys κ t A₀) :
    crysToDR κ k (push κ t f₀ d) = push (dp0 R) (𝟙 _) f (crysToDR κ h d) := by sorry
