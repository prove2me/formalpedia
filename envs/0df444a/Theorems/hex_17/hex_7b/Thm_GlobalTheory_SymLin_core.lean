-- Prove2me | Theorems.hex_17.hex_7b.Thm_GlobalTheory_SymLin_core
-- name    : GlobalTheory.SymLin.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:00:43.341186+00:00
-- url     : https://prove2.me/theorems/177b58b2-e2de-537b-8503-6675d41a2eb5
-- title:
--   Sym Lin: core
-- statement:
--   The Sym Lin construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricLinearisationSquareDiagonalBundle.lean#L328-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricLinearisationSquareDiagonalBundle.lean#L328-L412

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SymLin
open FreeAbelianGroup GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.SymLin.core (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A) {M : LB A.left} (hM : M.IsLB)
    (H : ∀ T : Over S,
      (∀ x y : T ⟶ A, y * y = 1 → pull (y * x).left (cls _ hM) = pull x.left (cls _ hM) + pull y.left (cls _ hM)) ∧
      (∀ y : T ⟶ A, y * y = 1 → pull y.left (cls _ hM) + pull y.left (cls _ hM) = 0) ∧
      ∀ x : T ⟶ A, pull (x⁻¹).left (cls _ hM) = pull x.left (cls _ hM))
    {κ : Type} (h : κ → (𝟙_ (Over S) ⟶ A)) (hh : ∀ i, h i * h i = 1) :
    ∃ (v : κ → Vals M A.left) (j : Vals M A.left) (a : κ → Γ(S, ⊤)ˣ),
      (∀ i, Rep M (of (𝟙 _) + of (𝟙 _) - of (tr (h i)).left - of (tr (h i)).left) (v i)) ∧
      Rep M (of (𝟙 _) + of (𝟙 _) - of (GrpObj.inv : A ⟶ A).left - of (GrpObj.inv : A ⟶ A).left) j ∧
      (∀ i, v i * pl (tr (h i)).left (v i) = pl A.hom (uv M S (a i))) ∧
      (∀ i k, v i * pl (tr (h i)).left (v k) = v k * pl (tr (h k)).left (v i)) ∧
      ∀ i, v i * pl (tr (h i)).left j = j * pl (GrpObj.inv : A ⟶ A).left (v i) := by sorry
