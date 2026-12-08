-- Prove2me | Theorems.hex_15.hex_f9.Thm_GlobalTheory_SiegelTypings_typings_agree
-- name    : GlobalTheory.SiegelTypings.typings_agree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:52:36.244571+00:00
-- url     : https://prove2.me/theorems/15f9815e-a5c3-50e2-bf66-cd6817dc6fc1
-- title:
--   Siegel Typings: typings agree
-- statement:
--   The Siegel Typings construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSymplecticOfTranslFixed.lean#L767-L800
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSymplecticOfTranslFixed.lean#L767-L800

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h p M : ℕ}

theorem GlobalTheory.SiegelTypings.typings_agree :
    (∀ p M : ℕ, p.Prime → ZP p M = cycloLocal p M) ∧
    (∀ (C : Type) [NormedField C] [IsUltrametricDist C], IsUnitBall (intRing C) C ∧
      ∀ (O : Type) [CommRing O] [Algebra O C], IsUnitBall O C →
        ∃ e : O ≃+* intRing C, (intRing C).subtype.comp (e : O →+* intRing C) = algebraMap O C) ∧
    (∀ (h M : ℕ) (a b : Fin h ⊕ Fin h → ℤ), stdForm (red M a) (red M b) = (omegaStd a b : ZMod M)) ∧
    (∀ (h M : ℕ) (B : Type) [CommRing B] (ζ : Bˣ) (S : Scheme.{0}) (s : S ⟶ Sp B), 2 ≤ M → ζ ^ M = 1 →
      IsUnit (M : B) →
      (∀ o : SiegPre h M (ζ : B) s, (∀ a, lvOf o (red M a) = o.lev a) ∧ IsSymmetricPair h o.A o.P ∧
        IsLevel o.A (lvOf o) ∧ (Out.RelAmple o.A o.diag → IsSymplectic ζ s o.A o.P (lvOf o)) ∧
        (o.Principal ↔ IsPrincipal o.A o.P) ∧
        (∀ (B' : Type) [CommRing B'] (ζ' : B') (S' : Scheme.{0}) (s' : S' ⟶ Sp B') (o' : SiegPre h M ζ' s')
          (t : S' ⟶ S), (SiegPB o' o t ↔ IsPullbackTriple o'.A o'.P (lvOf o') o.A o.P (lvOf o) t) ∧
          (SiegPB o' o t → (o'.Principal ↔ IsPrincipalAlong o.A o.P t))) ∧
        (∀ p : ℕ, p ≠ 0 → (PointsObj p o ↔ PointsTriple p ζ s o.A o.P (lvOf o))) ∧
        (UnramObj o ↔ UnramTriple o.A o.P (lvOf o))) ∧
      ∀ (A : Over S) [g : GrpObj A] (P : LB (A ⊗ A).left) (lv : Std h M → (𝟙_ (Over S) ⟶ A)),
        IsSymmetricPair h A P → IsLevel A lv → IsSymplectic ζ s A P lv →
        ∃ o : SiegPre h M (ζ : B) s, (⟨o.A, o.grp, o.P, lvOf o⟩ :
          Σ (A : Over S) (_ : GrpObj A), LB (A ⊗ A).left × (Std h M → (𝟙_ (Over S) ⟶ A))) = ⟨A, g, P, lv⟩) ∧
    (∀ (h p M : ℕ) (hp : p.Prime) (hM : 2 ≤ M), M.Coprime p → ∀ (X : Scheme.{0}) (s : X ⟶ Sp (cycloLocal p M))
      (A : Over X) [g : GrpObj A] (P : LB (A ⊗ A).left) (lv : Std h M → (𝟙_ (Over X) ⟶ A)),
      IsSiegelFamily h p (M := M) (by omega) X s A P lv ↔
        ∃ F : SiegelFamily h p M, dataOf hp F = ⟨X, s, A, g, P, lv⟩) ∧
    (N0 ↔ SiegelFamilyExists) := by sorry
