-- Prove2me | Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
-- name    : GlobalTheory.ArcPointDescent.exists_common
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:52.769548+00:00
-- url     : https://prove2.me/theorems/29844405-ca2a-53f1-aa28-4a8b829cb2ee
-- title:
--   Arc Point Descent: exists common
-- statement:
--   The Arc Point Descent construction uses the exists common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcGenericPointDescendsToPowerSeries.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcGenericPointDescendsToPowerSeries.lean#L58-L75

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent

theorem GlobalTheory.ArcPointDescent.exists_common {V F R₁ A₁ R₂ A₂ : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : CDvr V) [Field F] [Algebra V F]
    [FaithfulSMul V F] [Algebra.IsAlgebraic V F] [CommRing R₁] [CommRing A₁] [CommRing R₂] [CommRing A₂]
    (g₁ : R₁ →+* A₁) (hg₁ : g₁.Finite) (φ₁ : R₁ →+* V) (ψ₁ : A₁ →+* F) (h₁ : ∀ r, ψ₁ (g₁ r) = algebraMap V F (φ₁ r))
    (g₂ : R₂ →+* A₂) (hg₂ : g₂.Finite) (φ₂ : R₂ →+* V) (ψ₂ : A₂ →+* F) (h₂ : ∀ r, ψ₂ (g₂ r) = algebraMap V F (φ₂ r)) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W) (α : V →+* W) (ω : W →+* F) (e₁ : A₁ →+* W)
      (e₂ : A₂ →+* W), CDvr W ∧ α.Finite ∧ Function.Injective ω ∧ (∀ v, ω (α v) = algebraMap V F v) ∧
      (∀ a, ω (e₁ a) = ψ₁ a) ∧ ∀ a, ω (e₂ a) = ψ₂ a := by sorry
