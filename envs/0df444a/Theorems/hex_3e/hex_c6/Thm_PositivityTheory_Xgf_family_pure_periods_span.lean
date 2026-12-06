-- Prove2me | Theorems.hex_3e.hex_c6.Thm_PositivityTheory_Xgf_family_pure_periods_span
-- name    : PositivityTheory.Xgf.family_pure_periods_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:05:06.634413+00:00
-- url     : https://prove2.me/theorems/3ec697a4-93a0-52bd-b0c6-dadc2bb45b04
-- title:
--   Xgf: family pure periods span
-- statement:
--   The Xgf construction uses the family pure periods span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GRational.lean#L24-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GRational.lean#L24-L100

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_f1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCmPeriodLattice
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCmEllipticCurveWithPeriod
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CmPointClosed
import Definitions.hex_e3.hex_66.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GPureSpan
import Definitions.hex_c1.hex_f2.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgf
open GlobalTheory.CM GlobalTheory.PointAlg ReciprocityTheory.GeometryOfNumbersTheory IsDedekindDomain
set_option maxHeartbeats 1000000

theorem PositivityTheory.Xgf.family_pure_periods_span : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (P : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty P) (n : ℕ), 0 < n → (∀ y : (FU.Di i).La, ∃ a ∈ PureType.lat hP (sgnRt H true), ∃ b ∈ PureType.lat hP (sgnRt H false), n • y = a + b) → ∃ (K₁ : IntermediateField ℚ ℂ) (hk : KA l ≤ K₁) (y : Sp K₁ ⟶ Xo.X), FiniteDimensional ℚ K₁ ∧ y ≫ Xo.s = spMap (IntermediateField.inclusion hk).toRingHom ∧ spMap (algebraMap K₁ ℂ) ≫ y = FU.u i P := by sorry
