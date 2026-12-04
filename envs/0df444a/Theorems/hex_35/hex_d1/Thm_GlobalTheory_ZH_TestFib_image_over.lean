-- Prove2me | Theorems.hex_35.hex_d1.Thm_GlobalTheory_ZH_TestFib_image_over
-- name    : GlobalTheory.ZH.TestFib.image_over
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:44:55.77759+00:00
-- url     : https://prove2.me/theorems/35d1224c-3af4-51ab-9927-7269066b05a9
-- title:
--   Test Fib: image over
-- statement:
--   The Test Fib construction uses the image over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpecialFibreImageTestIndependent.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpecialFibreImageTestIndependent.lean#L55-L57

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FinrankSpanReductionLe
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_04.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemTorusExtensionConeIffSmallDegreeFormsStatement
import Definitions.hex_5e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibreStatement
import Definitions.hex_39.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegreeFormsDimensionGenericFibreLeStatement
import Definitions.hex_6a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinatesStatement
import Definitions.hex_09.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPointsSpecialFibreSupportCoordinatesStatement
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpecialFibreImageTestIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestFib
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J} {Q : Clos ρ M U₀ EE} {p : ℕ} [Fact p.Prime]
variable {y : Sp (OO p) ⟶ M.Z} {y₀ : S.R →+* PadicAlgCl p} {t : ρ.GeoTest p y₀} {c : Q.Fac y t.u}

theorem GlobalTheory.ZH.TestFib.image_over (tm : Q.TMap t c) (c' : Sp (kb p) ⟶ t.u.G.left) (h : c' ≫ t.u.G.hom = rPt p ≫ spMap t.u.j) :
    (c' ≫ tm.f) ≫ (Q.P.hom ⁻¹ᵁ Q.W tm.l).ι ≫ Q.P.hom = rPt p ≫ y := by sorry
