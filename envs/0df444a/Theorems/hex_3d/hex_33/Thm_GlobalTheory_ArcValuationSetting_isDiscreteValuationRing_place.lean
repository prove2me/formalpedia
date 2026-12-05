-- Prove2me | Theorems.hex_3d.hex_33.Thm_GlobalTheory_ArcValuationSetting_isDiscreteValuationRing_place
-- name    : GlobalTheory.ArcValuationSetting.isDiscreteValuationRing_place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:14:25.554585+00:00
-- url     : https://prove2.me/theorems/3d3308a7-041b-5322-b950-f77233be04d6
-- title:
--   Arc Valuation Setting: is Discrete Valuation Ring place
-- statement:
--   The Arc Valuation Setting construction uses the is Discrete Valuation Ring place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsDiscreteValuationRingPlace.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsDiscreteValuationRingPlace.lean#L21-L30

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_a0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcInPlace
import Definitions.hex_6c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelsOfSemistableReduction
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_N3OfN2OneModel
import Definitions.hex_2c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLawsStatement
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsDiscreteValuationRingPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open NumberField GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.ArcValuationSetting

theorem GlobalTheory.ArcValuationSetting.isDiscreteValuationRing_place {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {l : Geo.Tor.Level H} (c : Coeff l) (W : ValuationSubring ℂ) {p : ℕ} (hp : p ≠ 0) (hW : (p : ℂ) ∈ W.nonunits) :
    IsDiscreteValuationRing (c.V W) := by sorry
