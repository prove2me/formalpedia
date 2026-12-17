-- Prove2me | Theorems.hex_41.hex_ac.Thm_GlobalTheory_PDForm_Lift_resMap_lift_pullbackBijectiveDegreesOneTwo
-- name    : GlobalTheory.PDForm.Lift.resMap_lift_pullbackBijectiveDegreesOneTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:27:00.355194+00:00
-- url     : https://prove2.me/theorems/41ac5e1a-4546-55d5-8bd6-2313404c50dd
-- title:
--   Lift: res Map lift pullback Bijective Degrees One Two
-- statement:
--   The Lift construction uses the res Map lift pullback Bijective Degrees One Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftRestrictionBijectiveLowDegrees.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftRestrictionBijectiveLowDegrees.lean#L64-L69

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Definitions.hex_25.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionsMonoReductionAffineInf
import Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCohomologyComputedOnAffinePairsStatement
import Definitions.hex_da.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijectiveStatement
import Definitions.hex_95.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomSpecPointsLevelsStatement
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineForgetFormsBijectiveSiteAndPairsStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltrationStatement
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustionStatement
import Definitions.hex_61.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRestrictionBijectiveLowDegrees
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm

theorem GlobalTheory.PDForm.Lift.resMap_lift_pullbackBijectiveDegreesOneTwo : ∀ (D : Data) (Λ : Lift D), ((KK D.κ D.t).resMap Λ.L).PullbackBijectiveDegreesOneTwo := by sorry
