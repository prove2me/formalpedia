-- Prove2me | Theorems.hex_23.hex_74.Thm_GlobalTheory_SmoothLift_LiftEx_exists_dp
-- name    : GlobalTheory.SmoothLift.LiftEx.exists_dp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:12:21.017334+00:00
-- url     : https://prove2.me/theorems/237438b8-726b-5e42-b60e-382496fbdf3e
-- title:
--   Lift Ex: exists dp
-- statement:
--   The Lift Ex construction uses the exists dp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptySmoothLiftAffineThickenings.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptySmoothLiftAffineThickenings.lean#L49-L52

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_25.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionsMonoReductionAffineInf
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphism
import Definitions.hex_f8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPMorphismOfFlatAlgebraStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySmoothLiftAffineThickenings
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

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
open GlobalTheory GlobalTheory.SmoothLift GlobalTheory.SmoothLift.LiftEx

theorem GlobalTheory.SmoothLift.LiftEx.exists_dp (D : Data) (U : D.X.affineOpens) :
    ∃ δ : DividedPowers (ext D U), IsDPMorphism D.κ δ (algebraMap D.R (Sec D.s U.1)) := by sorry
