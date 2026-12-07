-- Prove2me | solution 1 for GlobalTheory.TateIdelic.measurableSet_locId
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:06:00.573912+00:00
-- url     : https://prove2.me/submissions/cc6381b5-dbec-43a2-aa63-75d8793c67fa

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Definitions.hex_9b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAtInfiniteFiniteIffStatement
import Definitions.hex_48.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdealStatement
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetIdelesInIdealStatement
import Definitions.hex_14.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleNormIntegralFractionalIdeal
import Theorems.hex_9e.hex_e3.Thm_GlobalTheory_LocIdealMeas_measurableSet_locId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical nonZeroDivisors TensorProduct
open GlobalTheory.Doubling (absE)
open GlobalTheory.LocIdeal (locId)
noncomputable section
open GlobalTheory GlobalTheory.TateIdelic
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (𝔞 : FractionalIdeal (𝓞 E)⁰ E) (h𝔞 : 𝔞 ≠ 0) :
    MeasurableSet {l : (AE F E)ˣ | ∀ v : Pl F, compFin F E v (l : AE F E) ∈ locId v 𝔞} := by
  first
    | exact GlobalTheory.LocIdealMeas.measurableSet_locId
    | (apply GlobalTheory.LocIdealMeas.measurableSet_locId <;> assumption)
    | (refine GlobalTheory.LocIdealMeas.measurableSet_locId ?_ <;> assumption)
    | simpa using GlobalTheory.LocIdealMeas.measurableSet_locId
