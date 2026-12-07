-- Prove2me | solution 1 for GlobalTheory.SchAFactor.at_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:24:28.717428+00:00
-- url     : https://prove2.me/submissions/986eae8b-3565-4c12-89a5-a5a954ff1d71

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_32.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
import Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SchAFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SchAFactor
theorem _root_.solution {v : Pl F} {z : κ → AF F} (hz : At (evFin F v) z) (i : κ) :
    (z i).1 = 0 ∧ ∀ w, w ≠ v → evFin F w (z i) = 0 := by
  have e : z i = GlobalTheory.LatVac.liftV v 1 * z i := by
    conv_lhs => rw [← partFin_of_at hz]
    rfl
  refine ⟨?_, fun w hw => ?_⟩
  · rw [e]
    change (GlobalTheory.LatVac.liftV v 1 : AF F).1 * (z i).1 = 0
    rw [show (GlobalTheory.LatVac.liftV v 1 : AF F).1 = 0 from rfl, zero_mul]
  · rw [e, map_mul, show evFin F w (GlobalTheory.LatVac.liftV v 1) = 0 from evalV_singleFin_ne hw 1, zero_mul]
end GlobalTheory.SchAFactor
