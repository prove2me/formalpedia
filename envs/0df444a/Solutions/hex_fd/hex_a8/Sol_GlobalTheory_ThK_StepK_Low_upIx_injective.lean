-- Prove2me | solution 1 for GlobalTheory.ThK.StepK.Low.upIx_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:59.110819+00:00
-- url     : https://prove2.me/submissions/255cb0d8-8bec-4ce6-adf3-d9bc324035f7

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Definitions.hex_ea.hex_e1.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LowInc
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.StepK GlobalTheory.ThK.StepK.Low
variable {R S : ℕ}
namespace GlobalTheory.ThK.StepK.Low
theorem _root_.solution : Function.Injective (upIx (R := R) (S := S)) :=
  Sum.map_injective.2 ⟨Fin.succ_injective _, Fin.succ_injective _⟩
end GlobalTheory.ThK.StepK.Low
