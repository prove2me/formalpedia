-- Prove2me | solution 1 for GlobalTheory.SWQ.HeisenbergBilinear.half_mul_two_AF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:02:49.829315+00:00
-- url     : https://prove2.me/submissions/d71187f1-106a-4168-97ff-d59c109fec69

import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] {N : ℕ}
open GlobalTheory.SWQ.HeisenbergBilinear
variable [NumberField F]
namespace GlobalTheory.SWQ.HeisenbergBilinear
theorem _root_.solution : algebraMap F (AF F) (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap F (AF F)) 2, ← map_mul, one_div, inv_mul_cancel₀ two_ne_zero, map_one]
end GlobalTheory.SWQ.HeisenbergBilinear
