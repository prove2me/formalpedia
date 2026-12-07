-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.eq_zero_of_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:52:04.74832+00:00
-- url     : https://prove2.me/submissions/6a0407bd-fbc1-47ca-88ef-743dc650aecc

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable {S T : HSp D}
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution {x : AF D.host.F} (h : x = -x) : x = 0 := by
  have h2 : x + x = 0 := by
    calc x + x = -x + x := by rw [← h]
      _ = 0 := neg_add_cancel x
  calc x = algebraMap D.host.F (AF D.host.F) (1 / 2) * (x + x) := by
        rw [mul_add, ← add_mul, ← map_add, add_halves, map_one, one_mul]
    _ = 0 := by rw [h2, mul_zero]
end GlobalTheory.MixPer.JacHom
