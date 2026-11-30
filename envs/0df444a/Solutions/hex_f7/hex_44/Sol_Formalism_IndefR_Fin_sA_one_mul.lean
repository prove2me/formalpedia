-- Prove2me | solution 1 for Formalism.IndefR.Fin.sA_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:47:26.149897+00:00
-- url     : https://prove2.me/submissions/d6a59de1-7b3b-4dab-b8d2-49879e0499d3

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.IndefR.Fin
theorem _root_.solution (a : AF F) : sA v 1 * a = sA v (evalV F v (sndA F a)) := by
  refine Prod.ext ?_ ?_
  · show (0 : Ainf F) * _ = 0
    exact zero_mul _
  · show sglV v 1 * _ = sglV v _
    refine af_ext fun w => ?_
    rw [map_mul]
    by_cases h : w = v
    · subst h
      rw [sglV_same, sglV_same, one_mul] <;> rfl
    · rw [sglV_ne _ _ h, sglV_ne _ _ h, zero_mul]
end Formalism.IndefR.Fin
