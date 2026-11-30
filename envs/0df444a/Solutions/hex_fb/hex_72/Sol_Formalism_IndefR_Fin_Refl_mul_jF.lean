-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.mul_jF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:16:52.562068+00:00
-- url     : https://prove2.me/submissions/23a212f1-d0ac-4b5a-8fca-07d5e2983278

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_43.hex_17.Thm_Formalism_IndefR_Fin_Refl_af_ext
import Theorems.hex_af.hex_fa.Thm_Formalism_IndefR_Fin_Refl_jF_fst
import Theorems.hex_f4.hex_a5.Thm_Formalism_IndefR_Fin_Refl_jF_self
import Theorems.hex_d6.hex_5e.Thm_Formalism_IndefR_Fin_Refl_jF_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : AF F) (y : v.adicCompletion F) :
    a * jF v y = jF v (piF v a * y) := by
  refine af_ext (fun w => ?_) (fun v' => ?_)
  · show a.1 w * (jF v y).1 w = (jF v (piF v a * y)).1 w
    rw [jF_fst, jF_fst, mul_zero]
  · show a.2 v' * (jF v y).2 v' = (jF v (piF v a * y)).2 v'
    by_cases h : v' = v
    · subst h
      rw [jF_self, jF_self]
      rfl
    · rw [jF_ne _ h, jF_ne _ h, mul_zero]
end Formalism.IndefR.Fin.Refl
