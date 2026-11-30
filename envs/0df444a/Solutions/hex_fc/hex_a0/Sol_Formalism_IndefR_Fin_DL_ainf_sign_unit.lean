-- Prove2me | solution 1 for Formalism.IndefR.Fin.DL.ainf_sign_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:50.722276+00:00
-- url     : https://prove2.me/submissions/2537553b-1f9f-4cb9-9402-0e1a499d6c8d

import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Definitions.hex_59.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_DetLiftA
import Theorems.hex_c2.hex_3e.Thm_Formalism_IndefR_Fin_DL_pi_sign_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.DL
namespace Formalism.IndefR.Fin.DL
theorem _root_.solution (F : Type) [Field F] [NumberField F] (a : InfiniteAdeleRing F) :
    ∃ s : InfiniteAdeleRing F, s * s = 1 ∧ IsUnit (a + s) := by
  have h2 : ∀ w : InfinitePlace F, (2 : w.Completion) ≠ 0 := by
    intro w h
    have : algebraMap F w.Completion 2 = 0 := by rw [map_ofNat]; exact h
    exact two_ne_zero ((map_eq_zero_iff _ (algebraMap F w.Completion).injective).1 this)
  exact pi_sign_unit (K := fun w : InfinitePlace F => w.Completion) h2 a
end Formalism.IndefR.Fin.DL
