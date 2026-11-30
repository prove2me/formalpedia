-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.dense_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:07:51.465051+00:00
-- url     : https://prove2.me/submissions/6609f901-57b2-4ac1-9a4b-ff2f49f001c2

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_40.hex_63.Thm_Formalism_IndefR_Fin_U1_algebraMap_AF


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
theorem _root_.solution (w : InfinitePlace F) : DenseRange fun q : F => piI w (algebraMap F (AF F) q) := by
  have h : (fun q : F => piI w (algebraMap F (AF F) q)) = fun x : F => ({ toCompletion := ↑x } : w.Completion) := by
    funext q
    show (algebraMap F (AF F) q).1 w = _
    rw [algebraMap_AF]
    rfl
  rw [h]
  have e : Set.range (fun x : F => ({ toCompletion := ↑(WithAbs.toAbs w.1 x) } : w.Completion)) =
      Set.range (fun x : WithAbs w.1 => ({ toCompletion := ↑x } : w.Completion)) :=
    (WithAbs.toAbs_surjective w.1).range_comp (fun x : WithAbs w.1 => ({ toCompletion := ↑x } : w.Completion))
  unfold DenseRange
  erw [e]
  exact InfinitePlace.Completion.denseRange_coe w
end Formalism.IndefR.Fin.Refl
