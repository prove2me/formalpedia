-- Prove2me | solution 2 for Formalism.IndefR.Fin.U1.finite_adele_snd_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:47:09.001076+00:00
-- url     : https://prove2.me/submissions/829537e2-21b8-4f68-8ebd-265d89156f23

import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
theorem solution (c : F) (v : HeightOneSpectrum (𝓞 F)) :
    (algebraMap F (AF F) c).2 v = algebraMap F (v.adicCompletion F) c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
