-- Prove2me | solution 3 for Formalism.IndefR.Fin.finPart_phiE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:09:04.606567+00:00
-- url     : https://prove2.me/submissions/65bd2dc9-3266-4e61-9870-8c45dc180357

import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_0c.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartPhiE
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
variable {D : D7}
theorem solution (v : HeightOneSpectrum (𝓞 D.host.F)) (a : v.adicCompletion D.host.F) :
    finPart D (phiE v a) = sglV v a ⊗ₜ[D.host.F] (1 : D.host.E) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.host.E; first | rfl | ring | abel | norm_num | simp_all | grind)
