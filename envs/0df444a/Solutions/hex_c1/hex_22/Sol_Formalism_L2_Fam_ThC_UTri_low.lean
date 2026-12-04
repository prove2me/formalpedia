-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.UTri.low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:47:01.801974+00:00
-- url     : https://prove2.me/submissions/c908e7d3-cbc1-4638-9efb-c8f553c942d6

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type} [CommRing R] {ρ : ℕ}
namespace Formalism.L2.Fam.ThC
namespace UTri
theorem _root_.solution {T : Matrix (Fin ρ) (Fin ρ) R} (h : UTri T) {j i : Fin ρ} (e : i < j) : T j i = 0 := by
  have := h j i e.le
  rwa [Matrix.sub_apply, Matrix.one_apply_ne e.ne', sub_zero] at this
end UTri
end Formalism.L2.Fam.ThC
