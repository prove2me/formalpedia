-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.hHom_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:12:40.52406+00:00
-- url     : https://prove2.me/submissions/599af6ab-1e7c-41cd-82b5-2dd4014938e8

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_b8.hex_5b.Thm_Formalism_L2_Fam_ThC_quadruple_sum_map_zero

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
variable {D : D7}
variable {V W : HSp D}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {x y : WA V W} (hy : IsRealW V W y) : finPart D (hHom V W x y) = 0 := by
  have e : ∀ k l, finPart D (y k l) = 0 := fun k l => congrFun (congrFun hy k) l
  unfold hHom
  split_ifs <;> exact quadruple_sum_map_zero (finPart D) _ y e
end Formalism.L2.Fam.ThC
