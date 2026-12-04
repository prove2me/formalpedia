-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beK_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:45:40.297529+00:00
-- url     : https://prove2.me/submissions/6a8a86e3-3435-4857-9db3-3b7cc3542ee9

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Theorems.hex_06.hex_92.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beO_nonneg
import Theorems.hex_5b.hex_d3.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beO_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)
namespace Formalism.MainNotions.DIV.Inh.LocalProvisionModel
theorem _root_.solution (k : ℕ) (a : Fin k → 𝓞 D.host.E) (h : a ≠ 0) : 0 < beK D k a a := by
  rw [beK_apply]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => beO_nonneg D _) ⟨i, Finset.mem_univ _, beO_pos D _ hi⟩
end Formalism.MainNotions.DIV.Inh.LocalProvisionModel
