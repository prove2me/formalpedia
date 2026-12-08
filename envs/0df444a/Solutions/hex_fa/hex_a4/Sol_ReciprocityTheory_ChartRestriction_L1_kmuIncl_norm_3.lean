-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.L1.kmuIncl_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:44.192375+00:00
-- url     : https://prove2.me/submissions/223ee006-1a0d-40b5-858f-bf0c33e13848

import Mathlib
import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsExtendEndomorphismFractions
import Definitions.hex_de.hex_ef.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KmuInclDenseRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable (l : ℕ) [Fact l.Prime]
theorem solution (x : Kmu l) : ‖kmuIncl l x‖ = ‖x‖ := by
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
  | (try unfold kmuIncl; first | rfl | ring | abel | norm_num | simp_all | grind)
