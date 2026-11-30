-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.zetaC_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:29.612027+00:00
-- url     : https://prove2.me/submissions/2afaaa76-8477-40fc-9f7b-f208ca21e7a3

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Theorems.hex_3e.hex_53.Thm_ReciprocityTheory_ChartRestriction_L1_zetaC_pow_self
import Theorems.hex_da.hex_9d.Thm_ReciprocityTheory_ChartRestriction_L1_zetaC_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {m : ℕ} (hm : 0 < m) : (zetaC m)⁻¹ ∈ Rm m := by
  have h : (zetaC m)⁻¹ = zetaC m ^ (m - 1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hm, zetaC_pow_self hm]
  rw [h]
  exact pow_mem (zetaC_mem m) _
end ReciprocityTheory.ChartRestriction.L1
