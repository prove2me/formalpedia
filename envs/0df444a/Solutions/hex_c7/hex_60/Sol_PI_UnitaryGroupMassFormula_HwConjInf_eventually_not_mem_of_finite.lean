-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.eventually_not_mem_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:12.573109+00:00
-- url     : https://prove2.me/submissions/ebeb9feb-b129-4b13-b083-82980ed3b5fb

import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {F : Set ℂ} (hF : F.Finite) : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∉ F := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), x ∉ F \ {0} :=
    (hF.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hx0
  exact fun hxF => hx ⟨hxF, hx0⟩
end PI.UnitaryGroupMassFormula.HwConjInf
