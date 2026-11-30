-- Prove2me | solution 1 for PI.NRCW.stepGlob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:29.909208+00:00
-- url     : https://prove2.me/submissions/b8c9fb0c-105e-40ba-9e65-03a5f02b71d1

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_b1.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_GlobEntry
import Theorems.hex_b2.hex_4c.Thm_PI_NRCW_glob_entry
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
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRCW
theorem _root_.solution (D : D7) : StepGlob D := by
  intro Λ T G n hn hXS hz δ hδ
  have hmem : sgUp (fmat D G n) * δ ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    unfold sgUp
    rw [Finset.sum_mul]
    apply Subring.sum_mem
    intro a _
    split_ifs with h
    · obtain ⟨o, ho⟩ := glob_entry D Λ G n hn hXS hz a h δ hδ
      exact ⟨o, ho⟩
    · rw [zero_mul]; exact Subring.zero_mem _
  obtain ⟨o, ho⟩ := hmem
  exact ⟨o, ho⟩
end PI.NRCW
