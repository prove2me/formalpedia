-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_unitary_linkage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:17:01.12048+00:00
-- url     : https://prove2.me/submissions/3e4a894f-c74e-41db-97f3-ec0394402e35

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_1f.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_normSq_U_of_fd
import Theorems.hex_0a.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_normSq_U_of_full
import Theorems.hex_e7.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_fullLat
import Theorems.hex_4c.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_La_zero
import Theorems.hex_bd.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_fd_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkThU := by
  intro D cc hcc δ hδ N N' L L' hA G hG x
  by_cases h0 : δ = 0
  · subst h0
    have hc : Countable (La D (tor0 D cc 0) L L') := by
      rw [FL.La_zero D L L' cc]
      exact Function.Injective.countable (f := fun _ => (0 : ℕ)) fun a b _ =>
        Subtype.ext ((AddSubgroup.mem_bot.1 a.2).trans (AddSubgroup.mem_bot.1 b.2).symm)
    exact normSq_U_of_fd (tor0 D cc 0) _
      ⟨Set.univ, by rw [FL.La_zero D L L' cc]; exact FL.fd_bot _⟩ G hG x
  · exact normSq_U_of_full (tor0 D cc δ) _ (FL.fullLat D L L' hA cc hcc δ h0) G hG x
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
