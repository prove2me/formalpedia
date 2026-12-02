-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:15:45.14344+00:00
-- url     : https://prove2.me/submissions/4e80d615-9611-4ec4-8531-f8e86ce09fdd

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Theorems.hex_85.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_smul
import Theorems.hex_e7.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_HfInt_closure
import Theorems.hex_8c.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_HfInt_mono
import Theorems.hex_c2.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_La_le_gen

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (h : HfGenRec) : HfIntRec := by
  intro D cc hcc δ hδ h0 N N' L L' hA
  refine HfInt_mono _ (La_le_gen cc δ L L') (HfInt_closure _ _ ?_)
  rintro x ⟨c, hc, A, hA', rfl⟩ y ⟨c', hc', B, hB', rfl⟩
  rw [Hf_smul]
  exact h D cc hcc δ hδ h0 N N' L L' hA c hc c' hc' A hA' B hB'
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
