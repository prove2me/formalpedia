-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.obj_PU_cayley
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:21:58.286048+00:00
-- url     : https://prove2.me/submissions/b2c08c04-f4d6-4919-9e79-68a58f963f60

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Theorems.hex_f7.hex_a4.Thm_Formalism_MainNotions_S_Inh_obj_PJP_apply
import Theorems.hex_16.hex_fa.Thm_Formalism_MainNotions_S_Inh_obj_PP_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r : ℕ) : IsCayleyU k r (epsK k r) (obj_PU k r) := by
  have h1 : (obj_PU k r)ᴴ * obj_PU k r = 1 := by ext i j; exact obj_PP_apply k r i j
  have hu : obj_PU k r ∈ Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; exact h1
  refine ⟨⟨?_, by ext i j; exact obj_PJP_apply k r i j⟩, hu⟩
  exact ⟨⟨obj_PU k r, (obj_PU k r)ᴴ, mul_eq_one_comm.1 h1, h1⟩, rfl⟩
end Formalism.MainNotions.S.Inh
