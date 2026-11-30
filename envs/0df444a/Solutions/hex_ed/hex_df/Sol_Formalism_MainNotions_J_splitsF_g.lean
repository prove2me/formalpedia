-- Prove2me | solution 1 for Formalism.MainNotions.J.splitsF_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:18.152149+00:00
-- url     : https://prove2.me/submissions/f9c1464b-f5a1-43eb-88cb-d714211bf1e5

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Theorems.hex_89.hex_a3.Thm_Formalism_MainNotions_J_finrank_F_eq
import Theorems.hex_e9.hex_0d.Thm_Formalism_MainNotions_J_splits_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (i : Fin 2) : StandardLattice.SplitsF D (D.host.g i) := by
  have h := splits_sub D.host.F (D.host.g i) D.host.E (D.host.g_prime i) (D.nd.g_split i)
  rw [finrank_F_eq] at h
  exact h
end Formalism.MainNotions.J
