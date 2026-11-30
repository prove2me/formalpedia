-- Prove2me | solution 1 for PI.FglChordFactor.Wk.formal_group_chord_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:23:19.705086+00:00
-- url     : https://prove2.me/submissions/5b4caf0d-3adb-485d-b729-469e2c33fdb9

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_24.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_SubstBivariateSeriesDifferencePair
import Definitions.hex_da.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_FormalGroupChordFactor
import Theorems.hex_ac.hex_d7.Thm_PI_FglChordFactor_Wk_main_mv
import Theorems.hex_d3.hex_37.Thm_PI_AddIntG_Wk_inv_mem_SerS
import Theorems.hex_45.hex_f9.Thm_PI_AddIntG_Wk_mem_SerS
import Theorems.hex_dd.hex_5f.Thm_PI_AddIntG_Wk_mvsubst_mem_SerS
import Theorems.hex_2a.hex_d5.Thm_PI_AddIntG_Wk_subst_mem_SerS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.FglChordFactor PI.FglChordFactor.Wk
open PI.AddIntG.Wk (SerS mem_SerS inv_mem_SerS mvsubst_mem_SerS subst_mem_SerS)
namespace PI.FglChordFactor.Wk
theorem _root_.solution : PI.FglChordFactor.Lemma := by
  intro p _ W wq ex h1 h2 h3 h4 h6 _ hW hex0 hex hF
  exact main_mv p W wq ex h1 h2 h3 h4 h6 hW hex0 hex hF
end PI.FglChordFactor.Wk
