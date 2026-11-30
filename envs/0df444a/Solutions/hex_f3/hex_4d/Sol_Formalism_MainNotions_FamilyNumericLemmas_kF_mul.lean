-- Prove2me | solution 1 for Formalism.MainNotions.FamilyNumericLemmas.kF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:29:09.763239+00:00
-- url     : https://prove2.me/submissions/b2cf0daa-c151-456a-9a3b-d73b1bc18e63

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Theorems.hex_93.hex_e1.Thm_Formalism_MainNotions_FamilyNumericLemmas_exp_neg_log_six_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FamilyNumericLemmas
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Filter Topology
namespace Formalism.MainNotions.FamilyNumericLemmas
theorem _root_.solution {c : ℝ} (hc : 0 < c) : kF c * (1 - Real.exp (-(c * Real.log 6))) = 1 + Real.exp (-(c * Real.log 6)) := by
  have h := exp_neg_log_six_lt_one hc
  unfold kF
  field_simp [show (1 - Real.exp (-(c * Real.log 6))) ≠ 0 by linarith]
end Formalism.MainNotions.FamilyNumericLemmas
