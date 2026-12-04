-- Prove2me | solution 1 for GlobalTheory.T.squarefree_monic_poly_labels_semisimple_parameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:55.102483+00:00
-- url     : https://prove2.me/submissions/80180298-b663-428b-9982-31ee6e16038c

import Mathlib
import Definitions.hex_a2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameter
import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_46.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameterStatement
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_ParamExists_param_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (L : GlobalTheory.GLq.LabelDatum p) (r : ℕ) (f : (ZMod p)[X]), f.Monic → f.natDegree = r → f.coeff 0 ≠ 0 → Squarefree f → ∃ (s : SSParam p ℂ r) (x : Cyc s.1 → Fbar p), Labels L s x f := by
  first | exact @GlobalTheory.ParamExists.param_exists | exact GlobalTheory.ParamExists.param_exists | (intros; apply GlobalTheory.ParamExists.param_exists <;> assumption)
end _root_.GlobalTheory.T
