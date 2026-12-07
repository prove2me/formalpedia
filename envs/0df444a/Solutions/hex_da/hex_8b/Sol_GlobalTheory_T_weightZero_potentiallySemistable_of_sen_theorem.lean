-- Prove2me | solution 1 for GlobalTheory.T.weightZero_potentiallySemistable_of_sen_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:22.09122+00:00
-- url     : https://prove2.me/submissions/9a44dbc2-43e0-44f5-babc-f3bacb88b973

import Mathlib
import Definitions.hex_b4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightZeroPotentiallySemistableOfSenTheorem
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightZeroPotentiallySemistableOfSenTheoremStatement
import Theorems.hex_8c.hex_0a.Thm_GlobalTheory_PMon_senStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SenStep := by
  first | exact @GlobalTheory.PMon.senStep | exact GlobalTheory.PMon.senStep | (intros; apply GlobalTheory.PMon.senStep <;> assumption)
end _root_.GlobalTheory.T
