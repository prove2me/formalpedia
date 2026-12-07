-- Prove2me | solution 1 for GlobalTheory.T.mooreDeterminant_crisPlus_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:38.927009+00:00
-- url     : https://prove2.me/submissions/cde8323d-880e-4bf1-89a2-55f907c3ab85

import Mathlib
import Definitions.hex_5c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZero
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Theorems.hex_0c.hex_c6.Thm_GlobalTheory_PMon_moore_statement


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
theorem _root_.solution : Moore := by
  first | exact @GlobalTheory.PMon.moore_statement | exact GlobalTheory.PMon.moore_statement | (intros; apply GlobalTheory.PMon.moore_statement <;> assumption)
end _root_.GlobalTheory.T
