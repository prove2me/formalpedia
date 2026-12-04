-- Prove2me | solution 1 for GlobalTheory.T.deRham_blockTriangular_diagonal_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:13.448507+00:00
-- url     : https://prove2.me/submissions/ddb2e739-bc3d-496b-adea-55e1d51aed9d

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamBlockTriangularDiagonalBlocks
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_69.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamBlockTriangularDiagonalBlocksStatement
import Theorems.hex_2f.hex_81.Thm_GlobalTheory_PMon_subQuot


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
theorem _root_.solution : SubQuot := by
  first | exact @GlobalTheory.PMon.subQuot | exact GlobalTheory.PMon.subQuot | (intros; apply GlobalTheory.PMon.subQuot <;> assumption)
end _root_.GlobalTheory.T
