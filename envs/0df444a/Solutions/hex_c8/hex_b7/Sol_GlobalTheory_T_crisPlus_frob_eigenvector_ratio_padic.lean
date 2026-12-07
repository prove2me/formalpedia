-- Prove2me | solution 1 for GlobalTheory.T.crisPlus_frob_eigenvector_ratio_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:41.055603+00:00
-- url     : https://prove2.me/submissions/fa307ee3-9495-46a4-b6b3-926d07bfadca

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrisPlusFrobEigenvectorRatioPadic
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrisPlusFrobEigenvectorRatioPadicStatement
import Theorems.hex_00.hex_8d.Thm_GlobalTheory_PMon_ratio_holds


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
theorem _root_.solution : Ratio := by
  first | exact @GlobalTheory.PMon.ratio_holds | exact GlobalTheory.PMon.ratio_holds | (intros; apply GlobalTheory.PMon.ratio_holds <;> assumption)
end _root_.GlobalTheory.T
