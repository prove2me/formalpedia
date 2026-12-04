-- Prove2me | solution 2 for GlobalTheory.PMon.BdRTied.isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:51.370481+00:00
-- url     : https://prove2.me/submissions/519e29c0-4ec1-4e64-ae22-b788058a9e3d

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnits
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_MemLoc_BdRField_bdR_isField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.BdRTied
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {AI : LocAinf l P}
namespace GlobalTheory.PMon.BdRTied
theorem _root_.solution (T : LocTied l P AI) : IsField P.R.BdR := by
  obtain ⟨-, -, hF, -⟩ := GlobalTheory.MemLoc.BdRField.bdR_isField l
  exact MulEquiv.isField hF T.eD.toMulEquiv
end GlobalTheory.PMon.BdRTied
