-- Prove2me | solution 1 for GlobalTheory.T.exists_leftTranslation_reynoldsOperator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:41:42.303377+00:00
-- url     : https://prove2.me/submissions/2d33b76b-3e95-452e-bedf-aec1b7b2cb98

import Mathlib
import Definitions.hex_0d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperator
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperatorStatement
import Theorems.hex_f3.hex_5c.Thm_GlobalTheory_ClassFin_ReynoldsLtr_exists_isReynolds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → SS Γ → ∃ Rey, IsReynolds Γ Rey := by
  first | exact @GlobalTheory.ClassFin.ReynoldsLtr.exists_isReynolds | exact GlobalTheory.ClassFin.ReynoldsLtr.exists_isReynolds | (intros; apply GlobalTheory.ClassFin.ReynoldsLtr.exists_isReynolds <;> assumption)
end _root_.GlobalTheory.T
