-- Prove2me | Theorems.hex_2d.hex_e7.Thm_GlobalTheory_ClassFin_ReynoldsLtr_evC_ltr
-- name    : GlobalTheory.ClassFin.ReynoldsLtr.evC_ltr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:59:09.885885+00:00
-- url     : https://prove2.me/theorems/2de78720-bb49-4215-aefb-07b23e285f6d
-- title:
--   Reynolds Ltr: ev C ltr
-- statement:
--   The Reynolds Ltr construction uses the ev C ltr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftTranslationReynoldsOperator.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftTranslationReynoldsOperator.lean#L14-L24

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_20.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyCompletelyReducibleStatement
import Definitions.hex_02.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsReynoldsOfCompletelyReducibleStatement
import Definitions.hex_0d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperator
import Theorems.hex_81.hex_40.Thm_GlobalTheory_ClassFin_evC_ltr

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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.ReynoldsLtr
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem GlobalTheory.ClassFin.ReynoldsLtr.evC_ltr (g y : Matrix ι ι ℂ) (f : MvPolynomial (ι × ι) ℂ) :
    evC (ltr g f) y = evC f (g * y) := by sorry
