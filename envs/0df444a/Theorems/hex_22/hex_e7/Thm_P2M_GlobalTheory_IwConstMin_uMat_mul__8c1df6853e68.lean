-- Prove2me | Theorems.hex_22.hex_e7.Thm_P2M_GlobalTheory_IwConstMin_uMat_mul__8c1df6853e68
-- name    : P2M_GlobalTheory_IwConstMin_uMat_mul__8c1df6853e68
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:15:17.075668+00:00
-- url     : https://prove2.me/theorems/22e7ad82-7f56-5748-8137-cb033d79a569
-- title:
--   P2 M Global Theory Iw Const Min u Mat mul  8c1df6853e68: P2 M Global Theory Iw Const Min u Mat mul  8c1df6853e68
-- statement:
--   The P2 M Global Theory Iw Const Min u Mat mul  8c1df6853e68 construction uses the P2 M Global Theory Iw Const Min u Mat mul  8c1df6853e68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean#L51-L51

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNearestPointCosetOrthogonalLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConstMin
variable {n : ℕ}

theorem P2M_GlobalTheory_IwConstMin_uMat_mul__8c1df6853e68 {ε : Fin n → Bool} (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by sorry

alias «GlobalTheory».«IwConstMin».«uMat_mul'» := P2M_GlobalTheory_IwConstMin_uMat_mul__8c1df6853e68
