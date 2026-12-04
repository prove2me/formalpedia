-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.mul_signMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:59.041875+00:00
-- url     : https://prove2.me/submissions/5449670f-3e10-4578-9cf0-8b2911760151

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_PsCo_PcdConjLow_jm_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution (g : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (g * Jm ε) a b = g a b * (if ε b then 1 else -1) := by
  rw [jm_diag, Matrix.mul_diagonal]
end GlobalTheory.PsCo.PcdConjLow
