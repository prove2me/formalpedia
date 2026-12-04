-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.signMatrix_diag_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:13:08.915196+00:00
-- url     : https://prove2.me/submissions/b4a0ef44-1cd0-4935-bbec-4f9e94dd1242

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
theorem solution (a : Fin n) : Jm ε a a = (((if ε a = true then (1 : ℝ) else -1) : ℝ) : ℂ) := by
  rw [jm_diag, Matrix.diagonal_apply_eq]
  split_ifs <;> simp
