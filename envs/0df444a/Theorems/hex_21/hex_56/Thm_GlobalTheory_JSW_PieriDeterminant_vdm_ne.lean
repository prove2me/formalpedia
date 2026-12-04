-- Prove2me | Theorems.hex_21.hex_56.Thm_GlobalTheory_JSW_PieriDeterminant_vdm_ne
-- name    : GlobalTheory.JSW.PieriDeterminant.vdm_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:35.726029+00:00
-- url     : https://prove2.me/theorems/2156da4b-4a18-54cf-878d-5d3bb72636ab
-- title:
--   Pieri Determinant: vdm ne
-- statement:
--   The Pieri Determinant construction uses the vdm ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudi.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudi.lean#L8-L17

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_67.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmEqSumFilterPermStatement
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDetStatement
import Definitions.hex_b9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open MvPolynomial

theorem GlobalTheory.JSW.PieriDeterminant.vdm_ne (n : ℕ) : Matrix.det (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (j : ℕ))) ≠ 0 := by sorry
