-- Prove2me | Theorems.hex_21.hex_1a.Thm_GlobalTheory_T_schur_mul_vandermonde_det_eq_det
-- name    : GlobalTheory.T.schur_mul_vandermonde_det_eq_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:56.380705+00:00
-- url     : https://prove2.me/theorems/211a0290-4781-5e48-9b83-61d6f4abd251
-- title:
--   T: schur mul vandermonde det eq det
-- statement:
--   The T construction uses the schur mul vandermonde det eq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDetStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDetStatement.lean#L6-L7

import Mathlib
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schur_mul_vandermonde_det_eq_det : ∀ (n : ℕ) (l : Fin n → ℕ), Antitone l → GlobalTheory.JSW.schur n l * Matrix.det (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (j : ℕ))) = Matrix.det (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (l j + n - 1 - (j : ℕ))) := by sorry
