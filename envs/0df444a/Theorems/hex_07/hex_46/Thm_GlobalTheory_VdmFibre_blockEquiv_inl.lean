-- Prove2me | Theorems.hex_07.hex_46.Thm_GlobalTheory_VdmFibre_blockEquiv_inl
-- name    : GlobalTheory.VdmFibre.blockEquiv_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:31:48.034731+00:00
-- url     : https://prove2.me/theorems/0746e578-5289-55cc-8a54-dded4902b67b
-- title:
--   Vdm Fibre: block Equiv inl
-- statement:
--   The Vdm Fibre construction uses the block Equiv inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L17-L18

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.blockEquiv_inl {N j : ℕ} (h : j ≤ N) (a : Fin j) : ((blockEquiv h (Sum.inl a) : Fin N) : ℕ) = a := by sorry
