-- Prove2me | Theorems.hex_19.hex_02.Thm_GlobalTheory_VdmFibre_sum_rev_val
-- name    : GlobalTheory.VdmFibre.sum_rev_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:39:34.766281+00:00
-- url     : https://prove2.me/theorems/1902d9da-fdb1-56be-9347-accd41fa6d71
-- title:
--   Vdm Fibre: sum rev val
-- statement:
--   The Vdm Fibre construction uses the sum rev val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L129-L133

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

theorem GlobalTheory.VdmFibre.sum_rev_val (n : ℕ) : ∑ i : Fin n, (n - 1 - (i : ℕ)) = ∑ i : Fin n, (i : ℕ) := by sorry
