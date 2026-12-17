-- Prove2me | Theorems.hex_26.hex_16.Thm_GlobalTheory_VdmFibre_blockPerm_lt
-- name    : GlobalTheory.VdmFibre.blockPerm_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:32:13.191576+00:00
-- url     : https://prove2.me/theorems/261634eb-8a50-5f5c-9855-708a3f6744cc
-- title:
--   Vdm Fibre: block Perm lt
-- statement:
--   The Vdm Fibre construction uses the block Perm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L32-L37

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

theorem GlobalTheory.VdmFibre.blockPerm_lt {N j : ℕ} (h : j ≤ N) (p : Equiv.Perm (Fin j) × Equiv.Perm (Fin (N - j))) (i : Fin N) :
    ((blockPerm h p i : Fin N) : ℕ) < j ↔ (i : ℕ) < j := by sorry
