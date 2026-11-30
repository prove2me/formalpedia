-- Prove2me | Theorems.hex_3d.hex_4a.Thm_GlobalTheory_DetProdCells_eq_cellFirst_or
-- name    : GlobalTheory.DetProdCells.eq_cellFirst_or
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:17.050219+00:00
-- url     : https://prove2.me/theorems/3d4a6536-b299-513f-aeba-1d8a8483e26b
-- title:
--   Det Prod Cells: eq cell First or
-- statement:
--   The Det Prod Cells construction uses the eq cell First or property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubSmulMemOfEquiv.lean#L40-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubSmulMemOfEquiv.lean#L40-L61

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetProdCells

theorem GlobalTheory.DetProdCells.eq_cellFirst_or (u v : ℕ) (b : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin 1) (Fin (u + v)))) :
    b = cellFirst u v ∨ ∃ hv : 1 ≤ v, b = cellSecond u v hv := by sorry
