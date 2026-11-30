-- Prove2me | Theorems.hex_0c.hex_14.Thm_GlobalTheory_AlgWtHW_DomLEOfSle_diag_commute
-- name    : GlobalTheory.AlgWtHW.DomLEOfSle.diag_commute
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:59.425052+00:00
-- url     : https://prove2.me/theorems/0c146b9b-3440-57a5-8966-1115a95dce3b
-- title:
--   Dom LEOf Sle: diag commute
-- statement:
--   The Dom LEOf Sle construction uses the diag commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean#L11-L19

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.DomLEOfSle

theorem GlobalTheory.AlgWtHW.DomLEOfSle.diag_commute {n : ℕ} (D E : GL (Fin n) ℂ) (hD : D.val.IsDiag) (hE : E.val.IsDiag) :
    D * E = E * D := by sorry
