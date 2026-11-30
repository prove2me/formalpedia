-- Prove2me | Theorems.hex_15.hex_a4.Thm_GlobalTheory_CoordinateEmbeddingSplits_splits_adjoin
-- name    : GlobalTheory.CoordinateEmbeddingSplits.splits_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:56:31.193166+00:00
-- url     : https://prove2.me/theorems/15a4cdf9-0820-59e4-88a5-e6ed94e0f860
-- title:
--   Coordinate Embedding Splits: splits adjoin
-- statement:
--   The Coordinate Embedding Splits construction uses the splits adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L17-L42

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {G : Type} [Mul G]

theorem GlobalTheory.CoordinateEmbeddingSplits.splits_adjoin (S : Set (G → ℂ)) (hS : ∀ p ∈ S, Splits (Algebra.adjoin ℂ S) p) :
    ∀ p ∈ Algebra.adjoin ℂ S, Splits (Algebra.adjoin ℂ S) p := by sorry
