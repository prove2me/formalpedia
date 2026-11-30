-- Prove2me | Theorems.hex_24.hex_42.Thm_QEC_Locality_card_daiLiRectangleSideStrip_two_le
-- name    : QEC.Locality.card_daiLiRectangleSideStrip_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T17:43:19.460229+00:00
-- url     : https://prove2.me/theorems/24429b49-49c4-4bbd-9513-fed06b7d859b
-- title:
--   Locality: card dai Li Rectangle Side Strip two le
-- statement:
--   The Locality construction uses the card dai Li Rectangle Side Strip two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/OptimalTradeoff/RecursivePartition.lean#L1765-L1780
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/OptimalTradeoff/RecursivePartition.lean#L1765-L1780

import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
import Definitions.hex_d6.hex_ef.Def_QEC_Locality_OptimalTradeoff_PackingTiling
import Definitions.hex_a3.hex_97.Def_QEC_Locality_OptimalTradeoff_RecursivePartition
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open QEC QEC.Locality
open QEC Semantics Coding PauliSymplectic
open Coding.StabilizerCode
open Coding.StabilizerCode.BinaryStabilizerPresentation
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ]
attribute [local instance] QEC.Locality.instClassicalDecidableRecursive

theorem QEC.Locality.card_daiLiRectangleSideStrip_two_le
    (embedding : UnitSeparatedEmbedding2D ι) (ell : ℝ) (lower upper : ℝ × ℝ)
    (hEll : 1 ≤ 2 * ell) (hLong : 1 ≤ upper.1 - lower.1 - 4 * ell) :
    ((daiLiRectangleSideStripQubits embedding ell lower upper 2).card : ℝ) ≤
      12 * ell * (upper.1 - lower.1 - 4 * ell) := by sorry
