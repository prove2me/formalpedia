-- Prove2me | Theorems.hex_1d.hex_3c.Thm_GlobalTheory_Diag_PG_DatumModel_thresh_of_small
-- name    : GlobalTheory.Diag.PG.DatumModel.thresh_of_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:38:44.405229+00:00
-- url     : https://prove2.me/theorems/1d3c78fb-d4ff-58b5-b71d-de8a28ed1d27
-- title:
--   Datum Model: thresh of small
-- statement:
--   The Datum Model construction uses the thresh of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L511-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L511-L551

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab

theorem GlobalTheory.Diag.PG.DatumModel.thresh_of_small {x eps y f k N S eta v d : ℝ} (hx : 1 < x) (hy : 1000 ≤ y) (X3 : y ^ 3 ≤ x ^ (eps / 3))
    (X4 : x ^ (eps / 3) ≤ y ^ 4) (hL : x ^ eps = y ^ 10) (b1 : x ≤ Real.exp y) (b2 : x ^ ((11 : ℝ) / 2) ≤ Real.exp y)
    (f0 : 0 ≤ f) (k0 : 0 ≤ k) (N0 : 0 ≤ N) (S0 : 0 ≤ S) (e0 : 0 ≤ eta) (bf : f ≤ Real.exp y) (bk : k ≤ Real.exp y)
    (bN : N ≤ Real.exp y) (bS : S ≤ Real.exp y) (be : eta ≤ Real.exp y) (bv : v ≤ Real.exp (y ^ 5))
    (hd : 2 * x ^ ((11 : ℝ) / 2) < d) : ThreshNums x eps f k N S eta v d := by sorry
