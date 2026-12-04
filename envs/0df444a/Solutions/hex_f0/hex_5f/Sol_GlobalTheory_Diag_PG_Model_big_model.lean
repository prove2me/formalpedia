-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model.big_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:31:30.775745+00:00
-- url     : https://prove2.me/submissions/b5f9c393-9b2c-4d65-a92e-fe480c0cdfb0

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_Diag_PG_Model_place_rows
import Theorems.hex_38.hex_10.Thm_GlobalTheory_Diag_PG_Model_rcd_rows
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_Diag_PG_Model_big_nums
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_c3.hex_4d.Thm_GlobalTheory_Diag_PG_Wit_big_nums
import Theorems.hex_d2.hex_8e.Thm_GlobalTheory_Diag_PG_Wit_place_rows
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_Diag_PG_Wit_rcd_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Model
theorem _root_.solution (D0 : D7) (R : Ranks) (Del h : ℕ) (hm : (R.m : ℝ) = P 119925) (hf : (R.f : ℝ) = P 489601)
    (hk : (R.k : ℝ) = P 1092000) (ht : R.t = 4 * R.k + 1) (hD : (Del : ℝ) = P 32000000) (hh : (h : ℝ) = P 24000000)
    (H : Host R) (A : Arith H) (Cg CT : ℝ) (r1 : 2 ≤ H.rdE) (r2 : Real.log H.rdE ≤ P 600)
    (hg : ∀ i, ((R.k : ℝ) * bx (P 240000) (1 / 200)) ^ 8 ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ bx (P 240000) (1 / 200) ^ Cg)
    (hT : bx (P 240000) (1 / 200) ^ ((1 / 2 : ℝ) * (R.m : ℝ)) ≤ (A.T : ℝ) ∧
      (A.T : ℝ) ≤ bx (P 240000) (1 / 200) ^ (CT * (R.m : ℝ))) :
    ∃ D : D7, D.R = R ∧ HEq D.host H ∧ Glob D (P 240000) (1 / 200) 20 Cg CT ∧ Nodes D (P 240000) (1 / 200) ∧
      OneScale D (P 240000) (1 / 200) (2 * (R.m : ℝ) * h) := by
  obtain ⟨N, n2, n3⟩ := big_nums R Del h hm hf hk ht hD hh
  let D := rcd H A (LocalGap.localGapOfRecord D0 H) N 2 one_lt_two
  obtain ⟨s1, s2⟩ := rcd_rows H A (LocalGap.localGapOfRecord D0 H) N 2 one_lt_two
  obtain ⟨o, n, g, c, f⟩ := place_rows D N rfl s1 s2
  refine ⟨D, rfl, HEq.rfl, ⟨?_, r1, hg, fun _ => hT, fun τ j hj => ?_, c, f⟩, n, o⟩
  · have := n2 _ (Real.log_le_log (by norm_num) r1) r2
    have e : ((D.s.Del : ℚ) : ℝ) = (Del : ℝ) := by
      show (((Del : ℕ) : ℚ) : ℝ) = _
      push_cast; rfl
    rw [e]; exact this
  · rw [g τ j hj]; exact n3
end GlobalTheory.Diag.PG.Model
