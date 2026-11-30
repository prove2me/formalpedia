-- Prove2me | solution 1 for GlobalTheory.FockDegreeGap.head_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:07:52.566483+00:00
-- url     : https://prove2.me/submissions/3916eede-7b57-43d3-aea0-5d77bd718028

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Theorems.hex_81.hex_b7.Thm_GlobalTheory_FockDegreeGap_wj_succ
import Theorems.hex_92.hex_65.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_head


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.FockDegreeGap
theorem _root_.solution (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r : ℕ) (hr : r < D.R.k) :
    nuRow D u (i + 1) τ r ≤ (((D.hcW u τ).u ⟨r, hr⟩ : ℚ) : ℝ) + wj D (i + 1) τ ∧
    (((D.hcW u τ).u ⟨r, hr⟩ : ℚ) : ℝ) + wj D (i + 1) τ - D.R.N D.R.m ≤ nuRow D u (i + 1) τ r := by
  rw [RowWeightLemmas.nuRow_head D u i hi τ r hr, wj_succ D i hi, D.hcW_e]
  have h1 : r ≤ D.R.N i := by unfold Ranks.N; omega
  have h2 : D.R.N i + D.R.t ≤ D.R.N D.R.m := by
    unfold Ranks.N
    have := Nat.mul_le_mul_right (D.R.t + 1) (show i + 1 ≤ D.R.m from hi)
    rw [Nat.add_mul] at this
    omega
  have h1' : (r : ℝ) ≤ D.R.N i := by exact_mod_cast h1
  have h2' : (D.R.N i : ℝ) + D.R.t ≤ D.R.N D.R.m := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  push_cast
  constructor <;> linarith
end GlobalTheory.FockDegreeGap
