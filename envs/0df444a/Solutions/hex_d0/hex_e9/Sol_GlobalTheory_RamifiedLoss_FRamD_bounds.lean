-- Prove2me | solution 1 for GlobalTheory.RamifiedLoss.FRamD_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:22.207036+00:00
-- url     : https://prove2.me/submissions/86ba6acb-e0a7-4633-a507-0bc77910e74f

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
import Theorems.hex_53.hex_e6.Thm_GlobalTheory_RamifiedLoss_wj_false_le
import Theorems.hex_34.hex_6d.Thm_GlobalTheory_RamifiedLoss_card_HH
import Theorems.hex_ac.hex_ee.Thm_GlobalTheory_RamifiedLoss_f_eq
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
import Theorems.hex_75.hex_71.Thm_GlobalTheory_HCEntries_one_le_n
import Theorems.hex_c3.hex_c4.Thm_GlobalTheory_HCEntries_wj_bounds
import Theorems.hex_39.hex_94.Thm_P2M_GlobalTheory_HCEntries_b__pos_37a30989fb9b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.RamifiedLoss
theorem _root_.solution (h : SizesAt L) (P : ParameterChoice' D L) (hx : 2 ≤ L.sc.x) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    -((D.R.f : ℝ) * D.R.k * L.sc.b') ≤ FRamD D j ∧ FRamD D j ≤ 0 := by
  obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
  have hk := one_le_k D
  have hn := one_le_n D
  have hb' := b'_pos L
  have h0 : 0 ≤ ∑ t : HH D, min (wPl D j (false, t)) (wPl D j (true, t)) :=
    Finset.sum_nonneg fun t _ => le_min (wj_bounds h hx j j1 j2 _).1 (wj_bounds h hx j j1 j2 _).1
  have h1 : ∑ t : HH D, min (wPl D j (false, t)) (wPl D j (true, t)) ≤ D.R.n * (9 / 4 * L.sc.b') := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      (min_le_left _ _).trans (wj_false_le h P hx j j1 j2 t)).trans (le_of_eq ?_)
    rw [Finset.card_univ, nsmul_eq_mul, card_HH]
  have h2 : ((D.R.k : ℝ) - 1) / 2 * ∑ t : HH D, min (wPl D j (false, t)) (wPl D j (true, t)) ≤
      D.R.k / 2 * (D.R.n * (9 / 4 * L.sc.b')) := mul_le_mul (by linarith) h1 h0 (by linarith)
  have h3 : 0 ≤ (D.R.n : ℝ) * D.R.k * L.sc.b' := by positivity
  unfold FRamD
  rw [f_eq]
  exact ⟨by linarith, mul_nonpos_of_nonpos_of_nonneg (by linarith) h0⟩
end GlobalTheory.RamifiedLoss
