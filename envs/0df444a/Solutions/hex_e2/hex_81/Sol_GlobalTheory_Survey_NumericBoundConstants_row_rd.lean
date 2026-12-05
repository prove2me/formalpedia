-- Prove2me | solution 1 for GlobalTheory.Survey.NumericBoundConstants.row_rd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:36.323626+00:00
-- url     : https://prove2.me/submissions/07c6aa9a-b3e9-40c2-ba72-0646ab7d928d

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Theorems.hex_59.hex_f2.Thm_GlobalTheory_Survey_NumericBoundConstants_f_le_r
import Theorems.hex_4b.hex_b6.Thm_UpperTheory_KR_log_qd_le_rd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}
private theorem portHelperd1ac5714908a (D : D7) : (D.R.r : ℝ) ≤ D.R.t := by
  have h1 := D.R.rank_add_five_le
  have h : D.R.r ≤ D.R.t := by simp only [Ranks.r]; omega
  exact_mod_cast h
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem solution (D : D7) : (D.R.f : ℝ) ^ 2 ≤ D.host.rdE := by
  have h1 : Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤ D.host.rdE :=
    (UpperTheory.KR.log_qd_le_rd D.host.toHostAx D.host.flPS).2.2.1
  set a : ℝ := 4 * (D.R.t : ℝ) * D.R.r + 1 with ha
  have ha0 : 0 ≤ a := by positivity
  have hq : a ≤ D.host.q := by
    have := D.host.qd_big.1.le
    rw [ha]; exact_mod_cast this
  have hd : a ≤ D.host.d := by
    have := D.host.qd_big.2.le
    rw [ha]; exact_mod_cast this
  have hs : a ≤ Real.sqrt ((D.host.q : ℝ) * D.host.d) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hq hd ha0 (by positivity))
  have hfr : (D.R.f : ℝ) ≤ D.R.r := by exact_mod_cast f_le_r D
  have hm : (D.R.f : ℝ) ^ 2 ≤ a := by
    have h2 := Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm.portHelperd1ac5714908a D
    have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
    have h3 : (D.R.f : ℝ) * D.R.f ≤ (D.R.t : ℝ) * D.R.r :=
      mul_le_mul (hfr.trans h2) hfr hf0 (Nat.cast_nonneg _)
    rw [ha]
    nlinarith
  exact hm.trans (hs.trans h1)
