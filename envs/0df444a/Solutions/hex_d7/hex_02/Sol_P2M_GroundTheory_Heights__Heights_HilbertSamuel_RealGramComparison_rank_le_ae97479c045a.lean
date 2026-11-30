-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_rank_le_ae97479c045a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:12:41.52349+00:00
-- url     : https://prove2.me/submissions/7fafe499-910e-4c33-9544-47055a98fe23

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
theorem _root_.solution (hP : ProjectionBounds.Statement) (hF : PullFSExtension.Statement) (d : HSMDatum D Ω κ)
    (e : Fin (D + 1) → Ix κ) (hfr : IsProjFrame d.x e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, (finrank ℤ (sec ℤ d.x n) : ℝ) ≤ A * ((n : ℝ) + 1) ^ D := by
  obtain ⟨m₀, hs, hc, hp, hpull⟩ := hF D Ω κ d.x e hfr
  obtain ⟨k, E, C, -, -, -, -, hrank, -⟩ := hP D Ω κ (d.withMetric m₀ ⊥ hs hc bot_le hp) e hfr hpull
  refine ⟨(projDeg d.x e : ℝ) / D.factorial + |C|, by positivity, fun n => ?_⟩
  have h1 : (finrank ℤ (sec ℤ d.x n) : ℝ) - (projDeg d.x e : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ) ≤
      C * ((n : ℝ) + 1) ^ (D - 1) := (abs_le.mp (hrank n)).2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith
  have h2 : (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ D := pow_le_pow_left₀ hn0 (by linarith) D
  have h3 : ((n : ℝ) + 1) ^ (D - 1) ≤ ((n : ℝ) + 1) ^ D := pow_le_pow_right₀ hn1 (Nat.sub_le D 1)
  have h4 : C * ((n : ℝ) + 1) ^ (D - 1) ≤ |C| * ((n : ℝ) + 1) ^ D :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
  have h5 : (projDeg d.x e : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ) ≤
      (projDeg d.x e : ℝ) / D.factorial * ((n : ℝ) + 1) ^ D := by
    rw [div_mul_eq_mul_div]
    gcongr
  rw [add_mul]
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
