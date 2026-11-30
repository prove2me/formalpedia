-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same.cols_prev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:06.68646+00:00
-- url     : https://prove2.me/submissions/322a2b3d-1729-4c4d-9b68-5469391bcd0c

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_32.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTwoFramesComparison
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_42.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorScalarStatement
import Definitions.hex_20.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockTriangularOfProportionalMinorsStatement
import Definitions.hex_97.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentOrbitComparison
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
variable {N j : ℕ} {a b ca cb : Fin N}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
theorem _root_.solution (hj : j ≤ N) (hb : (b : ℕ) = a + 1) (hcase : (b : ℕ) < j ∨ j ≤ (a : ℕ))
    (hca : (ca : ℕ) = lastCol N j a) {a' : Fin N} (ha' : (a' : ℕ) + 1 = a) (hp : IsProperStep N j a') :
    stepCols N j a' = (stepCols N j a).erase ca := by
  have hbN := b.2
  have hp1 := hp.1
  rcases hcase with h | h
  · have h1 : (a : ℕ) + 1 ≤ j := by omega
    have h2 : (a' : ℕ) + 1 ≤ j := by omega
    simp only [lastCol, if_pos h1] at hca
    ext c
    simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, if_pos h1, if_pos h2,
      Finset.mem_erase, ne_eq, Fin.ext_iff]
    omega
  · have h1 : ¬ (a : ℕ) + 1 ≤ j := by omega
    have h2 : ¬ (a' : ℕ) + 1 ≤ j := by omega
    simp only [lastCol, if_neg h1] at hca
    ext c
    simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, if_neg h1, if_neg h2,
      Finset.mem_erase, ne_eq, Fin.ext_iff]
    omega
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
