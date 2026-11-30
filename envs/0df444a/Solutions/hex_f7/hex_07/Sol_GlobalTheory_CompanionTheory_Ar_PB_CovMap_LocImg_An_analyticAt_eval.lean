-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.An.analyticAt_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:54.000423+00:00
-- url     : https://prove2.me/submissions/613b2d45-ebee-4638-af58-06eee896df59

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_df.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBlkCover
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_06.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointInPointsStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Theorems.hex_9d.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_add
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.An
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} {z : E}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.An
theorem _root_.solution {σ : Type} {b : E → σ → ℂ} (hb : ∀ q, AnalyticAt ℂ (fun w => b w q) z)
    (p : MvPolynomial σ ℤ) : AnalyticAt ℂ (fun w => eval (b w) (map (Int.castRingHom ℂ) p)) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    have e : (fun w => eval (b w) (map (Int.castRingHom ℂ) (p + q))) = fun w =>
        eval (b w) (map (Int.castRingHom ℂ) p) + eval (b w) (map (Int.castRingHom ℂ) q) := by
      funext w; rw [map_add, map_add]
    rw [e]; exact hp.add hq
  | mul_X p q hp =>
    have e : (fun w => eval (b w) (map (Int.castRingHom ℂ) (p * X q))) = fun w =>
        eval (b w) (map (Int.castRingHom ℂ) p) * b w q := by
      funext w; rw [map_mul, map_mul, map_X, eval_X]
    rw [e]; exact hp.mul (hb q)
end GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.An
