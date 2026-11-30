-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.relC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:20:23.048743+00:00
-- url     : https://prove2.me/submissions/e7a15d2a-cd2e-4841-a581-df1473c2edba

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_9e.hex_52.Thm_PositivityTheory_Xgp_c_cov_self_reg_detFac
import Theorems.hex_b9.hex_63.Thm_PositivityTheory_Xgp_c_cov_self_rel
import Theorems.hex_43.hex_05.Thm_PositivityTheory_Xgp_c_cov_self_x_chart_ne_zero_of_goodAt
import Theorems.hex_68.hex_8a.Thm_PositivityTheory_Xgp_c_cov_self_rho_val
import Theorems.hex_44.hex_6f.Thm_PositivityTheory_Xgp_c_cov_self_all_mem
import Theorems.hex_ae.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_isStepRows_stepCols
import Theorems.hex_6c.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_reg_values
import Theorems.hex_aa.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_sum_minor_mul
import Theorems.hex_cd.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_mul
import Theorems.hex_5e.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_mul
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_cov_self
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
variable {M} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
variable {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution (hz : zb ∈ mcPts (mCoordIdeal M.x)) (h₁ : M.IsFrame F₁) (h₂ : M.IsFrame F₂)
    (g₁ : M.GoodAt F₁ (mCoordIdeal zb)) (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) {p : Ψ × Fin N} {k : K}
    (hp : M.blk p = some k) (h : Matrix (Fin N) (Fin N) ℂ) (hh : IsBlockDiag j h) (m : ι k) :
    detFac j p.2 (valMat M.x zb ((F₁.T p.1)⁻¹ * F₂.T p.1)) * ∑ I, valAt M.x (F₁.u ⟨k, m⟩ I) zb *
        minorIJ (valMat M.x zb ((F₁.T p.1)⁻¹ * F₂.T p.1) * h) I (stepCols N j p.2) =
      rhoC M F₁ F₂ p zb * ∑ I, valAt M.x (F₂.u ⟨k, m⟩ I) zb * minorIJ h I (stepCols N j p.2) := by
  have hA := all_mem hz h₁ h₂ g₁ g₂ p.1
  have hd := reg_detFac hz j p.2 hA
  have hstep : IsStepRows N j p.2 (stepCols N j p.2) := FV.isStepRows_stepCols p.2
  have hinv := h₂.2.2.1 p k hp _ _ hstep hstep
  rw [if_pos rfl] at hinv
  obtain ⟨-, hval⟩ := FV.reg_values hz p.2
    (fun (m : ι k) I => detFac j p.2 ((F₁.T p.1)⁻¹ * F₂.T p.1) * F₁.u ⟨k, m⟩ I)
    (fun (m : ι k) I => F₂.u ⟨k, m⟩ I) (fun m : ι k => F₂.u' (stepCols N j p.2) ⟨k, m⟩) _ (rho M F₁ F₂ p) _ hstep
    (fun m I => ValRing.regAt_mul hd.1 (g₁.2.1 _ _).1) (fun m I => (g₂.2.1 _ _).1) (fun m => (g₂.2.1 _ _).2) hA
    (rel h₁ h₂ (x_chart_ne_zero_of_goodAt hz g₁) hp) hinv
  have := FV.sum_minor_mul M.j_le p.2 _ _ _ _ hval h hh m
  rw [valAt_eq hz (rho_val hz g₁ g₂ p)] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [(reg_mul hz hd.1 (g₁.2.1 _ _).1).2, hd.2, mul_assoc]
end PositivityTheory.Xgp.c_cov_self
