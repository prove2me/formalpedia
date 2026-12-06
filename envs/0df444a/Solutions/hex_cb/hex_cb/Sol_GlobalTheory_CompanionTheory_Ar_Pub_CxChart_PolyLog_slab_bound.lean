-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxChart.PolyLog.slab_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:55:10.992258+00:00
-- url     : https://prove2.me/submissions/a8ac2fb0-a6a1-4be1-a0c6-d3fee1a412aa

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_6e.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartProjObjects
import Definitions.hex_95.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartComponents
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_87.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegrableChartAbsDensity
import Theorems.hex_4d.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_dropLast_addLast
import Theorems.hex_58.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_eval_graphHom
import Theorems.hex_de.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_graphIdeal_dim
import Theorems.hex_fc.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_graphIdeal_isPrime
import Theorems.hex_8f.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_linForm_last_not_mem
import Theorems.hex_23.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_lipschitz_dropLast
import Theorems.hex_26.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_PolyLog_norm_sq_addLast
import Theorems.hex_bd.hex_40.Thm_P2M_GroundTheory_Heights__Heights_VarSlabMeasure_full_7324afeda5fe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory.CompanionTheory.Ar.Pub.CxChart (chartSet chartComponents chartSection domCell absLogNorm)
open GroundTheory.Heights₂.Heights (chartProjMatrix chartWeight chartPot chartDens chartAbsDens)
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart GlobalTheory.CompanionTheory.Ar.Pub.CxChart.PolyLog
open Set GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open scoped ENNReal
variable {n : ℕ}
theorem solution (d : ℕ) {J : Ideal (MvPolynomial (Fin n) ℂ)} (f : MvPolynomial (Fin n) ℂ) (R : ℝ)
    (hJ : J.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d) (hf : f ∉ J) :
    ∃ C α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      μH[((2 * d : ℕ) : ℝ)] (zeroSetEuc J ∩ {z | ‖z‖ ≤ R} ∩
        {z | ‖eval (fun i => z i) f‖ ≤ ε}) ≤ ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨C, α, hα, hC⟩ := VarSlabMeasure.full (n + 1) d (graphIdeal J f)
    (Pi.single (Fin.last n) (1 : ℂ)) (R + 1) (graphIdeal_isPrime f hJ)
    ((graphIdeal_dim J f).trans hdim) (linForm_last_not_mem hf)
  refine ⟨C, α, hα, fun ε hε hε1 => ?_⟩
  refine le_trans ?_ (hC ε hε hε1)
  have hsub : zeroSetEuc J ∩ {z | ‖z‖ ≤ R} ∩ {z | ‖eval (fun i => z i) f‖ ≤ ε} ⊆
      dropLast '' (zeroSetEuc (graphIdeal J f) ∩ {w | ‖w‖ ≤ R + 1} ∩
        {w | ‖∑ j, (Pi.single (Fin.last n) (1 : ℂ) : Fin (n + 1) → ℂ) j * w j‖ ≤ ε}) := by
    rintro z ⟨⟨hzJ, hzR⟩, hzf⟩
    have hzR' : ‖z‖ ≤ R := hzR
    have hzf' : ‖eval (fun i => z i) f‖ ≤ ε := hzf
    refine ⟨addLast z (eval (fun i => z i) f), ⟨⟨?_, ?_⟩, ?_⟩, dropLast_addLast _ _⟩
    · intro q hq
      have h1 : graphHom f q ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hq
      have h2 := eval_graphHom f (fun i => z i) q
      rw [hzJ _ h1] at h2
      exact h2.symm
    · have h0 : 0 ≤ R := (norm_nonneg z).trans hzR'
      have h1 := norm_sq_addLast z (eval (fun i => z i) f)
      have h2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR' 2
      have h3 : ‖eval (fun i => z i) f‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (hzf'.trans hε1)
      show ‖addLast z (eval (fun i => z i) f)‖ ≤ R + 1
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      nlinarith
    · show ‖∑ j, (Pi.single (Fin.last n) (1 : ℂ) : Fin (n + 1) → ℂ) j * _‖ ≤ ε
      rw [Finset.sum_eq_single (Fin.last n)]
      · simpa [addLast] using hzf'
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
  refine (measure_mono hsub).trans ?_
  have := lipschitz_dropLast.hausdorffMeasure_image_le (d := ((2 * d : ℕ) : ℝ)) (by positivity)
    (zeroSetEuc (graphIdeal J f) ∩ {w | ‖w‖ ≤ R + 1} ∩
        {w | ‖∑ j, (Pi.single (Fin.last n) (1 : ℂ) : Fin (n + 1) → ℂ) j * w j‖ ≤ ε})
  simpa using this
