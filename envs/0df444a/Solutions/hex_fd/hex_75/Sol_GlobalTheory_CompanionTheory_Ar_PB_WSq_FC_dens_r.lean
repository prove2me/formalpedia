-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.dens_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:20:51.495159+00:00
-- url     : https://prove2.me/submissions/8be85d3f-d200-4273-b028-b96892796631

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolutionStatement
import Definitions.hex_9f.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePointsStatement
import Definitions.hex_0e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFlagPointInOrbitStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_69.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PlkFlagPt
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
import Definitions.hex_cf.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDenseGoodPoints
import Theorems.hex_b4.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensR_orbit_symm
import Theorems.hex_e9.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensR_orbit_trans
import Theorems.hex_13.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensR_orbit_basePart
import Theorems.hex_e8.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensR_analytic_minorIJ
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_symm
import Theorems.hex_40.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_trans
import Theorems.hex_22.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_basePart_flagPt
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_bvec_good
import Theorems.hex_3a.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_plk_flagPt
import Theorems.hex_96.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_plk_ne_zero_iff_of_sameOrbit
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_59.hex_03.Thm_GlobalTheory_T_base_chart_holomorphic_composition
import Theorems.hex_42.hex_3d.Thm_GlobalTheory_T_base_metric_vector_log_resolution
import Theorems.hex_0c.hex_46.Thm_GlobalTheory_T_exists_flag_point_in_orbit
import Theorems.hex_8d.hex_76.Thm_GlobalTheory_T_flag_point_in_multiprojective_points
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
open DensR
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (l : Fin BM.q) (x : FA.Re.R.X), FA.pr (FA.Re.π x) ∈ BM.O l → ∀ V, IsOpen V → x ∈ V → ∃ x' ∈ V, FA.pr (FA.Re.π x') ∈ BM.O l \ bdry BM.s ∧ ∀ p, FC.plk M (BM.F l) (FC.bvec BM l (FA.pr (FA.Re.π x'))) (FA.Re.R.lift x' x') p ≠ 0 := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA l x hx V hV hxV
  have hlift : FA.Re.R.lift x x ∈ mcPts (mCoordIdeal y) := FA.Re.R.mem x x (FA.Re.R.mem_U x)
  obtain ⟨h₀, hh₀, hso₀⟩ := GlobalTheory.T.exists_flag_point_in_orbit K ι Φ y Ψ N j M n BM l (FA.pr (FA.Re.π x)) hx _ hlift (FA.pr_eq x)
  have hgood := GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.bvec_good K ι Φ y Ψ N j M n BM l
  have han : ∀ (m : ℕ) (V : Set (Fin m → ℂ)) (bp : (Fin m → ℂ) → BM.Rb.X)
      (hh : Ψ → (Fin m → ℂ) → Matrix (Fin N) (Fin N) ℂ), IsOpen V → ContinuousOn bp V →
      (∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (V ∩ bp ⁻¹' (BM.Rb.A.chart k).source)) →
      (∀ u ∈ V, bp u ∈ BM.O l) → (∀ τ' r s, AnalyticOnNhd ℂ (fun u => hh τ' u r s) V) →
      (∀ u ∈ V, ∀ τ', IsBlockDiag j (hh τ' u) ∧ (hh τ' u).det ≠ 0) →
      ∀ q, AnalyticOnNhd ℂ (fun u => FC.flagPt M (BM.F l) (FC.bvec BM l (bp u)) (fun τ' => hh τ' u) q) V := by
    intro m V bp hh hV hc ha hm hhan _ q
    have hval := GlobalTheory.T.base_chart_holomorphic_composition K ι Φ y Ψ N j M n BM l m V bp hV hc ha hm
    by_cases hk : ∀ p, M.blk p ≠ some q.1
    · simp only [FC.flagPt, dif_pos hk]
      exact hval.1 _
    · simp only [FC.flagPt, dif_neg hk]
      refine Finset.analyticOnNhd_fun_sum _ fun I _ => ?_
      refine (hval.2 _ fun b hb => ((hgood b hb).2.1.2.1 q I).1).mul ?_
      exact analytic_minorIJ (fun r s => hhan _ r s) _ _
  obtain ⟨x', hx'V, b', hb', h', hh', hso', hmin⟩ :=
    GlobalTheory.T.base_metric_vector_log_resolution K ι Φ y Ψ N j M n BM K ι (mCoordIdeal y) FA.Re.J (d + 1) FA.Re.R FA.J_top l
      (fun b h => FC.flagPt M (BM.F l) (FC.bvec BM l b) h) (fun _ => 1)
      (fun _ => ⟨fun a => by simp, fun a b hab => Matrix.one_apply_ne hab.ne⟩) han
      (fun b hb h hh => GlobalTheory.T.flag_point_in_multiprojective_points K ι Φ y Ψ N j M n BM l b hb h hh)
      x _ hx h₀ hh₀ hso₀ V hV hxV
  have hg' := hgood b' hb'.1
  have hpr : FA.pr (FA.Re.π x') = b' := by
    refine BM.Rb.inj _ _ (fun hc => by simpa using hc.2 1 Submodule.mem_top) ?_
    refine orbit_trans (orbit_symm (FA.pr_eq x')) (orbit_trans (orbit_basePart M.blk hso') ?_)
    rw [FC.basePart_flagPt]
    exact hg'.2.2.2
  refine ⟨x', hx'V, hpr ▸ hb', fun p => ?_⟩
  rw [hpr]
  rw [GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.plk_ne_zero_iff_of_sameOrbit K ι Φ y Ψ N j M (BM.F l) _ _ _ p hso']
  cases hp : M.blk p with
  | none => simp [FC.plk, hp]
  | some k =>
    have hprop : IsProperStep N j p.2 := by
      by_contra hc
      have := (M.blk_none p).2 hc
      simp [hp] at this
    rw [GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.plk_flagPt K ι Φ y Ψ N j M (BM.F l) _ h' p k (BM.isFrame l) hg'.1 hg'.2.1
      (fun τ' => (hh' τ').1) hp]
    exact (hmin p.1 p.2 hprop).1
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
