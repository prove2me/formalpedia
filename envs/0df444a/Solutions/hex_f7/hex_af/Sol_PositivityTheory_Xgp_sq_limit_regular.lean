-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_limit.regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:08:21.833344+00:00
-- url     : https://prove2.me/submissions/7a8c07c9-99ad-4cf9-a00f-77c33af2671c

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_5a.hex_3b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnLogNormSec
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_f6.hex_3c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqLimit
import Theorems.hex_22.hex_de.Thm_PositivityTheory_Xgp_sq_limit_continuousOn_of_smoothOn
import Theorems.hex_de.hex_61.Thm_PositivityTheory_Xgp_sq_limit_sum_unif
import Theorems.hex_a6.hex_d6.Thm_PositivityTheory_Xgp_sq_limit_abs_lin_le
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_limit
open scoped ContDiff
namespace PositivityTheory.Xgp.sq_limit
theorem _root_.solution (hC : ConvergenceSignedStatement) {e : ℕ} {τ : Type} (S : AnSys e τ) (w : Fin e → τ)
    {ι : Type} [Fintype ι] (mm : ι → τ) (c : ι → ℝ) (cst : ℝ) (ht₀ : 0 < S.t₀) :
    MIntegrable S.A (fun r => S.potH (w r)) (fun x => cst + ∑ i, c i * S.ph (mm i) x) ∧
      Tendsto (fun t => mInt S.A (fun r => S.potT (w r) t) (fun x => cst + ∑ i, c i * S.phT (mm i) t x))
        (𝓝[>] 0) (𝓝 (mInt S.A (fun r => S.potH (w r)) (fun x => cst + ∑ i, c i * S.ph (mm i) x))) := by
  letI : MeasurableSpace S.X := borel S.X
  haveI : BorelSpace S.X := ⟨rfl⟩
  obtain ⟨hopen, -, -, -, hrW⟩ := GlobalTheory.CompanionTheory.Ar.PB.anSys_open_basics e τ S
  have hU : IsOpen (bdry S.s)ᶜ := hopen
  have hl : ∀ y, y ∉ bdry S.s → 1 ≤ Real.log (rW S.L S.s y) := fun y hy => by
    have h := hrW y hy
    have h1 := Real.log_le_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at h1
  have hph : ∀ o y, y ∉ bdry S.s → |S.ph o y| ≤ (|S.C| + |S.C₅|) * Real.log (rW S.L S.s y) := by
    intro o y hy
    obtain ⟨h1, h2⟩ := (S.sing o).2.2.2 y hy
    have := hl y hy
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [abs_nonneg S.C, abs_nonneg S.C₅, le_abs_self S.C₅,
      neg_abs_le S.C₅, le_abs_self S.C]
  have hphT : ∀ o t, 0 < t → t ≤ S.t₀ → ∀ y, y ∉ bdry S.s →
      |S.phT o t y| ≤ (|S.C| + |S.C₅|) * Real.log (rW S.L S.s y) := by
    intro o t h0 h1 y hy
    obtain ⟨-, hle, hge, -⟩ := (S.reg o).2.2 t h0 h1
    have a1 := hle y
    have a2 := hge y hy
    obtain ⟨b1, -⟩ := (S.sing o).2.2.2 y hy
    have := hl y hy
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [abs_nonneg S.C, abs_nonneg S.C₅, le_abs_self S.C₅,
      neg_abs_le S.C₅, le_abs_self S.C]
  have hgc : ∀ t, ContinuousOn (fun x => if 0 < t ∧ t ≤ S.t₀ then cst + ∑ i, c i * S.phT (mm i) t x
      else cst + ∑ i, c i * S.ph (mm i) x) (bdry S.s)ᶜ := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ S.t₀
    · simp only [ht, and_self, if_true]
      refine continuousOn_const.add (continuousOn_finset_sum _ fun i _ => continuousOn_const.mul ?_)
      exact (continuousOn_of_smoothOn S.A isOpen_univ ((S.reg (mm i)).2.2 t ht.1 ht.2).1).mono
        (Set.subset_univ _)
    · simp only [ht, if_false]
      exact continuousOn_const.add (continuousOn_finset_sum _ fun i _ => continuousOn_const.mul
        (continuousOn_of_smoothOn S.A hU (S.sing (mm i)).2.1))
  have hgb : ∀ t y, y ∉ bdry S.s → |(fun x => if 0 < t ∧ t ≤ S.t₀ then cst + ∑ i, c i * S.phT (mm i) t x
      else cst + ∑ i, c i * S.ph (mm i) x) y| ≤
      (|cst| + ∑ i, |c i| * (|S.C| + |S.C₅|)) * Real.log (rW S.L S.s y) := by
    intro t y hy
    by_cases ht : 0 < t ∧ t ≤ S.t₀
    · simp only [ht, and_self, if_true]
      exact abs_lin_le c cst _ (fun i => hphT (mm i) t ht.1 ht.2 y hy) (hl y hy)
    · simp only [ht, if_false]
      exact abs_lin_le c cst _ (fun i => hph (mm i) y hy) (hl y hy)
  have hlim := sum_unif S.A hU (fun i => S.ph (mm i)) (fun i => S.phT (mm i)) c cst
    (fun i j K hK hKc => ((S.c2 (mm i)) j K hK hKc).1) S.t₀ ht₀
  have h := hC S.A S.Θ S.L S.s S.m S.W S.potΘ S.posΘ S.potL S.sec S.snc S.norm_le
    (fun r => S.th (w r)) (fun r => S.ph (w r)) (fun r => S.phT (w r)) S.C₅ S.C S.t₀
    (fun r => S.sing (w r)) (fun r => S.reg (w r)) (fun r => S.c2 (w r))
    (fun x => cst + ∑ i, c i * S.ph (mm i) x) _ _ hgc hgb hlim
  refine ⟨h.1, h.2.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
  have e1 : (fun x => if 0 < t ∧ t ≤ S.t₀ then cst + ∑ i, c i * S.phT (mm i) t x
      else cst + ∑ i, c i * S.ph (mm i) x) = fun x => cst + ∑ i, c i * S.phT (mm i) t x := by
    funext x
    rw [if_pos ⟨ht.1, ht.2⟩]
  rw [e1]
  rfl
end PositivityTheory.Xgp.sq_limit
