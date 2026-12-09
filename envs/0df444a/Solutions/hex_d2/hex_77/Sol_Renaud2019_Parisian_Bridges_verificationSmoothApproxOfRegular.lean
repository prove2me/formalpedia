-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.verificationSmoothApproxOfRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:10:30.422808+00:00
-- url     : https://prove2.me/submissions/99fc4466-a11b-49e3-a22f-7ab0a1f50cb1

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_97.hex_37.Thm_Renaud2019_Parisian_Bridges_verificationCutoffProfile
import Theorems.hex_39.hex_69.Thm_Renaud2019_Parisian_Bridges_boundedPrimitiveOfCompactTest
import Theorems.hex_49.hex_78.Thm_Renaud2019_Parisian_Bridges_continuousPrimitiveGeneratorFromFit
import Theorems.hex_fe.hex_bc.Thm_Renaud2019_Parisian_Bridges_primitiveGeneratorDerivativeOffOrigin
import Theorems.hex_8b.hex_f8.Thm_Renaud2019_Parisian_Bridges_cutoffReducesNegativeJumpGenerator
import Theorems.hex_23.hex_da.Thm_Renaud2019_Parisian_Bridges_cutoffPrimitiveAverageGeneratorDomain
import Theorems.hex_31.hex_59.Thm_Renaud2019_Parisian_Bridges_smoothSuperCandidateApproxOfPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (hf : VerificationRegular L f) (hn : ∀ y, 0 ≤ f y)
    (hgen : ∀ y : ℝ, (y ≠ 0 ∨ 0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f y ≤ 0)
    (hgrad : ∀ y > 0, 1 ≤ deriv f y) :
    ∀ x R : ℝ, |x| < R →
    ∃ (g : ℕ → ℝ → ℝ) (A : ℕ → ℝ),
      Tendsto (fun n => g n x) atTop (𝓝 (f x)) ∧ ∀ n,
      R ≤ A n ∧ ContDiff ℝ 2 (g n) ∧ (∀ y, 0 ≤ g n y) ∧
      (∀ y ≤ -(A n), g n y = 0) ∧ (∀ y ≥ A n, g n y = 0) ∧
      (∀ y ∈ Icc (-R) R, L.generator (g n) y ≤ (q+(if y < 0 then p else 0))*g n y) ∧
      (∀ y ∈ Icc 0 R, 1 ≤ deriv (g n) y) := by
  intro x R hx
  have hR : 0 < R := (abs_nonneg x).trans_lt hx
  obtain ⟨g,hg,hGB,hGL,hGR,heq,hGpos,hGneg,hFit,hGauss⟩ :=
    Renaud2019.Parisian.Bridges.verificationCutoffProfile L f hf hn R hR
  let A := R+3
  have hA : R ≤ A := by dsimp [A]; linarith
  have hSg : HasCompactSupport g := by
    refine exists_compact_iff_hasCompactSupport.1 ⟨Icc (-A) A,isCompact_Icc,?_⟩
    intro y hy
    rcases le_or_gt y (-A) with h|h
    · exact hGL y h
    · have h' : A ≤ y := by
        by_contra! h'
        exact hy ⟨h.le,h'.le⟩
      exact hGR y h'
  have hIg : Integrable g volume := hg.integrable_of_hasCompactSupport hSg
  obtain ⟨M,hM⟩ := hSg.exists_bound_of_continuousOn hg.continuousOn
  have hGb (y : ℝ) : ‖g y‖ ≤ max 0 M := by
    by_cases h : y ∈ tsupport g
    · exact (hM y h).trans (le_max_right _ _)
    · rw [Function.notMem_support.mp (fun h' => h (subset_closure h')),norm_zero]
      exact le_max_left _ _
  let F (z : ℝ) := ∫ u in (0:ℝ)..z,g u
  let N := ∫ u, ‖g u‖
  have hN : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨hF,hFc,hFL,hFb,_⟩ := Renaud2019.Parisian.Bridges.boundedPrimitiveOfCompactTest
    g hg hIg (max 0 M) (le_max_left _ _) hGb
  obtain ⟨hΓF,hΓFi,_⟩ := Renaud2019.Parisian.Bridges.continuousPrimitiveGeneratorFromFit L F g
    N hN hFb hg hF (fun h => (hFit h).1)
  have hC (y : ℝ) (hy : y ≠ 0) : ContDiffAt ℝ 1 g y := by
    rcases lt_or_gt_of_ne hy with h|h
    · exact (hGneg.of_le (by norm_num)).contDiffAt (Iic_mem_nhds h)
    · exact hGpos.contDiffAt (Ici_mem_nhds h)
  have hCC (h : ¬ L.BoundedVariation) (y : ℝ) (hy : y ≠ 0) : ContDiffAt ℝ 2 g y := by
    rcases lt_or_gt_of_ne hy with h'|h'
    · exact hGneg.contDiffAt (Iic_mem_nhds h')
    · exact (hFit h).2.contDiffAt (Ioi_mem_nhds h')
  have hGoff := Renaud2019.Parisian.Bridges.primitiveGeneratorDerivativeOffOrigin L F g
    (max 0 M) (le_max_left _ _) hg hGb hF hΓFi hC hCC
  have hHJB (y : ℝ) (hy : y ∈ Ioo (-(R+2)) (R+2)) (hy₀ : y ≠ 0) :
      L.generator g y ≤ (q+(if y < 0 then p else 0))*g y := by
    have H₀ : L.GeneratorIntegrable f y := by
      unfold SpectrallyNegativeLevy.GeneratorIntegrable
      apply Integrable.congr (hf.2.2.2.2.2 y)
      exact Eventually.of_forall (fun z => by simp only [jumpResidual,if_neg hy₀])
    have H₁ : L.generator f y ≤ (q+(if y < 0 then p else 0))*f y := by
      apply sub_nonpos.mp
      simpa only [killedGenerator,if_neg hy₀] using hgen y (Or.inl hy₀)
    rw [show g y = f y from (heq y hy).eq_of_nhds]
    exact (Renaud2019.Parisian.Bridges.cutoffReducesNegativeJumpGenerator L f g y
      (fun z => (hGB z).2) (heq y hy) H₀ (hGoff y hy₀).1).trans H₁
  have hGgrad (y : ℝ) (hy : y ∈ Ioo (0:ℝ) (R+2)) : 1 ≤ deriv g y := by
    have h := (heq y ⟨by linarith [hy.1],hy.2⟩).deriv_eq
    rw [h]
    exact hgrad y hy.1
  let hAvg := fun (ε : ℝ) (hε : 0 < ε) (ρ : ℝ → ℝ)
      (hρ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρS : ∀ t ∉ Ioo 0 ε, ρ t = 0)
      (hρI : IntegrableOn ρ (Ioo 0 ε)) =>
    Renaud2019.Parisian.Bridges.cutoffPrimitiveAverageGeneratorDomain L F g ρ ε hε hρ hρS hρI
      hF hg hSg (max 0 M).toNNReal hFL N (max 0 M) hN (le_max_left _ _) hFb hGb (fun h => (hFit h).1)
  let hAveInt := fun (ε : ℝ) (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hρI : IntegrableOn ρ (Ioo 0 ε)) =>
    (Renaud2019.Parisian.Bridges.continuousShiftIntegralBound (L.generator F)
      ρ ε hΓF hρ hρI).1
  have H := Renaud2019.Parisian.Bridges.smoothSuperCandidateApproxOfPrimitive L g F
    p q R x A (max 0 M) hp hq hx hA (le_max_left _ _) hGb hg (fun z => (hGB z).1)
    hGL hGR (fun y hy => (hC y hy.1.ne').differentiableAt_one) hGgrad hΓF.continuousOn
    (fun y _ hy₀ => (hGoff y hy₀).2) hHJB
    (fun ε hε _ ρ hρ hs hi y _ => (hAvg ε hε ρ hρ hs hi).2 y)
    (fun ε _ _ ρ hm hi y _ => hAveInt ε ρ hm hi y)
  have hxeq : g x = f x :=
    (heq x ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩).eq_of_nhds
  rwa [hxeq] at H
